/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.LinearAlgebra.TensorSquare
public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.LinearAlgebra.TensorPower.InvariantBasis

/-!
# Determinant insertion on symmetric tensors

For a finite free module, send a symmetric tensor of exterior squares to a pair of
symmetric tensors by applying exterior antisymmetrization in each slot, collecting
the two strands, and summing over permutations of the right strand. The sum
produces invariance in both strands because the input is invariant under simultaneous
permutation. On a rank-two module this is the determinant insertion used in the
Clebsch–Gordan construction of [Kings–Loeffler–Zerbes, §5.1]
(https://arxiv.org/abs/1501.03289v2).
-/

public section

open Module PiTensorProduct
open scoped TensorProduct

namespace TensorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

private noncomputable def wedgeToTensor : ⋀[R]^2 M →ₗ[R] M ⊗[R] M :=
  (TauCeti.tensorProductEquivTensorSquare R M).symm.toLinearMap ∘ₗ
    exteriorPower.toTensorPower R M 2

@[simp]
private theorem wedgeToTensor_ιMulti (u v : M) :
    wedgeToTensor (exteriorPower.ιMulti R 2 ![u, v]) = u ⊗ₜ v - v ⊗ₜ u := by
  have h : (fun i ↦ (![u, v] : Fin 2 → M) (Equiv.swap 0 1 i)) = ![v, u] := by
    ext i
    fin_cases i <;> simp
  simp only [wedgeToTensor, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [exteriorPower.toTensorPower_apply_ιMulti, Equiv.Perm.univ_fin_two,
    Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_swap (by decide)]
  simp [h, sub_eq_add_neg]

private theorem wedgeToTensor_comp_map (f : M →ₗ[R] N) :
    wedgeToTensor ∘ₗ exteriorPower.map 2 f = TensorProduct.map f f ∘ₗ wedgeToTensor := by
  apply exteriorPower.linearMap_ext_ιMulti_two
  intro u v
  simp only [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti_two, wedgeToTensor_ιMulti,
    map_sub, TensorProduct.map_tmul]

private noncomputable def determinantInsertionUnrestricted (x : symmetricTensors R (⋀[R]^2 M) n) :
    (⨂[R]^n M) ⊗[R] (⨂[R]^n M) :=
  tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)
    (PiTensorProduct.map (fun _ ↦ wedgeToTensor) (x : ⨂[R]^n (⋀[R]^2 M)))

private theorem determinantInsertionUnrestricted_diagonal (x : symmetricTensors R (⋀[R]^2 M) n)
    (σ : Equiv.Perm (Fin n)) :
    TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
        (reindex R (fun _ ↦ M) σ).toLinearMap (determinantInsertionUnrestricted x) =
      determinantInsertionUnrestricted x := by
  rw [determinantInsertionUnrestricted, ← tensorDistribEquiv_reindex,
    ← PiTensorProduct.map_reindex (fun _ ↦ wedgeToTensor),
    (mem_symmetricTensors.mp x.property) σ]

private noncomputable def determinantInsertionAmbient (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (n : ℕ) :
    symmetricTensors R (⋀[R]^2 M) n →ₗ[R] (⨂[R]^n M) ⊗[R] (⨂[R]^n M) :=
  TensorProduct.map LinearMap.id
    (SymmetricPower.toTensorPower R (Fin n) M ∘ₗ SymmetricPower.mk R (Fin n) M) ∘ₗ
    (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)).toLinearMap ∘ₗ
    PiTensorProduct.map (fun _ ↦ wedgeToTensor) ∘ₗ (symmetricTensors R (⋀[R]^2 M) n).subtype

private theorem determinantInsertionAmbient_eq_sum (x : symmetricTensors R (⋀[R]^2 M) n) :
    determinantInsertionAmbient R M n x =
      ∑ σ : Equiv.Perm (Fin n),
        TensorProduct.map LinearMap.id (reindex R (fun _ ↦ M) σ).toLinearMap
          (determinantInsertionUnrestricted x) := by
  let z := determinantInsertionUnrestricted x
  have h : TensorProduct.map LinearMap.id
      (SymmetricPower.toTensorPower R (Fin n) M ∘ₗ SymmetricPower.mk R (Fin n) M) z =
      ∑ σ : Equiv.Perm (Fin n),
        TensorProduct.map LinearMap.id (reindex R (fun _ ↦ M) σ).toLinearMap z := by
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [TensorProduct.tmul_sum]
    | add u v hu hv => simp [hu, hv, Finset.sum_add_distrib]
  exact h

private theorem determinantInsertionAmbient_reindex (x : symmetricTensors R (⋀[R]^2 M) n)
    (σ τ : Equiv.Perm (Fin n)) :
    TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
        (reindex R (fun _ ↦ M) τ).toLinearMap (determinantInsertionAmbient R M n x) =
      determinantInsertionAmbient R M n x := by
  rw [determinantInsertionAmbient_eq_sum, map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ |>.trans (Equiv.mulRight σ⁻¹))
  intro ρ
  have hcomp (a b : Equiv.Perm (Fin n)) :
      (reindex R (fun _ ↦ M) a).toLinearMap ∘ₗ (reindex R (fun _ ↦ M) b).toLinearMap =
        (reindex R (fun _ ↦ M) (a * b)).toLinearMap :=
    LinearMap.ext fun z ↦ reindex_reindex b a z
  conv_lhs => rw [← determinantInsertionUnrestricted_diagonal x σ⁻¹]
  have hone : (reindex R (fun _ : Fin n ↦ M) (1 : Equiv.Perm (Fin n))).toLinearMap =
      LinearMap.id := by
    exact congrArg LinearEquiv.toLinearMap (reindex_refl (R := R) (s := fun _ : Fin n ↦ M))
  simp only [TensorProduct.map_map, LinearMap.id_comp, hcomp, mul_inv_cancel, hone,
    Equiv.trans_apply]
  rfl

private theorem determinantInsertionAmbient_mem_range {ι : Type*} [Finite ι]
    (b : Basis ι R M) (x : symmetricTensors R (⋀[R]^2 M) n) :
    determinantInsertionAmbient R M n x ∈
      LinearMap.range (TensorProduct.map (symmetricTensors R M n).subtype
        (symmetricTensors R M n).subtype) := by
  apply (mem_range_map_symmetricTensors_subtype_iff b b _).mpr
  dsimp only
  intro v w σ τ
  rw [← repr_map_reindex_tensorPower b b σ τ, determinantInsertionAmbient_reindex]

variable [Module.Free R M] [Module.Finite R M]

/-- The determinant insertion is the antisymmetrization in each slot, followed by
the sum over all permutations of the right strand. In rank two, its source is the
tensor power of the determinant line. -/
noncomputable def symmetricDeterminantInsertion (n : ℕ) :
    symmetricTensors R (⋀[R]^2 M) n →ₗ[R]
      symmetricTensors R M n ⊗[R] symmetricTensors R M n :=
  let b := Module.Free.chooseBasis R M
  (LinearEquiv.ofInjective _ (map_symmetricTensors_subtype_injective b b)).symm.toLinearMap ∘ₗ
    (determinantInsertionAmbient R M n).codRestrict _
      (determinantInsertionAmbient_mem_range b)

private theorem map_subtype_symmetricDeterminantInsertion_aux
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
      (symmetricDeterminantInsertion n x) = determinantInsertionAmbient R M n x := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective _ (map_symmetricTensors_subtype_injective
      (Module.Free.chooseBasis R M) (Module.Free.chooseBasis R M))).apply_symm_apply
        ⟨determinantInsertionAmbient R M n x,
          determinantInsertionAmbient_mem_range (Module.Free.chooseBasis R M) x⟩)

/-- In the ambient tensor product, determinant insertion is the sum over all permutations
of the right strand after antisymmetrizing each exterior-square slot. -/
theorem map_subtype_symmetricDeterminantInsertion
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
      (symmetricDeterminantInsertion n x) =
      ∑ σ : Equiv.Perm (Fin n),
        TensorProduct.map LinearMap.id (reindex R (fun _ ↦ M) σ).toLinearMap
          (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)
            (PiTensorProduct.map (fun _ : Fin n ↦
              (TauCeti.tensorProductEquivTensorSquare R M).symm.toLinearMap ∘ₗ
                exteriorPower.toTensorPower R M 2) (x : ⨂[R]^n (⋀[R]^2 M)))) := by
  rw [map_subtype_symmetricDeterminantInsertion_aux, determinantInsertionAmbient_eq_sum]
  rfl

omit [Module.Free R M] [Module.Finite R M] in
private theorem determinantInsertionUnrestricted_map (f : M →ₗ[R] N)
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    determinantInsertionUnrestricted (mapSymmetricTensors (exteriorPower.map 2 f) n x) =
      TensorProduct.map (PiTensorProduct.map fun _ ↦ f) (PiTensorProduct.map fun _ ↦ f)
        (determinantInsertionUnrestricted x) := by
  simp only [determinantInsertionUnrestricted, coe_mapSymmetricTensors_apply,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, wedgeToTensor_comp_map]
  rw [PiTensorProduct.map_comp, LinearMap.comp_apply, tensorDistribEquiv_map]

/-- Determinant insertion commutes with linear maps of finite free coefficient modules,
acting through the exterior square on the source. -/
theorem symmetricDeterminantInsertion_map [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (x : symmetricTensors R (⋀[R]^2 M) n) :
    symmetricDeterminantInsertion n (mapSymmetricTensors (exteriorPower.map 2 f) n x) =
      TensorProduct.map (mapSymmetricTensors f n) (mapSymmetricTensors f n)
        (symmetricDeterminantInsertion n x) := by
  let b := Module.Free.chooseBasis R N
  apply map_symmetricTensors_subtype_injective b b
  have hsub :
      (symmetricTensors R N n).subtype ∘ₗ mapSymmetricTensors f n =
        (PiTensorProduct.map fun _ : Fin n ↦ f) ∘ₗ (symmetricTensors R M n).subtype :=
    LinearMap.ext fun y ↦ coe_mapSymmetricTensors_apply f y
  simp only [map_subtype_symmetricDeterminantInsertion_aux, TensorProduct.map_map, hsub,
    TensorProduct.map_comp, LinearMap.comp_apply]
  rw [determinantInsertionAmbient_eq_sum, determinantInsertionAmbient_eq_sum,
    determinantInsertionUnrestricted_map, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
    ← PiTensorProduct.map_comp_reindex_eq (fun _ : Fin n ↦ f)]

/-- The coordinate of determinant insertion on pure powers of wedges is the permanent
of the matrix of two-by-two minors in the two words of basis indices. -/
theorem repr_symmetricDeterminantInsertion_tprod_wedge {ι : Type*} [Finite ι]
    (b : Basis ι R M) (u v : M) (s t : Fin n → ι) :
    ((b.symmetricTensors n).tensorProduct (b.symmetricTensors n)).repr
      (symmetricDeterminantInsertion n
        ⟨tprod R (fun _ : Fin n ↦ exteriorPower.ιMulti R 2 ![u, v]),
          tprod_const_mem_symmetricTensors _⟩) (Sym.ofFn s, Sym.ofFn t) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        (b.repr u (s i) * b.repr v (t (σ i)) - b.repr v (s i) * b.repr u (t (σ i))) := by
  classical
  rw [← repr_map_symmetricTensors_subtype b b, map_subtype_symmetricDeterminantInsertion,
    map_sum, Finsupp.finsetSum_apply]
  simp only [map_tprod, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let B := (Basis.piTensorProduct fun _ : Fin n ↦ b).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ b)
  have hrepr (s t : Fin n → ι) (z : ⨂[R] _ : Fin n, M ⊗[R] M) :
      B.repr (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M) z) (s, t) =
        (Basis.piTensorProduct fun _ : Fin n ↦ b.tensorProduct b).repr z (fun i ↦ (s i, t i)) := by
    let C := Basis.piTensorProduct fun _ : Fin n ↦ b.tensorProduct b
    have h : B.coord (s, t) ∘ₗ
          (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)).toLinearMap =
        C.coord (fun i ↦ (s i, t i)) ∘ₗ LinearMap.id := by
      apply PiTensorProduct.ext_tprod_tmul
      intro x y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorDistribEquiv_tprod,
        Basis.coord_apply, LinearMap.id_apply, Basis.tensorProduct_repr_tmul_apply,
        Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, B, C, Finset.prod_mul_distrib]
    exact LinearMap.congr_fun h z
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hid : (reindex R (fun _ : Fin n ↦ M) (Equiv.refl (Fin n))).toLinearMap =
      LinearMap.id := by rw [reindex_refl]; rfl
  rw [← hid, repr_map_reindex_tensorPower b b, hrepr, Basis.piTensorProduct_repr_tprod_apply]
  apply Finset.prod_congr rfl
  intro i _
  have hw := wedgeToTensor_ιMulti (R := R) u v
  simp only [wedgeToTensor, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hw
  simp only [Function.comp_apply, Equiv.refl_apply, hw, map_sub,
    Finsupp.sub_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- The coefficient of the two opposite constant words is the factorial of the degree,
with the left word using the first vector of the ordered wedge. -/
theorem repr_symmetricDeterminantInsertion_tprod_wedge_const {ι : Type*} [Finite ι]
    (b : Basis ι R M) {a c : ι} (hac : a ≠ c) :
    ((b.symmetricTensors n).tensorProduct (b.symmetricTensors n)).repr
      (symmetricDeterminantInsertion n
        ⟨tprod R (fun _ : Fin n ↦ exteriorPower.ιMulti R 2 ![b a, b c]),
          tprod_const_mem_symmetricTensors _⟩)
      (Sym.ofFn (fun _ : Fin n ↦ a), Sym.ofFn (fun _ : Fin n ↦ c)) =
      (n.factorial : R) := by
  classical
  rw [repr_symmetricDeterminantInsertion_tprod_wedge]
  simp [hac, hac.symm, Fintype.card_perm]

end TensorPower
