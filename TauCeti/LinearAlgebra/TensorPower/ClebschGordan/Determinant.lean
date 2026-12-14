/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
public import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.LinearAlgebra.TensorPower.InvariantBasis

/-!
# Determinant insertion on symmetric tensors

For a free module, send a symmetric tensor of exterior squares to the tensor
product of two modules of symmetric tensors. Apply exterior antisymmetrization in each slot,
collect the two strands, and sum over permutations of the right strand. Invariance under
simultaneous permutation of the strands gives invariance in each strand after summation.

On a rank-two module this gives the determinant factor of the Clebsch–Gordan construction of
[Kings–Loeffler–Zerbes, §5.1](https://arxiv.org/abs/1501.03289v2) with the strand order
reversed relative to Proposition 5.1.2.
In degree `n`, summing independently over permutations of both strands would give `n!`
times the single-strand sum, since simultaneous permutations fix the regrouped tensor.
For distinct basis indices `a` and `c`, the image of the pure tensor power of the ordered
wedge `exteriorPower.ιMulti R 2 ![b a, b c]` has coefficient `n!` at the pair of constant
multisets `(Sym.ofFn (fun _ ↦ a), Sym.ofFn (fun _ ↦ c))`, as proved in
`repr_symmetricDeterminantInsertion_tprod_wedge_const`. In the strand order of KLZ
Proposition 5.1.2 at `k = k′ = j = n`, the coordinate formula gives `(-1)^n * n!`,
since each of the `n` minors contributes `-1`.
-/

public section

open Module PiTensorProduct
open scoped TensorProduct

namespace TensorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

private noncomputable def determinantInsertionUnrestricted (x : symmetricTensors R (⋀[R]^2 M) n) :
    (⨂[R]^n M) ⊗[R] (⨂[R]^n M) :=
  tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)
    (PiTensorProduct.map (fun _ ↦ exteriorPower.antisymmetrizeTwo) (x : ⨂[R]^n (⋀[R]^2 M)))

private theorem determinantInsertionUnrestricted_diagonal (x : symmetricTensors R (⋀[R]^2 M) n)
    (σ : Equiv.Perm (Fin n)) :
    TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
        (reindex R (fun _ ↦ M) σ).toLinearMap (determinantInsertionUnrestricted x) =
      determinantInsertionUnrestricted x := by
  rw [determinantInsertionUnrestricted, ← tensorDistribEquiv_reindex,
    ← PiTensorProduct.map_reindex (fun _ ↦ exteriorPower.antisymmetrizeTwo),
    (mem_symmetricTensors.mp x.property) σ]

private noncomputable def determinantInsertionAmbient (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (n : ℕ) :
    symmetricTensors R (⋀[R]^2 M) n →ₗ[R] (⨂[R]^n M) ⊗[R] (⨂[R]^n M) :=
  TensorProduct.map LinearMap.id
    (SymmetricPower.toTensorPower R (Fin n) M ∘ₗ SymmetricPower.mk R (Fin n) M) ∘ₗ
    (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)).toLinearMap ∘ₗ
    PiTensorProduct.map (fun _ ↦ exteriorPower.antisymmetrizeTwo) ∘ₗ
      (symmetricTensors R (⋀[R]^2 M) n).subtype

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
  simpa only [determinantInsertionAmbient, determinantInsertionUnrestricted, z,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply] using h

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
    congrArg LinearEquiv.toLinearMap (reindex_trans b a)
  conv_lhs => rw [← determinantInsertionUnrestricted_diagonal x σ⁻¹]
  simp only [TensorProduct.map_map, LinearMap.id_comp, hcomp, mul_inv_cancel,
    Equiv.Perm.one_def, reindex_refl, LinearEquiv.refl_toLinearMap, Equiv.trans_apply,
    Equiv.coe_mulLeft, Equiv.coe_mulRight]
  rw [_root_.mul_assoc τ ρ (σ⁻¹)]

private theorem determinantInsertionAmbient_mem_range {ι : Type*}
    (b : Basis ι R M) (x : symmetricTensors R (⋀[R]^2 M) n) :
    determinantInsertionAmbient R M n x ∈
      LinearMap.range (TensorProduct.map (symmetricTensors R M n).subtype
        (symmetricTensors R M n).subtype) := by
  exact (mem_range_map_symmetricTensors_subtype_iff_reindex b b _).mpr
    (determinantInsertionAmbient_reindex x)

variable [Module.Free R M]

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
  simp only [symmetricDeterminantInsertion, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply, LinearMap.codRestrict_apply]

/-- In the ambient tensor product, determinant insertion is the sum over all permutations
of the right strand after antisymmetrizing each exterior-square slot. -/
theorem map_subtype_symmetricDeterminantInsertion
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
      (symmetricDeterminantInsertion n x) =
      ∑ σ : Equiv.Perm (Fin n),
        TensorProduct.map LinearMap.id (reindex R (fun _ ↦ M) σ).toLinearMap
          (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)
            (PiTensorProduct.map (fun _ : Fin n ↦ exteriorPower.antisymmetrizeTwo)
              (x : ⨂[R]^n (⋀[R]^2 M)))) := by
  rw [map_subtype_symmetricDeterminantInsertion_aux, determinantInsertionAmbient_eq_sum]
  simp only [determinantInsertionUnrestricted]

omit [Module.Free R M] in
private theorem determinantInsertionAmbient_of_le_one (hn : n ≤ 1)
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    determinantInsertionAmbient R M n x = determinantInsertionUnrestricted x := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  rw [determinantInsertionAmbient_eq_sum, Fintype.sum_unique,
    Subsingleton.elim (default : Equiv.Perm (Fin n)) (Equiv.refl _), reindex_refl,
    LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]

/-- In degree zero, determinant insertion sends the scalar one to the tensor of two ones. -/
theorem symmetricDeterminantInsertion_zero_one :
    symmetricDeterminantInsertion 0 ((symmetricTensorsZeroEquiv R (⋀[R]^2 M)).symm 1) =
      (symmetricTensorsZeroEquiv R M).symm 1 ⊗ₜ (symmetricTensorsZeroEquiv R M).symm 1 := by
  let b := Module.Free.chooseBasis R M
  apply map_symmetricTensors_subtype_injective b b
  simp only [map_subtype_symmetricDeterminantInsertion_aux,
    determinantInsertionAmbient_of_le_one zero_le_one, determinantInsertionUnrestricted,
    TensorProduct.map_tmul, Submodule.subtype_apply, coe_symmetricTensorsZeroEquiv_symm_apply,
    algebraMap₀_one, gOne_def, map_tprod]
  rw [show (fun i : Fin 0 ↦ exteriorPower.antisymmetrizeTwo i.elim0) =
    (fun i : Fin 0 ↦ (i.elim0 : M) ⊗ₜ i.elim0) from Subsingleton.elim _ _,
    tensorDistribEquiv_tprod]

/-- Under the degree-one identifications, determinant insertion is exterior antisymmetrization. -/
theorem symmetricDeterminantInsertion_one (z : ⋀[R]^2 M) :
    symmetricDeterminantInsertion 1 ((symmetricTensorsOneEquiv R (⋀[R]^2 M)).symm z) =
      TensorProduct.map (symmetricTensorsOneEquiv R M).symm.toLinearMap
        (symmetricTensorsOneEquiv R M).symm.toLinearMap (exteriorPower.antisymmetrizeTwo z) := by
  let b := Module.Free.chooseBasis R M
  apply map_symmetricTensors_subtype_injective b b
  simp only [map_subtype_symmetricDeterminantInsertion_aux,
    determinantInsertionAmbient_of_le_one le_rfl, determinantInsertionUnrestricted,
    TensorProduct.map_map, coe_symmetricTensorsOneEquiv_symm_apply, map_tprod]
  generalize exteriorPower.antisymmetrizeTwo z = w
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp [tensorDistribEquiv_tprod]
  | add u v hu hv =>
    rw [← TauCeti.TensorPower.oneEquiv_symm_apply, map_add, map_add, map_add]
    rw [TauCeti.TensorPower.oneEquiv_symm_apply, TauCeti.TensorPower.oneEquiv_symm_apply, hu, hv]

omit [Module.Free R M] in
private theorem determinantInsertionUnrestricted_map (f : M →ₗ[R] N)
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    determinantInsertionUnrestricted (mapSymmetricTensors (exteriorPower.map 2 f) n x) =
      TensorProduct.map (PiTensorProduct.map fun _ ↦ f) (PiTensorProduct.map fun _ ↦ f)
        (determinantInsertionUnrestricted x) := by
  simp only [determinantInsertionUnrestricted, coe_mapSymmetricTensors_apply,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, exteriorPower.antisymmetrizeTwo_comp_map]
  rw [PiTensorProduct.map_comp, LinearMap.comp_apply, tensorDistribEquiv_map]

/-- Determinant insertion commutes with linear maps of free coefficient modules,
acting through the exterior square on the source. -/
theorem symmetricDeterminantInsertion_map [Module.Free R N]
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
theorem repr_symmetricDeterminantInsertion_tprod_wedge {ι : Type*}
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
  simp only [map_tprod]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hid : (reindex R (fun _ : Fin n ↦ M) (Equiv.refl (Fin n))).toLinearMap =
      LinearMap.id := by rw [reindex_refl, LinearEquiv.refl_toLinearMap]
  rw [← hid, repr_map_reindex_tensorPower b b, Basis.repr_tensorDistribEquiv,
    Basis.piTensorProduct_repr_tprod_apply]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply, Equiv.refl_apply, exteriorPower.antisymmetrizeTwo_ιMulti, map_sub,
    Finsupp.sub_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- For the pure tensor power of the wedge of distinct basis vectors `b a` and `b c`,
the coefficient at the constant word `a` on the left and `c` on the right is `n!`. -/
theorem repr_symmetricDeterminantInsertion_tprod_wedge_const {ι : Type*}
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
