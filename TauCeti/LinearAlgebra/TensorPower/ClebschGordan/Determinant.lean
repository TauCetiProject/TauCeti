/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.IndependentInvariants

/-!
# Determinant insertion on symmetric tensors

Apply exterior antisymmetrization in each slot, collect the first and second tensor factors
into two blocks, and sum over permutations of the second block. The input's simultaneous
permutation invariance makes the result invariant in both blocks independently. This is the
determinant insertion for the integral Clebsch–Gordan map with the normalization of the
explicit formulas in [KLZ15, Proposition 5.1.2](https://arxiv.org/abs/1501.03289v2) and
[KLZ17, proof of Theorem 6.2.4(1)](https://arxiv.org/abs/1503.02888v6) at `k = k′ = j`.
For the ordered wedge `u ∧ v` of two distinct basis vectors, the coefficient at the
constant words `(u^[j], v^[j])` is `j!`, and at the reversed words it is `(-1)^j j!`.
This order follows the binary antisymmetrization `u ⊗ v - v ⊗ u` and corrects the strand
sign in the displayed formula of KLZ15, Proposition 5.1.2.

The literal `j`-th shuffle power of the binary antisymmetrization in KLZ15, Definition
5.1.1, counts an additional `j!` from the common permutation of both blocks. It is `j!`
times the insertion used here. The single-block sum gives the explicit-formula
normalization integrally, without dividing by a factorial.
-/

public section

open Module PiTensorProduct LinearMap
open scoped TensorProduct
open exteriorPower (antisymmetrizeTwo antisymmetrizeTwo_comp_map)

namespace TensorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

private noncomputable def regroupAntisymmetrization :
    symmetricTensors R (⋀[R]^2 M) n →ₗ[R] (⨂[R]^n M) ⊗[R] (⨂[R]^n M) :=
  (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)).toLinearMap ∘ₗ
    PiTensorProduct.map (fun _ ↦ antisymmetrizeTwo) ∘ₗ
    (symmetricTensors R (⋀[R]^2 M) n).subtype

private theorem regroupAntisymmetrization_diagonal (x : symmetricTensors R (⋀[R]^2 M) n)
    (σ : Equiv.Perm (Fin n)) :
    TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
        (reindex R (fun _ ↦ M) σ).toLinearMap (regroupAntisymmetrization x) =
      regroupAntisymmetrization x := by
  simp only [regroupAntisymmetrization, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.subtype_apply]
  rw [← tensorDistribEquiv_reindex, ← PiTensorProduct.map_reindex (fun _ ↦ antisymmetrizeTwo),
    (mem_symmetricTensors.mp x.property) σ]

private noncomputable def determinantInsertionAmbient :
    symmetricTensors R (⋀[R]^2 M) n →ₗ[R] (⨂[R]^n M) ⊗[R] (⨂[R]^n M) :=
  ∑ σ : Equiv.Perm (Fin n),
    (reindex R (fun _ ↦ M) σ).toLinearMap.lTensor _ ∘ₗ regroupAntisymmetrization

private theorem determinantInsertionAmbient_apply (x : symmetricTensors R (⋀[R]^2 M) n) :
    determinantInsertionAmbient x = ∑ σ : Equiv.Perm (Fin n),
      (reindex R (fun _ ↦ M) σ).toLinearMap.lTensor _ (regroupAntisymmetrization x) := by
  simp [determinantInsertionAmbient]

private theorem reindex_perm_comp (a b : Equiv.Perm (Fin n)) :
    (reindex R (fun _ ↦ M) a).toLinearMap ∘ₗ (reindex R (fun _ ↦ M) b).toLinearMap =
      (reindex R (fun _ ↦ M) (a * b)).toLinearMap := by
  rw [Equiv.Perm.mul_def, ← reindex_trans]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]

private theorem determinantInsertionAmbient_fixed (x : symmetricTensors R (⋀[R]^2 M) n)
    (σ τ : Equiv.Perm (Fin n)) :
    TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
        (reindex R (fun _ ↦ M) τ).toLinearMap (determinantInsertionAmbient x) =
      determinantInsertionAmbient x := by
  rw [determinantInsertionAmbient_apply, map_sum]
  apply Fintype.sum_equiv ((Equiv.mulLeft τ).trans (Equiv.mulRight σ⁻¹))
  intro ρ
  conv_lhs => rw [← regroupAntisymmetrization_diagonal x σ⁻¹]
  simp only [lTensor_def, TensorProduct.map_map, LinearMap.id_comp,
    reindex_perm_comp, mul_inv_cancel,
    Equiv.Perm.one_def, reindex_refl, LinearEquiv.refl_toLinearMap,
    Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, ← _root_.mul_assoc τ ρ σ⁻¹]

variable [Module.Flat R (⨂[R]^n M)] [Module.Flat R (symmetricTensors R M n)]

/-- Insert an exterior-square coefficient into two symmetric factors by antisymmetrizing
each slot and summing over the permutations of the second block after regrouping. -/
noncomputable def symmetricDeterminantInsertion (n : ℕ)
    [Module.Flat R (⨂[R]^n M)] [Module.Flat R (symmetricTensors R M n)] :
    symmetricTensors R (⋀[R]^2 M) n →ₗ[R] symmetricTensors R M n ⊗[R] symmetricTensors R M n :=
  determinantInsertionAmbient.codRestrictOfInjective _
    (Module.Flat.tensorProduct_mapIncl_injective_of_right
      (symmetricTensors R M n) (symmetricTensors R M n)) fun x ↦
      (TensorProduct.mem_range_map_symmetricTensors_subtype_iff _).2
        ⟨fun σ ↦ by
          simpa only [reindex_refl, LinearEquiv.refl_toLinearMap, rTensor_def] using
            determinantInsertionAmbient_fixed x σ (Equiv.refl _),
         fun τ ↦ by
          simpa only [reindex_refl, LinearEquiv.refl_toLinearMap, lTensor_def] using
            determinantInsertionAmbient_fixed x (Equiv.refl _) τ⟩

/-- The determinant insertion in ordinary tensor coordinates is the sum over the second
block of the regrouped tensor of antisymmetrized exterior-square slots. -/
@[simp]
theorem map_subtype_symmetricDeterminantInsertion (x : symmetricTensors R (⋀[R]^2 M) n) :
    TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
        (symmetricDeterminantInsertion n x) =
      ∑ σ : Equiv.Perm (Fin n), (reindex R (fun _ ↦ M) σ).toLinearMap.lTensor _
        (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)
          (PiTensorProduct.map (fun _ : Fin n ↦ antisymmetrizeTwo) (x : ⨂[R]^n (⋀[R]^2 M)))) := by
  simp only [symmetricDeterminantInsertion, codRestrictOfInjective_comp_apply,
    determinantInsertionAmbient_apply, regroupAntisymmetrization, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]

private theorem map_subtype_symmetricDeterminantInsertion_of_subsingleton [Subsingleton (Fin n)]
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
        (symmetricDeterminantInsertion n x) =
      tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)
        (PiTensorProduct.map (fun _ : Fin n ↦ antisymmetrizeTwo) (x : ⨂[R]^n (⋀[R]^2 M))) := by
  rw [map_subtype_symmetricDeterminantInsertion, Fintype.sum_subsingleton _ (Equiv.refl (Fin n))]
  simp only [reindex_refl, LinearEquiv.refl_toLinearMap, lTensor_id, LinearMap.id_apply]

/-- The empty tensor maps to the tensor product of the two empty tensors. -/
@[simp]
theorem symmetricDeterminantInsertion_zero :
    symmetricDeterminantInsertion 0
        ((symmetricTensorsZeroEquiv R (⋀[R]^2 M)).symm 1) =
      (symmetricTensorsZeroEquiv R M).symm 1 ⊗ₜ[R] (symmetricTensorsZeroEquiv R M).symm 1 := by
  apply Module.Flat.tensorProduct_mapIncl_injective_of_right
    (symmetricTensors R _ 0) (symmetricTensors R _ 0)
  rw [map_subtype_symmetricDeterminantInsertion_of_subsingleton, TensorProduct.map_tmul]
  simp only [Submodule.subtype_apply, coe_symmetricTensorsZeroEquiv_symm_apply, algebraMap₀_one,
    gOne_def, PiTensorProduct.map_tprod]
  have h : (fun i : Fin 0 ↦ antisymmetrizeTwo (Fin.elim0 i)) =
      (fun i : Fin 0 ↦ (Fin.elim0 i : M) ⊗ₜ[R] (Fin.elim0 i : M)) := Subsingleton.elim _ _
  rw [h, tensorDistribEquiv_tprod]

/-- In degree one, determinant insertion is binary antisymmetrization under the
degree-one identifications. -/
@[simp]
theorem symmetricDeterminantInsertion_one [Module.Flat R M] (w : ⋀[R]^2 M) :
    TensorProduct.congr (symmetricTensorsOneEquiv R M) (symmetricTensorsOneEquiv R M)
      (symmetricDeterminantInsertion 1 ((symmetricTensorsOneEquiv R (⋀[R]^2 M)).symm w)) =
        antisymmetrizeTwo w := by
  let e := (TauCeti.TensorPower.oneEquiv R M).toLinearMap
  have he : (symmetricTensorsOneEquiv R M).toLinearMap =
      e ∘ₗ (symmetricTensors R M 1).subtype :=
    LinearMap.ext fun x ↦ symmetricTensorsOneEquiv_apply x
  rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr, he, TensorProduct.map_comp,
    LinearMap.comp_apply, map_subtype_symmetricDeterminantInsertion_of_subsingleton]
  simp [e]

omit [Module.Flat R (⨂[R]^n M)] [Module.Flat R (symmetricTensors R M n)] in
private theorem regroupAntisymmetrization_map (f : M →ₗ[R] N)
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    regroupAntisymmetrization (mapSymmetricTensors (exteriorPower.map 2 f) n x) =
      TensorProduct.map (PiTensorProduct.map fun _ ↦ f) (PiTensorProduct.map fun _ ↦ f)
        (regroupAntisymmetrization x) := by
  rw [← LinearMap.comp_apply, regroupAntisymmetrization, LinearMap.comp_assoc, LinearMap.comp_assoc,
    subtype_comp_mapSymmetricTensors,
    ← LinearMap.comp_assoc _ _ (PiTensorProduct.map fun _ ↦ antisymmetrizeTwo),
    ← PiTensorProduct.map_comp, antisymmetrizeTwo_comp_map, PiTensorProduct.map_comp]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorDistribEquiv_map,
    regroupAntisymmetrization]

/-- Determinant insertion commutes with coefficient maps, acting on the source via the exterior
square, when the ordinary and symmetric tensor powers are flat. -/
theorem symmetricDeterminantInsertion_map
    [Module.Flat R (⨂[R]^n N)] [Module.Flat R (symmetricTensors R N n)]
    (f : M →ₗ[R] N) (x : symmetricTensors R (⋀[R]^2 M) n) :
    symmetricDeterminantInsertion n (mapSymmetricTensors (exteriorPower.map 2 f) n x) =
      TensorProduct.map (mapSymmetricTensors f n) (mapSymmetricTensors f n)
        (symmetricDeterminantInsertion n x) := by
  apply Module.Flat.tensorProduct_mapIncl_injective_of_right
    (symmetricTensors R _ n) (symmetricTensors R _ n)
  simp only [symmetricDeterminantInsertion, codRestrictOfInjective_comp_apply,
    TensorProduct.map_map, subtype_comp_mapSymmetricTensors, TensorProduct.map_comp,
    LinearMap.comp_apply,
    determinantInsertionAmbient_apply, regroupAntisymmetrization_map, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [LinearMap.lTensor_map, LinearMap.map_lTensor,
    ← PiTensorProduct.map_comp_reindex_eq (fun _ : Fin n ↦ f)]

/-- The word coordinate of determinant insertion on a pure power of a wedge is the
permanent of the corresponding matrix of two-by-two minors. Coordinates are read in the
two ordinary tensor powers through the inclusion of the symmetric factors. -/
theorem _root_.Module.Basis.repr_symmetricDeterminantInsertion_tprod_ιMulti {ι : Type*}
    (b : Basis ι R M) (u v : M) (s t : Fin n → ι) :
    ((Basis.piTensorProduct fun _ : Fin n ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ b)).repr
      (TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
        (symmetricDeterminantInsertion n
          ⟨tprod R (fun _ : Fin n ↦ exteriorPower.ιMulti R 2 ![u, v]),
            tprod_const_mem_symmetricTensors _⟩)) (s, t) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        (b.repr u (s i) * b.repr v (t (σ i)) - b.repr v (s i) * b.repr u (t (σ i))) := by
  classical
  rw [map_subtype_symmetricDeterminantInsertion, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Module.Basis.tensorProduct_repr_lTensor_reindex,
    Module.Basis.tensorProduct_repr_tensorDistribEquiv,
    PiTensorProduct.map_tprod]
  simp only [exteriorPower.antisymmetrizeTwo_ιMulti, Basis.piTensorProduct_repr_tprod_apply,
    map_sub, Finsupp.sub_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    Function.comp_apply, mul_comm]

/-- For distinct basis vectors, the coordinate at the two ordered constant words in the
insertion of their wedge power is the factorial of the degree. -/
theorem _root_.Module.Basis.repr_symmetricDeterminantInsertion_tprod_ιMulti_const {ι : Type*}
    (b : Basis ι R M) {a c : ι} (hac : a ≠ c) :
    ((Basis.piTensorProduct fun _ : Fin n ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ b)).repr
      (TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
        (symmetricDeterminantInsertion n
          ⟨tprod R (fun _ : Fin n ↦ exteriorPower.ιMulti R 2 ![b a, b c]),
            tprod_const_mem_symmetricTensors _⟩)) (fun _ ↦ a, fun _ ↦ c) =
      (n.factorial : R) := by
  classical
  rw [b.repr_symmetricDeterminantInsertion_tprod_ιMulti]
  simp [hac, hac.symm, Fintype.card_perm]

end TensorPower
