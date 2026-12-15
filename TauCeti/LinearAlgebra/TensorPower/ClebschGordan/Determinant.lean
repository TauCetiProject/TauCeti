/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.LinearAlgebra.TensorPower.IndependentInvariants
public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
import TauCeti.LinearAlgebra.PiTensorProduct.Flat

/-!
# Determinant insertion on symmetric tensors

Apply exterior antisymmetrization in each slot, collect the first and second tensor factors
into two blocks, and sum over permutations of the second block. The input's simultaneous
permutation invariance makes the result invariant in both blocks independently. This is the
determinant insertion for the integral Clebsch–Gordan map of
[Kings–Loeffler–Zerbes, §5.1](https://arxiv.org/abs/1501.03289v2), using the ordered
wedge convention of the construction at the start of that section.

The ambient single-block permutation sum follows the earlier construction in
[Tau Ceti PR #59335](https://github.com/TauCetiProject/TauCeti/pull/59335).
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

private theorem determinantInsertionAmbient_fixed (x : symmetricTensors R (⋀[R]^2 M) n)
    (σ τ : Equiv.Perm (Fin n)) :
    TensorProduct.map (reindex R (fun _ ↦ M) σ).toLinearMap
        (reindex R (fun _ ↦ M) τ).toLinearMap (determinantInsertionAmbient x) =
      determinantInsertionAmbient x := by
  rw [determinantInsertionAmbient_apply, map_sum]
  apply Fintype.sum_equiv ((Equiv.mulLeft τ).trans (Equiv.mulRight σ⁻¹))
  intro ρ
  have hcomp (a b : Equiv.Perm (Fin n)) :
      (reindex R (fun _ ↦ M) a).toLinearMap ∘ₗ (reindex R (fun _ ↦ M) b).toLinearMap =
        (reindex R (fun _ ↦ M) (a * b)).toLinearMap :=
    LinearMap.ext fun y ↦ reindex_reindex b a y
  conv_lhs => rw [← regroupAntisymmetrization_diagonal x σ⁻¹]
  have hone : (reindex R (fun _ : Fin n ↦ M) (1 : Equiv.Perm (Fin n))).toLinearMap =
      LinearMap.id :=
    congrArg LinearEquiv.toLinearMap (reindex_refl (R := R) (s := fun _ : Fin n ↦ M))
  simp only [lTensor_def, TensorProduct.map_map, LinearMap.id_comp, hcomp, mul_inv_cancel, hone,
    Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
  rw [← _root_.mul_assoc τ ρ σ⁻¹]

variable [Module.Flat R (⨂[R]^n M)] [Module.Flat R (symmetricTensors R M n)]

/-- Insert an exterior-square coefficient into two symmetric factors by antisymmetrizing
each slot and summing over the permutations of the second block after regrouping. -/
noncomputable def symmetricDeterminantInsertion (n : ℕ)
    [Module.Flat R (⨂[R]^n M)] [Module.Flat R (symmetricTensors R M n)] :
    symmetricTensors R (⋀[R]^2 M) n →ₗ[R] symmetricTensors R M n ⊗[R] symmetricTensors R M n :=
  determinantInsertionAmbient.codRestrictOfInjective _
    (Module.Flat.tensorProduct_mapIncl_injective_of_right
      (symmetricTensors R M n) (symmetricTensors R M n)) fun x ↦
      (mem_range_map_symmetricTensors_subtype_iff _).2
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
theorem symmetricDeterminantInsertion_zero
    [Module.Flat R (⨂[R]^0 M)] [Module.Flat R (symmetricTensors R M 0)] :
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
theorem symmetricDeterminantInsertion_one
    [Module.Flat R (⨂[R]^1 M)] [Module.Flat R (symmetricTensors R M 1)] (w : ⋀[R]^2 M) :
    TensorProduct.congr (symmetricTensorsOneEquiv R M) (symmetricTensorsOneEquiv R M)
      (symmetricDeterminantInsertion 1 ((symmetricTensorsOneEquiv R (⋀[R]^2 M)).symm w)) =
        antisymmetrizeTwo w := by
  let e := (TauCeti.TensorPower.oneEquiv R M).toLinearMap
  have he : (symmetricTensorsOneEquiv R M).toLinearMap =
      e ∘ₗ (symmetricTensors R M 1).subtype :=
    LinearMap.ext fun x ↦ symmetricTensorsOneEquiv_apply x
  have hd (z : ⨂[R]^1 (M ⊗[R] M)) :
      TensorProduct.map e e (tensorDistribEquiv R (fun _ : Fin 1 ↦ M) (fun _ ↦ M) z) =
        TauCeti.TensorPower.oneEquiv R (M ⊗[R] M) z := by
    refine LinearMap.congr_fun (g := (TauCeti.TensorPower.oneEquiv R (M ⊗[R] M)).toLinearMap)
      (f := TensorProduct.map e e ∘ₗ
        (tensorDistribEquiv R (fun _ : Fin 1 ↦ M) (fun _ ↦ M)).toLinearMap) ?_ z
    apply PiTensorProduct.ext_tprod_tmul
    intro x y
    simp [e]
  rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr, he, TensorProduct.map_comp,
    LinearMap.comp_apply, map_subtype_symmetricDeterminantInsertion_of_subsingleton]
  simp [hd]

omit [Module.Flat R (⨂[R]^n M)] [Module.Flat R (symmetricTensors R M n)] in
private theorem regroupAntisymmetrization_map (f : M →ₗ[R] N)
    (x : symmetricTensors R (⋀[R]^2 M) n) :
    regroupAntisymmetrization (mapSymmetricTensors (exteriorPower.map 2 f) n x) =
      TensorProduct.map (PiTensorProduct.map fun _ ↦ f) (PiTensorProduct.map fun _ ↦ f)
        (regroupAntisymmetrization x) := by
  simp only [regroupAntisymmetrization, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.subtype_apply, coe_mapSymmetricTensors_apply,
    ← LinearMap.comp_apply (PiTensorProduct.map fun _ ↦ antisymmetrizeTwo),
    ← PiTensorProduct.map_comp, antisymmetrizeTwo_comp_map]
  rw [PiTensorProduct.map_comp, LinearMap.comp_apply, tensorDistribEquiv_map]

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
  have hsub :
      (symmetricTensors R N n).subtype ∘ₗ mapSymmetricTensors f n =
        (PiTensorProduct.map fun _ : Fin n ↦ f) ∘ₗ (symmetricTensors R M n).subtype :=
    LinearMap.ext fun y ↦ coe_mapSymmetricTensors_apply f y
  simp only [symmetricDeterminantInsertion, codRestrictOfInjective_comp_apply,
    TensorProduct.map_map, hsub, TensorProduct.map_comp, LinearMap.comp_apply,
    determinantInsertionAmbient_apply, regroupAntisymmetrization_map, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [lTensor_def, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
    ← PiTensorProduct.map_comp_reindex_eq (fun _ : Fin n ↦ f)]

/-- The word coordinate of determinant insertion on a pure power of a wedge is the
permanent of the corresponding matrix of two-by-two minors. Coordinates are read in the
two ordinary tensor powers through the inclusion of the symmetric factors. -/
theorem repr_symmetricDeterminantInsertion_tprod_wedge {ι : Type*}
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
  let B := (Basis.piTensorProduct fun _ : Fin n ↦ b).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ b)
  let C := Basis.piTensorProduct fun _ : Fin n ↦ b.tensorProduct b
  have h : B.coord (s, t) ∘ₗ (reindex R (fun _ ↦ M) σ).toLinearMap.lTensor _ ∘ₗ
        (tensorDistribEquiv R (fun _ : Fin n ↦ M) (fun _ ↦ M)).toLinearMap =
      C.coord (fun i ↦ (s i, t (σ i))) := by
    apply PiTensorProduct.ext_tprod_tmul
    intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorDistribEquiv_tprod,
      lTensor_tmul, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply,
      Basis.piTensorProduct_repr_reindex, Basis.piTensorProduct_repr_tprod_apply,
      Function.comp_apply, smul_eq_mul, B, C, Finset.prod_mul_distrib]
  rw [PiTensorProduct.map_tprod]
  have hw := LinearMap.congr_fun h
    (tprod R fun _ : Fin n ↦ antisymmetrizeTwo (exteriorPower.ιMulti R 2 ![u, v]))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.coord_apply,
    exteriorPower.antisymmetrizeTwo_ιMulti, C, Basis.piTensorProduct_repr_tprod_apply, map_sub,
    Finsupp.sub_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at hw
  simpa only [B, exteriorPower.antisymmetrizeTwo_ιMulti, mul_comm] using hw

/-- For distinct basis vectors, the coordinate at the two ordered constant words in the
insertion of their wedge power is the factorial of the degree. -/
theorem repr_symmetricDeterminantInsertion_tprod_wedge_const {ι : Type*}
    (b : Basis ι R M) {a c : ι} (hac : a ≠ c) :
    ((Basis.piTensorProduct fun _ : Fin n ↦ b).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ b)).repr
      (TensorProduct.map (symmetricTensors R M n).subtype (symmetricTensors R M n).subtype
        (symmetricDeterminantInsertion n
          ⟨tprod R (fun _ : Fin n ↦ exteriorPower.ιMulti R 2 ![b a, b c]),
            tprod_const_mem_symmetricTensors _⟩)) (fun _ ↦ a, fun _ ↦ c) =
      (n.factorial : R) := by
  classical
  rw [repr_symmetricDeterminantInsertion_tprod_wedge]
  simp [hac, hac.symm, Fintype.card_perm]

end TensorPower
