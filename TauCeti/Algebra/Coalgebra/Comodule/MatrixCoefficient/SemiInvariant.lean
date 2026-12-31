/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.DirectSum
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
import TauCeti.Algebra.DirectSum.Exact
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Flat.Basic

/-!
# Right semi-invariants in a Peter–Weyl decomposition

Suppose the matrix coefficients identify a coalgebra `C` with the direct sum of
`Mᵢ* ⊗ Mᵢ`. For example, the algebraic Peter–Weyl theorem gives this identification
for the simple representations of a linearly reductive group over an algebraically
closed field. Assume each dual is flat over the base ring, as is automatic over a field.
Right translation acts on the second factor. Consequently the same
coefficient map identifies the right semi-invariants in `C` with the direct sum of
`Mᵢ* ⊗ Mᵢᵍ`, where `Mᵢᵍ` denotes the semi-invariants along a given linear map `f`.

For a subgroup with coordinate map `f` and `g = 1`, this computes the regular functions
invariant under right translation by the subgroup. The condition is on the coaction,
so it tests the whole subgroup scheme even over a finite field.
-/

public noncomputable section

open TensorProduct
open scoped DirectSum

namespace TauCeti.Comodule

variable {R C D ι : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] (f : C →ₗ[R] D) (g : D)

private def defect (V : Type*) [AddCommGroup V] [Module R V] [Comodule R C V] :
    V →ₗ[R] V ⊗[R] D :=
  f.lTensor V ∘ₗ coact (R := R) (C := C) - (TensorProduct.mk R V D).flip g

private theorem ker_defect (V : Type*) [AddCommGroup V] [Module R V] [Comodule R C V] :
    LinearMap.ker (defect f g V) = f.semiInvariants g V := by
  ext v
  simp [defect, sub_eq_zero]

variable [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, Comodule R C (M i)]

private theorem defect_comp_directSumMatrixCoefficientTensor :
    defect f g C ∘ₗ directSumMatrixCoefficientTensor (C := C) M =
      (directSumMatrixCoefficientTensor (C := C) M).rTensor D ∘ₗ
        (directSumLeft R R (fun i ↦ Module.Dual R (M i) ⊗[R] M i) D).symm.toLinearMap ∘ₗ
          DirectSum.lmap (fun i ↦
            (TensorProduct.assoc R (Module.Dual R (M i)) (M i) D).symm.toLinearMap ∘ₗ
              (defect f g (M i)).lTensor (Module.Dual R (M i))) := by
  refine DirectSum.linearMap_ext R fun i ↦ ?_
  apply TensorProduct.ext'
  intro φ m
  simp only [LinearMap.comp_apply, directSumMatrixCoefficientTensor_lof,
    matrixCoefficientTensor_tmul, defect, LinearMap.sub_apply, instSelf_coact,
    comul_matrixCoefficient, LinearMap.flip_apply, mk_apply, DirectSum.lmap_lof,
    LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, tmul_sub]
  -- Group the maps after tensoring so that subtraction is taken in C ⊗ D.
  let L := (directSumMatrixCoefficientTensor (C := C) M).rTensor D ∘ₗ
    (directSumLeft R R (fun i ↦ Module.Dual R (M i) ⊗[R] M i) D).symm.toLinearMap ∘ₗ
      DirectSum.lof R ι (fun i ↦ Module.Dual R (M i) ⊗[R] M i ⊗[R] D) i ∘ₗ
        (TensorProduct.assoc R (Module.Dual R (M i)) (M i) D).symm.toLinearMap
  refine Eq.trans ?_ (map_sub L (φ ⊗ₜ[R] f.lTensor (M i) (coact (C := C) m))
    (φ ⊗ₜ[R] (m ⊗ₜ[R] g))).symm
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, assoc_symm_tmul,
    directSumLeft_symm_lof_tmul, LinearMap.rTensor_tmul, directSumMatrixCoefficientTensor_lof,
    matrixCoefficientTensor_tmul]
  congr 1
  generalize coact (R := R) (C := C) m = z
  induction z with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul x y => simp [directSumLeft_symm_lof_tmul]

variable [∀ i, Module.Flat R (Module.Dual R (M i))]

/-- Under a bijective coefficient map, restricting the vector in each coefficient to
the semi-invariants gives exactly the right semi-invariants of the regular comodule. -/
theorem range_directSumMatrixCoefficientTensor_comp_lmap_semiInvariants
    (h : Function.Bijective (directSumMatrixCoefficientTensor (R := R) (C := C) M)) :
    LinearMap.range (directSumMatrixCoefficientTensor (C := C) M ∘ₗ
      DirectSum.lmap (fun i ↦ (f.semiInvariants g (M i)).subtype.lTensor
        (Module.Dual R (M i)))) = f.semiInvariants g C := by
  let e := LinearEquiv.ofBijective _ h
  have hinj : Function.Injective
      ((directSumMatrixCoefficientTensor (R := R) (C := C) M).rTensor D) :=
    (e.rTensor D).injective
  ext c
  obtain ⟨x, rfl⟩ := h.surjective c
  rw [LinearMap.range_comp, Submodule.mem_map, ← ker_defect, LinearMap.mem_ker]
  rw [← LinearMap.comp_apply, defect_comp_directSumMatrixCoefficientTensor,
    LinearMap.comp_apply,
    map_eq_zero_iff _ hinj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    map_eq_zero_iff _ (LinearEquiv.injective _)]
  simp only [h.injective.eq_iff, exists_eq_right]
  -- Each equation now involves only the vector factor of a single summand.
  symm
  apply DirectSum.exact_lmap_iff.mpr _ x
  intro i
  rw [← ker_defect]
  intro y
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    map_eq_zero_iff _ (LinearEquiv.injective _)]
  exact Module.Flat.lTensor_exact _ (LinearMap.exact_subtype_ker_map _) y

/-- The Peter–Weyl coefficient isomorphism restricted to right semi-invariants.
For a subgroup and the trivial character this is the decomposition of right invariants. -/
def peterWeylSemiInvariantsEquiv
    (h : Function.Bijective (directSumMatrixCoefficientTensor (R := R) (C := C) M)) :
    (⨁ i, Module.Dual R (M i) ⊗[R] f.semiInvariants g (M i)) ≃ₗ[R] f.semiInvariants g C :=
  (LinearEquiv.ofInjective (directSumMatrixCoefficientTensor (C := C) M ∘ₗ
    DirectSum.lmap (fun i ↦ (f.semiInvariants g (M i)).subtype.lTensor
      (Module.Dual R (M i)))) (h.injective.comp <| (DirectSum.lmap_injective _).mpr fun _ ↦
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))).trans
      (LinearEquiv.ofEq _ _
        (range_directSumMatrixCoefficientTensor_comp_lmap_semiInvariants f g M h))

/-- On each summand the restricted isomorphism still takes the ordinary matrix coefficient. -/
@[simp]
theorem peterWeylSemiInvariantsEquiv_lof_tmul
    (h : Function.Bijective (directSumMatrixCoefficientTensor (R := R) (C := C) M))
    (i : ι) (φ : Module.Dual R (M i)) (m : f.semiInvariants g (M i)) :
    (peterWeylSemiInvariantsEquiv f g M h (DirectSum.lof R ι _ i (φ ⊗ₜ[R] m)) : C) =
      matrixCoefficient (C := C) φ (m : M i) := by
  simp [peterWeylSemiInvariantsEquiv]

/-- The inverse places a semi-invariant coefficient in its original summand. -/
@[simp]
theorem peterWeylSemiInvariantsEquiv_symm_matrixCoefficient
    (h : Function.Bijective (directSumMatrixCoefficientTensor (R := R) (C := C) M))
    (i : ι) (φ : Module.Dual R (M i)) (m : f.semiInvariants g (M i)) :
    (peterWeylSemiInvariantsEquiv f g M h).symm
      ⟨matrixCoefficient (C := C) φ (m : M i), by
        simpa only [matrixCoefficientHom_apply] using
          (matrixCoefficientHom (C := C) φ).map_mem_semiInvariants m.property⟩ =
      DirectSum.lof R ι (fun j ↦ Module.Dual R (M j) ⊗[R] f.semiInvariants g (M j))
        i (φ ⊗ₜ[R] m) := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (peterWeylSemiInvariantsEquiv_lof_tmul f g M h i φ m).symm

end TauCeti.Comodule
