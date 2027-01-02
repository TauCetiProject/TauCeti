/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.AlgebraCup

/-!
# Degree-zero cohomology as an algebra

The equalizer of the two cofaces is a subalgebra of the degree-zero term. The canonical
linear equivalence with zeroth cohomology identifies its multiplication with cup product.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open scoped Simplicial

universe u

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [CommRing A] (B : CosimplicialObject (CommAlgCat.{u} A))

/-- Degree-zero cohomology as a commutative algebra. -/
abbrev algebraZero : Subalgebra A (B.obj ⦋0⦌) := AlgHom.equalizer (B.δ 0).hom (B.δ 1).hom

/-- The kernel of the first differential is the equalizer of the two cofaces. -/
theorem mem_algebraZero_iff (x : B.obj ⦋0⦌) :
    x ∈ B.algebraZero ↔ (B.algebraComplex.d 0 1).hom x = 0 :=
  (B.algebraComplex_d_zero_iff x).symm

/-- The linear equivalence taking an element of the equalizer to its cohomology class. -/
@[expose] def algebraZeroEquiv : B.algebraZero ≃ₗ[A] B.algebraComplex.homology 0 :=
  let f : B.algebraZero →ₗ[A] B.algebraComplex.cycles 0 :=
    { toFun := fun x ↦ B.algebraComplex.moduleCatCyclesMk x.val 1 (by simp)
        (B.algebraComplex_d_zero x.property)
      map_add' := fun x y ↦ B.algebraComplex.moduleCat_iCycles_injective 0 (by
        erw [map_add, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk,
          iCycles_moduleCatCyclesMk]
        rfl)
      map_smul' := fun a x ↦ B.algebraComplex.moduleCat_iCycles_injective 0 (by
        rw [RingHom.id_apply, map_smul]
        erw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
        rfl) }
  LinearEquiv.ofBijective ((B.algebraComplex.homologyπ 0).hom.comp f) (by
    have hf (x : B.algebraZero) : (B.algebraComplex.iCycles 0).hom (f x) = x.val :=
      by unfold f; dsimp; erw [iCycles_moduleCatCyclesMk]
    have h := B.algebraComplex.isIso_homologyπ 0 0 (by simp) (B.algebraComplex.shape _ _ (by simp))
    constructor
    · intro x y he
      have e : f x = f y := (ModuleCat.mono_iff_injective
        (B.algebraComplex.homologyπ 0)).mp inferInstance he
      exact Subtype.ext ((hf x).symm.trans ((congrArg (B.algebraComplex.iCycles 0).hom e).trans
        (hf y)))
    · intro a
      obtain ⟨z, rfl⟩ := B.algebraComplex.moduleCat_homologyπ_surjective 0 a
      let x : B.algebraZero := ⟨(B.algebraComplex.iCycles 0).hom z,
        (B.mem_algebraZero_iff _).mpr (B.algebraComplex.moduleCat_d_iCycles_apply _ _ z)⟩
      exact ⟨x, congrArg (B.algebraComplex.homologyπ 0).hom
        (B.algebraComplex.moduleCat_iCycles_injective 0 (hf x))⟩)

theorem algebraZeroEquiv_apply (x : B.algebraZero) :
    B.algebraZeroEquiv x = B.classZero x.val x.property := rfl

theorem algebraZeroEquiv_one : B.algebraZeroEquiv 1 = B.cupUnit := rfl

theorem algebraZeroEquiv_mul (x y : B.algebraZero) :
    B.algebraZeroEquiv (x * y) =
      B.cupProduct 0 0 0 rfl (B.algebraZeroEquiv x) (B.algebraZeroEquiv y) := by
  simp only [algebraZeroEquiv_apply, classZero, cupProduct,
    TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ]
  congr 1
  apply B.algebraComplex.moduleCat_iCycles_injective
  erw [iCycles_moduleCatCyclesMk, TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂,
    iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  erw [mulPairing_cupBilin_apply, TauCeti.SimplexCategory.subinterval_zero_eq_id, Functor.map_id]
  rfl

end CategoryTheory.CosimplicialObject
