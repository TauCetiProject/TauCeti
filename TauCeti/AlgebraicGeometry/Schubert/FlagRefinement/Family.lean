/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.LiftEquiv
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.Algebra.Algebra.Tower

/-!
# Recognizing families of flag refinements over an affine base

Fix a flag `F` of quotient ranks `q ∘ e` over an `R`-algebra `A`. On any test algebra
`B` over `A`, `refinementsEquiv` identifies the lifts through the forgetful morphism
with `Refinements F B`, the flags of ranks `q` having the prescribed kernels of the given
flag `F` at the retained indices `e i`.

If these refinements are naturally classified by flags in an `A`-module `N`, then
`flagFamilyEquiv` and `AffineLiftEquiv.isPullback_lift` identify the flag scheme of `N`
with the pullback of the forgetful morphism along the given family.

Adapted from Richard Eager's `Grassmannians.Refinement.Family`.
-/

public section

open CategoryTheory AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.FlagRefinement

noncomputable section

universe u v w

/-- Refinements of `F` after extension to `B`. Every retained kernel agrees with its
extension of scalars, including when the index map repeats a step. -/
abbrev Refinements {R : Type v} {A : Type u} {M : Type w} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] {n m : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}
    (F : Steps A (A ⊗[R] M) (q ∘ e)) (B : Type u) [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] :=
  {W : Steps B (B ⊗[R] M) q //
    ∀ i, W.val (e i) = Module.Grassmannian.map (IsScalarTower.toAlgHom R A B) (F.val i)}

variable {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  {n m : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n} (he : Monotone e)
  (F : Steps A (A ⊗[R] M) (q ∘ e))

local notation "g" => Over.Hom.left (flagSchemeForget R M q he)
local notation "y" => Over.Hom.left (flagSchemeHomEquiv.symm F)

variable {B : Type u} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The fiber on affine points of a forgetful map consists of the flags restricting
to the given family at each retained index. -/
def refinementsEquiv (B : Type u) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    {b : Spec (.of B) ⟶ (flagScheme R M q).left //
      b ≫ g = Spec.algebraMap A B ≫ y} ≃ Refinements F B where
  toFun b := by
    let w : Over.mk (Spec.algebraMap R B) ⟶ flagScheme R M q :=
      Over.homMk b.val (comp_hom_eq_algebraMap_of_comp_flagSchemeForget he F b.val b.property)
    refine ⟨flagSchemeHomEquiv w, fun i ↦ ?_⟩
    rw [← flagSchemeHomEquiv_comp_flagSchemeForget he w]
    have h := flagSchemeHomEquiv_apply_of_comp (IsScalarTower.toAlgHom R A B)
      (flagSchemeHomEquiv.symm F) (w ≫ flagSchemeForget R M q he) (by
        simpa only [w, IsScalarTower.coe_toAlgHom, Over.comp_left, Over.homMk_left,
          Spec.algebraMap] using b.property.symm) i
    rwa [Equiv.apply_symm_apply] at h
  invFun W := by
    refine ⟨(flagSchemeHomEquiv.symm W.val).left, flagScheme_hom_ext ?_ ?_⟩
    · simp only [Category.assoc, Over.w, Over.mk_hom]
      exact (Spec.algebraMap_comp_algebraMap R A B).symm
    intro i
    simp only [Category.assoc, flagSchemeForget_π, flagSchemeHomEquiv_symm_apply_π,
      W.property, toSchemeHom_map, IsScalarTower.coe_toAlgHom, Spec.algebraMap]
  left_inv b := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, Over.Hom.left, Over.homMk_left]
  right_inv W := by
    apply Subtype.ext
    simp only [Over.homMk_eta, Equiv.apply_symm_apply]

/-- The underlying flag of a lift is the flag in `B ⊗[R] M` classified by its `B`-point
over `Spec R`. -/
@[simp]
theorem refinementsEquiv_apply_val (b : {b : Spec (.of B) ⟶ (flagScheme R M q).left //
    b ≫ g = Spec.algebraMap A B ≫ y}) :
    (refinementsEquiv he F B b).val =
      flagSchemeHomEquiv
        (Over.homMk b.val
          (comp_hom_eq_algebraMap_of_comp_flagSchemeForget he F b.val b.property)) :=
  (rfl)

/-- The inverse sends the entire refinement to its classifying morphism. -/
@[simp]
theorem refinementsEquiv_symm_apply_val (W : Refinements F B) :
    ((refinementsEquiv he F B).symm W).val = (flagSchemeHomEquiv.symm W.val).left :=
  (rfl)

variable {N : Type u} [AddCommGroup N] [Module A N] {k : ℕ} (r : Fin k → ℕ)
  (E : ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B],
    Steps B (B ⊗[A] N) r ≃ Refinements F B)
  (nat : ∀ (B C : Type u) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C] (φ : B →ₐ[A] C)
    (S : Steps B (B ⊗[A] N) r) (S' : Steps C (C ⊗[A] N) r),
    (∀ i, S'.val i = map φ (S.val i)) →
      ∀ i, (E C S').val.val i = map (φ.restrictScalars R) ((E B S).val.val i))

/-- A natural classification of refinements by flags in `N` makes its flag scheme a
parameter scheme for lifts of the family. -/
def flagFamilyEquiv : AffineLiftEquiv (flagScheme A N r) g y where
  equiv B _ _ := by
    letI : Algebra R B := Algebra.restrictScalars R A B
    haveI : IsScalarTower R A B := IsScalarTower.restrictScalars R A B
    exact flagSchemeHomEquiv.trans ((E B).trans (refinementsEquiv he F B).symm)
  natural B C _ _ _ _ φ b c hc := by
    let _ : Algebra R B := Algebra.restrictScalars R A B
    let _ : Algebra R C := Algebra.restrictScalars R A C
    have : IsScalarTower R A B := IsScalarTower.restrictScalars R A B
    have : IsScalarTower R A C := IsScalarTower.restrictScalars R A C
    simp only [Equiv.trans_apply, refinementsEquiv_symm_apply_val]
    apply flagScheme_hom_ext
    · simp only [Category.assoc, Over.w, Over.mk_hom]
      simpa only [AlgHom.coe_restrictScalars] using
        (Spec.map_algHom_comp_map_algebraMap (φ.restrictScalars R)).symm
    intro i
    simp only [Category.assoc, flagSchemeHomEquiv_symm_apply_π,
      nat B C φ _ _ (flagSchemeHomEquiv_apply_of_comp φ b c hc), toSchemeHom_map,
      AlgHom.coe_restrictScalars]

/-- The classification on affine points first extracts the parameter flag, applies `E`,
and then returns the lift classified by this refinement. -/
@[simp]
theorem flagFamilyEquiv_equiv :
    (flagFamilyEquiv he F r E nat).equiv B =
      flagSchemeHomEquiv.trans ((E B).trans (refinementsEquiv he F B).symm) := by
  -- The construction uses the composite algebra, which agrees with the given tower on B.
  have h := (Algebra.restrictScalars_eq (R := R) (S := A) (A := B)).symm
  cases h
  unfold flagFamilyEquiv
  rfl

end
end TauCeti.AlgebraicGeometry.FlagRefinement
