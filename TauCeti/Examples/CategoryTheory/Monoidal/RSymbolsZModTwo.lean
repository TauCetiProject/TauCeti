/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Algebra.Group.AddChar.Equiv
public import TauCeti.Algebra.Group.AddChar.Int
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RSymbols
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Cocycle
public import TauCeti.Examples.CategoryTheory.Monoidal.PivotalZModTwo
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Unit
import TauCeti.Data.ZMod.Two

/-!
# Checks for R-symbols of the group of order two

The labels are `ℤ/2`, written multiplicatively in Lean, with the group fusion rules
`N_{ab}^c = [a + b = c]`. The F-symbols of a normalized `3`-cocycle `ω` have
`F^{111}_1 = ω(1, 1, 1)`, whose square is `1`, and all other entries are `1`.

* Every unit `w` of the base ring with `w² = 1` is `ω(1, 1, 1)` for some `ω`
  (`exists_ω_eq`).
* R-symbols are determined by `R^{11}_0`, and the possible values are the square roots of
  `F^{111}_1` (`range_R`).
* For `F^{111}_1 = 1` over `ℤ` the values are `1` and `-1`.
* For `F^{111}_1 = -1` there are no R-symbols over `ℤ`, and over `ℤ[i]` the values are `i` and `-i`.
* The symmetric braiding of `ℤ/2`-graded modules over a commutative ring has `R^{11}_0 = 1`, and
  the braiding of super modules has `R^{11}_0 = -1`.
-/

public section

open TauCeti.GradedObject TauCeti.FSymbols TauCeti.Examples.PivotalZModTwo

namespace TauCeti.Examples.RSymbolsZModTwo

/-- Every unit `w` with `w² = 1` is the value `ω(1, 1, 1)` of a normalized `3`-cocycle on `ℤ/2`. -/
theorem exists_ω_eq {R : Type*} [Monoid R] (w : Rˣ) (hw : w * w = 1) :
    ∃ c : TwistingCocycle (Additive C₂) R, PivotalZModTwo.w c = w := by
  have h (a : Additive C₂) : a = 0 ∨ a = .ofMul g := a.toMul.eq_one_or_eq_ofAdd_one
  have hg : (0 : Additive C₂) ≠ .ofMul g := one_ne_ofAdd_one
  have hgg : (.ofMul g + .ofMul g : Additive C₂) = 0 :=
    congrArg Additive.ofMul ofAdd_one_mul_ofAdd_one
  refine ⟨{ ω := fun i j k ↦ if i = .ofMul g ∧ j = .ofMul g ∧ k = .ofMul g then w else 1
            cocycle := fun i j k l ↦ ?_
            ω_zero := fun i k ↦ by simp [hg] }, by simp [PivotalZModTwo.w]⟩
  obtain rfl | rfl := h i <;> obtain rfl | rfl := h j <;> obtain rfl | rfl := h k <;>
    obtain rfl | rfl := h l <;> simp [hg, hgg, hw]

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- R-symbols of the group of order two are determined by `R^{11}_0`. -/
example {P : FSymbols R (FusionRules.ofMul C₂)} (i₀ j₀ : Fin ((FusionRules.ofMul C₂).N g g 1)) :
    Function.Injective fun Q : RSymbols P ↦ Q.R g g 1 i₀ j₀ := by
  intro Q Q' h
  have hr (Q : RSymbols P) {u : C₂} (hu : u = (FusionRules.ofMul C₂).unit) (a : C₂) (i j) :
      Q.R a u a i j = 1 := by
    subst hu
    rw [Subsingleton.elim i ((FusionRules.ofMul C₂).unitRight a),
      Subsingleton.elim j ((FusionRules.ofMul C₂).unitLeft a), Q.R_unit_right]
  have hl (Q : RSymbols P) {u : C₂} (hu : u = (FusionRules.ofMul C₂).unit) (a : C₂) (i j) :
      Q.R u a a i j = 1 := by
    subst hu
    rw [Subsingleton.elim i ((FusionRules.ofMul C₂).unitLeft a),
      Subsingleton.elim j ((FusionRules.ofMul C₂).unitRight a), Q.R_unit_left]
  ext a b d i j
  have hd := FusionRules.mul_eq_of_ofMul i
  obtain rfl | rfl := a.eq_one_or_eq_ofAdd_one
  · obtain rfl : b = d := (one_mul b).symm.trans hd
    rw [hl Q FusionRules.ofMul_unit.symm, hl Q' FusionRules.ofMul_unit.symm]
  obtain rfl | rfl := b.eq_one_or_eq_ofAdd_one
  · obtain rfl : g = d := (mul_one g).symm.trans hd
    rw [hr Q FusionRules.ofMul_unit.symm, hr Q' FusionRules.ofMul_unit.symm]
  · obtain rfl : 1 = d := ofAdd_one_mul_ofAdd_one.symm.trans hd
    rw [Subsingleton.elim i i₀, Subsingleton.elim j j₀]
    exact h

variable (c : TwistingCocycle (Additive C₂) R)

/-- The possible values of `R^{11}_0` are the square roots of `F^{111}_1 = ω(1, 1, 1)`. -/
theorem range_R (i j : Fin ((FusionRules.ofMul C₂).N g g 1)) :
    Set.range (fun Q : RSymbols (ofTwistingCocycle c) ↦ Q.R g g 1 i j) =
      {r : R | r * r = w c} := by
  ext r
  constructor
  · rintro ⟨Q, rfl⟩
    exact (Q.R_mul_self_eq_F i j ⟨1, i, ⟨0, by simp⟩⟩ ⟨1, i, ⟨0, by simp⟩⟩).trans (F_eq_w c _ _)
  · intro hr
    obtain ⟨u, rfl⟩ : IsUnit r := isUnit_mul_self_iff.1 (hr ▸ Units.isUnit _)
    have hu : u * u = w c := Units.ext hr
    have huw : u * w c * u = 1 := by rw [mul_right_comm, hu, w_mul_w]
    -- The R-symbols are `u` on two nontrivial labels, and `1` otherwise.
    refine ⟨.ofMulOfCocycle mul_comm (fun a b d ↦ (c.ω (.ofMul a) (.ofMul b) (.ofMul d))⁻¹)
      (fun a b ↦ if a = g ∧ b = g then u else 1) (fun _ _ _ _ ↦ ofTwistingCocycle_F c)
      (fun a b d ↦ ?_) (fun a b d ↦ ?_), by simp⟩
    all_goals
      obtain rfl | rfl := a.eq_one_or_eq_ofAdd_one <;>
        obtain rfl | rfl := b.eq_one_or_eq_ofAdd_one <;>
          obtain rfl | rfl := d.eq_one_or_eq_ofAdd_one <;>
            simp [ofAdd_one_mul_ofAdd_one, one_ne_ofAdd_one, w_inv, w_mul_w, huw]

end CommSemiring

/-- For `F^{111}_1 = 1` over `ℤ`, the possible values of `R^{11}_0` are `1` and `-1`. -/
example (c : TwistingCocycle (Additive C₂) ℤ) (hc : w c = 1) (i j) :
    Set.range (fun Q : RSymbols (ofTwistingCocycle c) ↦ Q.R g g 1 i j) = {1, -1} := by
  rw [range_R, hc]
  ext r
  simp [mul_self_eq_one_iff]

/-- For `F^{111}_1 = -1` there are no R-symbols over `ℤ`, because `-1` is not a square. -/
example (P : FSymbols ℤ (FusionRules.ofMul C₂)) (hP : ∀ x y, P.F g g g g x y = -1) :
    IsEmpty (RSymbols P) := by
  refine ⟨fun Q ↦ ?_⟩
  let i : Fin ((FusionRules.ofMul C₂).N g g 1) := ⟨0, by simp [ofAdd_one_mul_ofAdd_one]⟩
  have h := (Q.R_mul_self_eq_F i i ⟨1, i, ⟨0, by simp⟩⟩ ⟨1, i, ⟨0, by simp⟩⟩).trans (hP _ _)
  linarith [mul_self_nonneg (Q.R g g 1 i i)]

/-- For `F^{111}_1 = -1` over `ℤ[i]`, the possible values of `R^{11}_0` are `i` and `-i`. -/
example (c : TwistingCocycle (Additive C₂) GaussianInt) (hc : w c = -1) (i j) :
    Set.range (fun Q : RSymbols (ofTwistingCocycle c) ↦ Q.R g g 1 i j) =
      {Zsqrtd.sqrtd, -Zsqrtd.sqrtd} := by
  have hi : (Zsqrtd.sqrtd * Zsqrtd.sqrtd : GaussianInt) = -1 := by simp
  rw [range_R, hc, Units.val_neg, Units.val_one, ← hi]
  ext r
  exact mul_self_eq_mul_self_iff

section CommRing

variable (R : Type) [CommRing R]

/-- The symmetric braiding of `ℤ/2`-graded modules over `R` has `R^{11}_0 = 1`. -/
example (i j) :
    letI := VecTwisted.braidedCategory (.ofBicharacter 1 : AbelianCocycle (Additive C₂) R)
    ((VecTwisted.fusionBasis
      (c := (.ofBicharacter 1 : AbelianCocycle (Additive C₂) R).toTwistingCocycle)).rSymbols
        VecTwisted.isSplitSimpleFamily_freeDelta).R g g 1 i j = 1 :=
  (VecTwisted.fusionBasis_rSymbols_R _ i j).trans (by simp)

/-- The Koszul sign of `ℤ/2`, with values in the units of `R`: `-1` on two odd elements, and `1`
otherwise. -/
private def superSign : AddChar (Additive C₂) (AddChar (Additive C₂) Rˣ) :=
  let e := AddEquiv.additiveMultiplicative (ZMod 2)
  let toUnits : AddChar (ZMod 2) R ≃* AddChar (ZMod 2) Rˣ :=
    AddChar.toMonoidHomMulEquiv.trans
      (MonoidHom.toHomUnitsMulEquiv.trans AddChar.toMonoidHomMulEquiv.symm)
  let χ := (toUnits.trans (AddChar.congrLeft e)).toMonoidHom.compAddChar (koszulBichar R)
  χ.compAddMonoidHom e

private theorem superSign_g : superSign R (.ofMul g) (.ofMul g) = -1 :=
  Units.ext (by simp [superSign, AddChar.toMonoidHomMulEquiv])

/-- The braiding of super modules over `R` has `R^{11}_0 = -1`. -/
example (i j) :
    letI := VecTwisted.braidedCategory (AbelianCocycle.ofBicharacter (superSign R))
    ((VecTwisted.fusionBasis
      (c := (AbelianCocycle.ofBicharacter (superSign R)).toTwistingCocycle)).rSymbols
        VecTwisted.isSplitSimpleFamily_freeDelta).R g g 1 i j = -1 :=
  (VecTwisted.fusionBasis_rSymbols_R _ i j).trans (by simp [superSign_g])

end CommRing

end TauCeti.Examples.RSymbolsZModTwo
