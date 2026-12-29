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
public import TauCeti.Examples.CategoryTheory.Monoidal.CocycleZModTwo

/-!
# Checks for R-symbols of the group of order two

The labels are `ℤ/2`, written multiplicatively in Lean, with the group fusion rules
`N_{ab}^c = [a + b = c]`. The F-symbols of a normalized `3`-cocycle `ω` have
`F^{111}_1 = ω(1, 1, 1)`, whose square is `1`, and all other entries are `1`.

* R-symbols are determined by `R^{11}_0` (`R_injective`), and the possible values are the square
  roots of `F^{111}_1` (`range_R`). So there are R-symbols exactly when `F^{111}_1` is a square
  (`nonempty_rSymbols_iff`), and over a commutative ring without zero divisors the values are
  `r` and `-r` for a square root `r` (`range_R_eq_pair`).
* For `F^{111}_1 = 1` over `ℤ` the values are `1` and `-1`.
* For `F^{111}_1 = -1` there are no R-symbols over `ℤ`, and over `ℤ[i]` the values are `i` and `-i`.
* The braiding without signs of `ℤ/2`-graded modules over a commutative ring has `R^{11}_0 = 1`
  (`fusionBasis_rSymbols_R_one`), and the braiding of super modules has `R^{11}_0 = -1`
  (`fusionBasis_rSymbols_R_superSign`).
-/

public section

open TauCeti.GradedObject TauCeti.FSymbols TauCeti.Examples.CocycleZModTwo

namespace TauCeti.Examples.RSymbolsZModTwo

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- R-symbols of the group of order two are determined by `R^{11}_0`, for any F-symbols. -/
theorem R_injective {P : FSymbols R (FusionRules.ofMul C₂)}
    (i₀ j₀ : Fin ((FusionRules.ofMul C₂).N g g 1)) :
    Function.Injective fun Q : RSymbols P ↦ Q.R g g 1 i₀ j₀ := by
  intro Q Q' h
  ext a b d i j
  have hd := FusionRules.mul_eq_of_ofMul i
  obtain rfl | rfl := a.eq_one_or_eq_ofAdd_one
  · obtain rfl : b = d := (one_mul b).symm.trans hd
    rw [Q.R_one_left, Q'.R_one_left]
  obtain rfl | rfl := b.eq_one_or_eq_ofAdd_one
  · obtain rfl : g = d := (mul_one g).symm.trans hd
    rw [Q.R_one_right, Q'.R_one_right]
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

/-- The F-symbols of `ω` carry R-symbols exactly when `F^{111}_1 = ω(1, 1, 1)` is a square. -/
theorem nonempty_rSymbols_iff :
    Nonempty (RSymbols (ofTwistingCocycle c)) ↔ IsSquare (w c : R) := by
  let i : Fin ((FusionRules.ofMul C₂).N g g 1) := ⟨0, by simp [ofAdd_one_mul_ofAdd_one]⟩
  rw [← Set.range_nonempty_iff_nonempty (f := fun Q ↦ Q.R g g 1 i i), range_R]
  exact exists_congr fun r ↦ eq_comm

end CommSemiring

/-- Over a commutative ring without zero divisors, if `r` is a square root of `F^{111}_1`, then the
possible values of `R^{11}_0` are `r` and `-r`. -/
theorem range_R_eq_pair {R : Type*} [CommRing R] [NoZeroDivisors R]
    (c : TwistingCocycle (Additive C₂) R) {r : R} (hr : r * r = w c) (i j) :
    Set.range (fun Q : RSymbols (ofTwistingCocycle c) ↦ Q.R g g 1 i j) = {r, -r} := by
  rw [range_R, ← hr]
  ext s
  exact mul_self_eq_mul_self_iff

/-- For `F^{111}_1 = 1` over `ℤ`, the possible values of `R^{11}_0` are `1` and `-1`. -/
example (c : TwistingCocycle (Additive C₂) ℤ) (hc : w c = 1) (i j) :
    Set.range (fun Q : RSymbols (ofTwistingCocycle c) ↦ Q.R g g 1 i j) = {1, -1} :=
  range_R_eq_pair c (by simp [hc]) i j

/-- For `F^{111}_1 = -1` there are no R-symbols over `ℤ`, because `-1` is not a square. -/
example (c : TwistingCocycle (Additive C₂) ℤ) (hc : w c = -1) :
    IsEmpty (RSymbols (ofTwistingCocycle c)) := by
  rw [← not_nonempty_iff, nonempty_rSymbols_iff, hc, Units.val_neg, Units.val_one]
  exact fun h ↦ absurd h.nonneg (by decide)

/-- For `F^{111}_1 = -1` over `ℤ[i]`, the possible values of `R^{11}_0` are `i` and `-i`. -/
example (c : TwistingCocycle (Additive C₂) GaussianInt) (hc : w c = -1) (i j) :
    Set.range (fun Q : RSymbols (ofTwistingCocycle c) ↦ Q.R g g 1 i j) =
      {Zsqrtd.sqrtd, -Zsqrtd.sqrtd} :=
  range_R_eq_pair c (by simp [hc]) i j

section CommRing

section superSign

variable (R : Type*) [CommRing R]

/-- The sign bicharacter of super modules over `R`: the Koszul bicharacter `koszulBicharUnits` of
`ZMod 2`, on `Additive C₂`. -/
def superSign : AddChar (Additive C₂) (AddChar (Additive C₂) Rˣ) :=
  let e := AddEquiv.additiveMultiplicative (ZMod 2)
  ((AddChar.congrLeft e).toMonoidHom.compAddChar (koszulBicharUnits R)).compAddMonoidHom e

/-- The values of `superSign` are those of `koszulBicharUnits`. -/
@[simp]
theorem superSign_apply (a b : Additive C₂) :
    superSign R a b = koszulBicharUnits R a.toMul.toAdd b.toMul.toAdd := by
  simp [superSign]

end superSign

-- `VecTwisted.fusionBasis_rSymbols_R` has the ring and the group in one universe.
variable (R : Type) [CommRing R]

/-- The braiding without signs of `ℤ/2`-graded modules over `R`, that is, for the bicharacter `1`,
has `R^{11}_0 = 1`. -/
theorem fusionBasis_rSymbols_R_one (i j) :
    letI := VecTwisted.braidedCategory (.ofBicharacter 1 : AbelianCocycle (Additive C₂) R)
    ((VecTwisted.fusionBasis
      (c := (.ofBicharacter 1 : AbelianCocycle (Additive C₂) R).toTwistingCocycle)).rSymbols
        VecTwisted.isSplitSimpleFamily_freeDelta).R g g 1 i j = 1 :=
  (VecTwisted.fusionBasis_rSymbols_R _ i j).trans (by simp)

/-- The braiding of super modules over `R` has `R^{11}_0 = -1`. -/
theorem fusionBasis_rSymbols_R_superSign (i j) :
    letI := VecTwisted.braidedCategory (AbelianCocycle.ofBicharacter (superSign R))
    ((VecTwisted.fusionBasis
      (c := (AbelianCocycle.ofBicharacter (superSign R)).toTwistingCocycle)).rSymbols
        VecTwisted.isSplitSimpleFamily_freeDelta).R g g 1 i j = -1 :=
  (VecTwisted.fusionBasis_rSymbols_R _ i j).trans (by simp)

end CommRing

end TauCeti.Examples.RSymbolsZModTwo
