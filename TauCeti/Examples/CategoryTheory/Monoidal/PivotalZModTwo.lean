/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.GroupDuality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Spherical
public import Mathlib.Data.ZMod.Basic

/-!
# Checks for duality and pivotal structures of the group of order two

The labels are `ℤ/2`, written multiplicatively in Lean, with the group fusion rules
`N_{ab}^c = [a + b = c]`, and the F-symbols are those of a normalized `3`-cocycle `ω`. The cocycle
is determined by `w = ω(1, 1, 1)`, which satisfies `w² = 1`: the F-symbols have `F^{111}_1 = w`, and
all other entries are `1`.

* The zigzag scalar `s_1` is `F^{111}_1`, the matrices `Ρ^{110}`, `Ρ^{101}` and `Ρ^{011}` of the
  rotation are `1`, and the matrix `D^{11}_0` of the double dual is `1`.
* The pivotal structures of the model are determined by `t_1`, which can be any element of the base
  ring with square `1`. Over `ℤ` these are `1` and `-1`, and over `ℤ/8` they are `1`, `3`, `5`
  and `7`.
* Every pivotal structure is spherical, and both dimensions of `simple 1` are `F^{111}_1 t_1`.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory TauCeti.GradedObject TauCeti.FSymbols
  TauCeti.FSymbols.Model

namespace TauCeti.Examples.PivotalZModTwo

/-- The group of order two, written multiplicatively. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The nontrivial element of the group of order two. -/
abbrev g : C₂ := .ofAdd 1

/-- The elements of the group of order two are `1` and `g`. -/
theorem eq_one_or_g (a : C₂) : a = 1 ∨ a = g := by decide +revert

private theorem inv_eq_self (a : C₂) : a⁻¹ = a := by decide +revert

/-- The nontrivial element of the group of order two has square `1`. -/
theorem g_mul_g : g * g = 1 := by decide

section Monoid

variable {R : Type*} [Monoid R] (c : TwistingCocycle (Additive C₂) R)

/-- The value `ω(1, 1, 1)`. -/
abbrev w : Rˣ := c.ω (.ofMul g) (.ofMul g) (.ofMul g)

/-- The square of `ω(1, 1, 1)` is `1`. -/
theorem w_mul_w : w c * w c = 1 := by
  have hg : -(.ofMul g : Additive C₂) = .ofMul g := by decide
  simpa only [hg] using c.ω_mul_ω_neg_eq_one (.ofMul g)

/-- `ω(1, 1, 1)` is its own inverse. -/
theorem w_inv : (w c)⁻¹ = w c := inv_eq_of_mul_eq_one_right (w_mul_w c)

end Monoid

section CommSemiring

variable {R : Type*} [CommSemiring R] (c : TwistingCocycle (Additive C₂) R)

/-- `F^{111}_1 = ω(1, 1, 1)`. -/
theorem F_eq_w (x y) : (ofTwistingCocycle c).F g g g g x y = w c := by
  rw [ofTwistingCocycle_F, w_inv]

private theorem scalar_one : (isDuality_ofTwistingCocycle c).scalar 1 = 1 := by
  simp [c.ω_zero_left]

private theorem scalar_g : (isDuality_ofTwistingCocycle c).scalar g = w c := by
  rw [scalar_ofTwistingCocycle, inv_eq_self, w_inv]

/-- The zigzag scalars are multiplicative. -/
private theorem scalar_mul (a b : C₂) : (isDuality_ofTwistingCocycle c).scalar (a * b) =
    (isDuality_ofTwistingCocycle c).scalar a * (isDuality_ofTwistingCocycle c).scalar b := by
  obtain rfl | rfl := eq_one_or_g a
  · rw [one_mul, scalar_one, one_mul]
  obtain rfl | rfl := eq_one_or_g b
  · rw [mul_one, scalar_one, mul_one]
  · rw [g_mul_g, scalar_one, scalar_g, w_mul_w]

/-- The zigzag scalar is `s_1 = F^{111}_1`. -/
example (x y) : (isDuality_ofTwistingCocycle c).scalar g = (ofTwistingCocycle c).F g g g g x y := by
  rw [scalar_g, F_eq_w]

/-- `Ρ^{110} = 1`. -/
example (i m) : (isDuality_ofTwistingCocycle c).rotation
    (inv_eq_self g) (inv_eq_self 1) g i m = 1 := by
  rw [rotation_ofTwistingCocycle, ofMul_one, TwistingCocycle.ω_zero, mul_one, w_mul_w,
    Units.val_one]

/-- `Ρ^{101} = 1`. -/
example (i m) : (isDuality_ofTwistingCocycle c).rotation
    (inv_eq_self g) (inv_eq_self g) 1 i m = 1 := by
  rw [rotation_ofTwistingCocycle, ofMul_one, c.ω_zero_right, mul_one, w_mul_w, Units.val_one]

/-- `Ρ^{011} = 1`. -/
example (i m) : (isDuality_ofTwistingCocycle c).rotation
    (inv_eq_self 1) (inv_eq_self g) g i m = 1 := by
  rw [rotation_ofTwistingCocycle, ofMul_one, c.ω_zero_left, c.ω_zero_left, c.ω_zero_left, mul_one,
    mul_one, Units.val_one]

/-- `D^{11}_0 = 1`. -/
example : (isDuality_ofTwistingCocycle c).doubleDual g g 1 = 1 := by
  rw [doubleDual_ofTwistingCocycle, ← scalar_mul, g_mul_g, div_self', Units.val_one, one_smul]

/-- The equations for a pivotal structure are `t_0 = 1` and `t_1² = 1`. -/
theorem isPivotalScalar_iff (t : C₂ → Rˣ) :
    (isDuality_ofTwistingCocycle c).IsPivotalScalar t ↔ t 1 = 1 ∧ t g * t g = 1 := by
  -- The zigzag scalars are multiplicative, so the equations say that `t` is multiplicative.
  have hs (a b : C₂) : t (a * b) / (isDuality_ofTwistingCocycle c).scalar (a * b) =
      t a / (isDuality_ofTwistingCocycle c).scalar a *
        (t b / (isDuality_ofTwistingCocycle c).scalar b) ↔ t (a * b) = t a * t b := by
    rw [scalar_mul, div_mul_div_comm, div_left_inj]
  rw [isPivotalScalar_ofTwistingCocycle_iff, FusionRules.mem_characterGroup]
  constructor
  · intro ht
    have hm (a b : C₂) : t (a * b) = t a * t b := (hs a b).1 (ht a b (a * b) (by simp))
    have h₁ : t 1 = 1 := left_eq_mul.1 ((congrArg t (one_mul 1)).symm.trans (hm 1 1))
    exact ⟨h₁, by rw [← hm, g_mul_g, h₁]⟩
  · rintro ⟨h₁, hg⟩ a b d hN
    obtain rfl : a * b = d := FusionRules.mul_eq_of_ofMul ⟨0, Nat.pos_of_ne_zero hN⟩
    refine (hs a b).2 ?_
    obtain rfl | rfl := eq_one_or_g a
    · rw [one_mul, h₁, one_mul]
    obtain rfl | rfl := eq_one_or_g b
    · rw [mul_one, h₁, mul_one]
    · rw [g_mul_g, h₁, hg]

end CommSemiring

variable {R : Type*} [CommRing R] (c : TwistingCocycle (Additive C₂) R)

/-- A pivotal structure of the model is determined by `t_1`. -/
example : Function.Injective fun Q ↦
    ((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).val g := by
  intro Q Q' h
  refine (isDuality_ofTwistingCocycle c).modelPivotalEquiv.injective (Subtype.ext (funext ?_))
  have h₁ (Q) : ((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).val 1 = 1 :=
    ((isPivotalScalar_iff c _).1 (Subtype.property _)).1
  intro a
  obtain rfl | rfl := eq_one_or_g a
  · rw [h₁, h₁]
  · exact h

/-- The possible values of `t_1` are the elements of `R` with square `1`. -/
theorem range_modelPivotalEquiv_g : Set.range (fun Q ↦
    (((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).val g : R)) = {r | r * r = 1} := by
  ext r
  constructor
  · rintro ⟨Q, rfl⟩
    have h := ((isPivotalScalar_iff c _).1
      ((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).property).2
    exact (Units.val_mul _ _).symm.trans ((congrArg Units.val h).trans Units.val_one)
  · intro hr
    let t : C₂ → Rˣ := fun a ↦ if a = 1 then 1 else ⟨r, r, hr, hr⟩
    have hg : t g = ⟨r, r, hr, hr⟩ := ite_eq_right (by decide)
    have ht : (isDuality_ofTwistingCocycle c).IsPivotalScalar t :=
      (isPivotalScalar_iff c t).2 ⟨ite_eq_left rfl, by rw [hg]; exact Units.ext hr⟩
    refine ⟨(isDuality_ofTwistingCocycle c).modelPivotalEquiv.symm ⟨t, ht⟩, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact congrArg Units.val hg

/-- Over `ℤ`, the possible values of `t_1` are `1` and `-1`. -/
example (c : TwistingCocycle (Additive C₂) ℤ) : Set.range (fun Q ↦
    (((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).val g : ℤ)) = {1, -1} := by
  rw [range_modelPivotalEquiv_g]
  ext r
  simp [mul_self_eq_one_iff]

/-- Over `ℤ/8`, the possible values of `t_1` are `1`, `3`, `5` and `7`. -/
example (c : TwistingCocycle (Additive C₂) (ZMod 8)) : Set.range (fun Q ↦
    (((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).val g : ZMod 8)) = {1, 3, 5, 7} := by
  rw [range_modelPivotalEquiv_g]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide +revert

/-- Every pivotal structure of the model is spherical. -/
example :
    letI := (isDuality_ofTwistingCocycle c).rigidCategory
    ∀ _ : PivotalCategory (Model (ofTwistingCocycle c).toPreFSymbols),
      SphericalCategory (Model (ofTwistingCocycle c).toPreFSymbols) := by
  let := (isDuality_ofTwistingCocycle c).rigidCategory
  intro Q
  refine ((isDuality_ofTwistingCocycle c).sphericalCategory_model_iff Q).2 fun a ↦ ?_
  obtain ⟨h₁, hg⟩ := (isPivotalScalar_iff c _).1
    ((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).property
  rw [inv_eq_self, div_self', sq]
  obtain rfl | rfl := eq_one_or_g a
  · rw [h₁, one_mul]
  · exact hg

/-- The right dimension of `simple 1` is `F^{111}_1 t_1`. -/
example (x y) :
    letI := (isDuality_ofTwistingCocycle c).rigidCategory
    ∀ Q : PivotalCategory (Model (ofTwistingCocycle c).toPreFSymbols),
      rightDim (simple (ofTwistingCocycle c).toPreFSymbols g) =
        ((ofTwistingCocycle c).F g g g g x y *
          ((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).val g) • 𝟙 (𝟙_ _) := by
  let := (isDuality_ofTwistingCocycle c).rigidCategory
  intro Q
  rw [(isDuality_ofTwistingCocycle c).rightDim_simple Q, scalar_g, w_inv, F_eq_w, Units.val_mul,
    mul_comm]

/-- The left dimension of `simple 1` is `F^{111}_1 t_1`. -/
example (x y) :
    letI := (isDuality_ofTwistingCocycle c).rigidCategory
    ∀ Q : PivotalCategory (Model (ofTwistingCocycle c).toPreFSymbols),
      leftDim (simple (ofTwistingCocycle c).toPreFSymbols g) =
        ((ofTwistingCocycle c).F g g g g x y *
          ((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).val g) • 𝟙 (𝟙_ _) := by
  let := (isDuality_ofTwistingCocycle c).rigidCategory
  intro Q
  have ht := ((isPivotalScalar_iff c _).1
    ((isDuality_ofTwistingCocycle c).modelPivotalEquiv Q).property).2
  rw [(isDuality_ofTwistingCocycle c).leftDim_simple Q, inv_eq_self, scalar_g, mul_inv, w_inv,
    inv_eq_of_mul_eq_one_right ht, F_eq_w, Units.val_mul, mul_comm]

end TauCeti.Examples.PivotalZModTwo
