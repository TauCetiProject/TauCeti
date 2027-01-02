/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.LocallyConvex.HahnBanach.Seminorm

/-!
# Weak integrals of curves in topological vector spaces

Let `E` be a topological vector space over `𝕜 = ℝ` or `ℂ` and let `γ : ℝ → E` be a curve. A vector
`z : E` is the *weak integral* of `γ` from `a` to `b` if `φ z = ∫ t in a..b, φ (γ t)` for every
continuous linear functional `φ` on `E`. This is the integral used in the calculus on locally
convex spaces, where curves need not have a Bochner integral: no norm, no completeness and no real
structure on `E` are assumed. Weak integrals are unique as soon as the continuous functionals
separate the points of `E`; this holds in every Hausdorff locally convex space by
`TauCeti.instSeparatingDualOfPolynormableSpace`.

As for Mathlib's `intervalIntegral`, the endpoints are in any order, and exchanging them changes
the sign. Additivity needs the functions `φ ∘ γ` to be integrable, since Mathlib's integral of a
function that is not integrable is `0`. For a curve that is continuous on `[[a, b]]` they are
(`ContinuousOn.intervalIntegrable_strongDual_apply`).

## Main definitions

* `TauCeti.HasWeakIntervalIntegral 𝕜 γ a b z`: the vector `z` is the weak integral of `γ` from `a`
  to `b`.
* `TauCeti.weakIntervalIntegral 𝕜 γ a b`: the weak integral of `γ` from `a` to `b` if it exists,
  and `0` otherwise.

## Main results

* `TauCeti.HasWeakIntervalIntegral.unique`: uniqueness, and
  `TauCeti.HasWeakIntervalIntegral.weakIntervalIntegral_eq`: `weakIntervalIntegral` is equal to any
  weak integral.
* `TauCeti.HasWeakIntervalIntegral.add`, `TauCeti.HasWeakIntervalIntegral.const_smul`: linearity in
  the curve.
* `TauCeti.HasWeakIntervalIntegral.add_adjacent_intervals`, `TauCeti.HasWeakIntervalIntegral.symm`:
  additivity in the interval, and reversal.
* `ContinuousLinearMap.hasWeakIntervalIntegral_comp`: continuous linear maps preserve weak
  integrals.
* `TauCeti.HasWeakIntervalIntegral.seminorm_le`: if `p ∘ γ ≤ C` for a continuous seminorm `p`, then
  `p z ≤ C * |b - a|`.

## Related notions

For a function into a normed space on a measure space, `TauCeti.pettisIntegral` is the vector with
the same scalar tests, and `TauCeti.dunfordSetIntegral` is the functional on the dual that they
define. The comparison with the Pettis and the Bochner integral is in
`TauCeti.Analysis.LocallyConvex.WeakIntegral.Normed`.

## References

* H. Glöckner and K.-H. Neeb, *Infinite-dimensional Lie groups*, arXiv:2602.12362, 2026,
  Section 1.1.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  {γ γ₁ γ₂ : ℝ → E} {a b c : ℝ} {z z₁ z₂ : E}

/-! ### Weak integrals -/

variable (𝕜) in
/-- The vector `z` is the weak integral of the curve `γ` from `a` to `b`: every continuous linear
functional `φ` satisfies `φ z = ∫ t in a..b, φ (γ t)`. -/
def HasWeakIntervalIntegral (γ : ℝ → E) (a b : ℝ) (z : E) : Prop :=
  ∀ φ : StrongDual 𝕜 E, φ z = ∫ t in a..b, φ (γ t)

/-- The defining property of a weak integral. -/
theorem hasWeakIntervalIntegral_iff :
    HasWeakIntervalIntegral 𝕜 γ a b z ↔ ∀ φ : StrongDual 𝕜 E, φ z = ∫ t in a..b, φ (γ t) :=
  Iff.rfl

/-- A continuous linear functional maps a weak integral of `γ` to the integral of its composite
with `γ`. -/
theorem HasWeakIntervalIntegral.strongDual_apply_eq (h : HasWeakIntervalIntegral 𝕜 γ a b z)
    (φ : StrongDual 𝕜 E) : φ z = ∫ t in a..b, φ (γ t) :=
  h φ

/-- **Uniqueness of weak integrals**, in a space whose points are separated by the continuous
linear functionals, for instance in a Hausdorff locally convex space. -/
theorem HasWeakIntervalIntegral.unique [SeparatingDual 𝕜 E]
    (h₁ : HasWeakIntervalIntegral 𝕜 γ a b z₁) (h₂ : HasWeakIntervalIntegral 𝕜 γ a b z₂) :
    z₁ = z₂ :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ (h₁ φ).trans (h₂ φ).symm

/-- Curves that agree almost everywhere between `a` and `b` have the same weak integrals. -/
theorem HasWeakIntervalIntegral.congr_ae (h : HasWeakIntervalIntegral 𝕜 γ₁ a b z)
    (hγ : ∀ᵐ t, t ∈ Ι a b → γ₁ t = γ₂ t) : HasWeakIntervalIntegral 𝕜 γ₂ a b z := fun φ ↦
  (h φ).trans <| intervalIntegral.integral_congr_ae <| hγ.mono fun _ ht ht' ↦ congrArg φ (ht ht')

/-- Curves that agree on `[[a, b]]` have the same weak integrals. -/
theorem HasWeakIntervalIntegral.congr (h : HasWeakIntervalIntegral 𝕜 γ₁ a b z)
    (hγ : EqOn γ₁ γ₂ [[a, b]]) : HasWeakIntervalIntegral 𝕜 γ₂ a b z :=
  h.congr_ae <| .of_forall fun _ ht ↦ hγ (uIoc_subset_uIcc ht)

/-- The composites of a curve that is continuous on `[[a, b]]` with the continuous linear
functionals are integrable between `a` and `b`. -/
theorem _root_.ContinuousOn.intervalIntegrable_strongDual_apply (hγ : ContinuousOn γ [[a, b]])
    (φ : StrongDual 𝕜 E) : IntervalIntegrable (fun t ↦ φ (γ t)) volume a b :=
  (φ.continuous.comp_continuousOn hγ).intervalIntegrable

/-! ### Linearity in the curve -/

/-- The weak integral of a constant curve. -/
theorem hasWeakIntervalIntegral_const (v : E) (a b : ℝ) :
    HasWeakIntervalIntegral 𝕜 (fun _ ↦ v) a b (((b - a : ℝ) : 𝕜) • v) := fun φ ↦ by
  rw [intervalIntegral.integral_const, map_smul, smul_eq_mul, RCLike.real_smul_eq_coe_mul]

/-- The weak integral of the zero curve is `0`. -/
theorem hasWeakIntervalIntegral_zero (a b : ℝ) :
    HasWeakIntervalIntegral 𝕜 (fun _ ↦ (0 : E)) a b 0 := by
  simpa using hasWeakIntervalIntegral_const (𝕜 := 𝕜) (0 : E) a b

/-- Weak integrals are additive in the curve. -/
theorem HasWeakIntervalIntegral.add (h₁ : HasWeakIntervalIntegral 𝕜 γ₁ a b z₁)
    (h₂ : HasWeakIntervalIntegral 𝕜 γ₂ a b z₂)
    (hγ₁ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₁ t)) volume a b)
    (hγ₂ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₂ t)) volume a b) :
    HasWeakIntervalIntegral 𝕜 (fun t ↦ γ₁ t + γ₂ t) a b (z₁ + z₂) := fun φ ↦ by
  simp only [map_add, h₁ φ, h₂ φ, intervalIntegral.integral_add (hγ₁ φ) (hγ₂ φ)]

/-- Weak integrals are compatible with multiplication of the curve by a constant scalar. -/
theorem HasWeakIntervalIntegral.const_smul (h : HasWeakIntervalIntegral 𝕜 γ a b z) (r : 𝕜) :
    HasWeakIntervalIntegral 𝕜 (fun t ↦ r • γ t) a b (r • z) := fun φ ↦ by
  simp only [map_smul, h φ, intervalIntegral.integral_smul]

/-- Multiplication by a nonzero scalar does not affect the existence of a weak integral. -/
theorem hasWeakIntervalIntegral_const_smul_iff {r : 𝕜} (hr : r ≠ 0) :
    HasWeakIntervalIntegral 𝕜 (fun t ↦ r • γ t) a b (r • z) ↔ HasWeakIntervalIntegral 𝕜 γ a b z :=
  ⟨fun h ↦ by simpa [smul_smul, hr] using h.const_smul r⁻¹, fun h ↦ h.const_smul r⟩

/-- The weak integral of `-γ` is the negative of that of `γ`. -/
theorem HasWeakIntervalIntegral.neg (h : HasWeakIntervalIntegral 𝕜 γ a b z) :
    HasWeakIntervalIntegral 𝕜 (fun t ↦ -γ t) a b (-z) := by
  simpa using h.const_smul (-1)

/-- Weak integrals are compatible with subtraction of curves. -/
theorem HasWeakIntervalIntegral.sub (h₁ : HasWeakIntervalIntegral 𝕜 γ₁ a b z₁)
    (h₂ : HasWeakIntervalIntegral 𝕜 γ₂ a b z₂)
    (hγ₁ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₁ t)) volume a b)
    (hγ₂ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₂ t)) volume a b) :
    HasWeakIntervalIntegral 𝕜 (fun t ↦ γ₁ t - γ₂ t) a b (z₁ - z₂) := fun φ ↦ by
  simp only [map_sub, h₁ φ, h₂ φ, intervalIntegral.integral_sub (hγ₁ φ) (hγ₂ φ)]

/-! ### Additivity in the interval -/

/-- The weak integral from `a` to `a` is `0`. -/
theorem hasWeakIntervalIntegral_same (γ : ℝ → E) (a : ℝ) :
    HasWeakIntervalIntegral 𝕜 γ a a 0 := fun φ ↦ by
  rw [map_zero, intervalIntegral.integral_same]

/-- Exchanging the endpoints changes the sign of the weak integral. -/
theorem HasWeakIntervalIntegral.symm (h : HasWeakIntervalIntegral 𝕜 γ a b z) :
    HasWeakIntervalIntegral 𝕜 γ b a (-z) := fun φ ↦ by
  rw [map_neg, h φ, intervalIntegral.integral_symm a b]

/-- Weak integrals over adjacent intervals add up. The points `a`, `b`, `c` are in any order. -/
theorem HasWeakIntervalIntegral.add_adjacent_intervals (h₁ : HasWeakIntervalIntegral 𝕜 γ a b z₁)
    (h₂ : HasWeakIntervalIntegral 𝕜 γ b c z₂)
    (hab : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ t)) volume a b)
    (hbc : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ t)) volume b c) :
    HasWeakIntervalIntegral 𝕜 γ a c (z₁ + z₂) := fun φ ↦ by
  rw [map_add, h₁ φ, h₂ φ, intervalIntegral.integral_add_adjacent_intervals (hab φ) (hbc φ)]

/-! ### Images under continuous linear maps -/

/-- Continuous linear maps preserve weak integrals. -/
theorem _root_.ContinuousLinearMap.hasWeakIntervalIntegral_comp (T : E →L[𝕜] F)
    (h : HasWeakIntervalIntegral 𝕜 γ a b z) :
    HasWeakIntervalIntegral 𝕜 (fun t ↦ T (γ t)) a b (T z) := fun φ ↦
  h (φ.comp T)

/-! ### Estimates by continuous seminorms -/

section Seminorm

variable [IsTopologicalAddGroup E] {p : Seminorm 𝕜 E}

/-- Let `p` be a continuous seminorm and `g` an integrable function with `p (γ t) ≤ g t` for almost
all `t` between `a` and `b`. Then `p z ≤ |∫ t in a..b, g t|` for the weak integral `z` of `γ`. With
`g = p ∘ γ`, this bounds `p z` by the integral of `p ∘ γ`. -/
theorem HasWeakIntervalIntegral.seminorm_le_abs_integral (h : HasWeakIntervalIntegral 𝕜 γ a b z)
    (hp : Continuous p) {g : ℝ → ℝ} (hg : ∀ᵐ t ∂volume.restrict (Ι a b), p (γ t) ≤ g t)
    (hgi : IntervalIntegrable g volume a b) : p z ≤ |∫ t in a..b, g t| := by
  obtain ⟨φ, hφz, hφ⟩ := p.exists_strongDual_apply_eq hp z
  calc p z = ‖φ z‖ := by rw [hφz, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p z)]
    _ = ‖∫ t in a..b, φ (γ t)‖ := by rw [h φ]
    _ ≤ |∫ t in a..b, g t| :=
      intervalIntegral.norm_integral_le_abs_of_norm_le (hg.mono fun t ht ↦ (hφ _).trans ht) hgi

/-- If a continuous seminorm `p` is at most `C` on the values of `γ` between `a` and `b`, then
`p z ≤ C * |b - a|` for the weak integral `z` of `γ`. The curve need not be continuous. -/
theorem HasWeakIntervalIntegral.seminorm_le (h : HasWeakIntervalIntegral 𝕜 γ a b z)
    (hp : Continuous p) {C : ℝ} (hC : ∀ᵐ t, t ∈ Ι a b → p (γ t) ≤ C) : p z ≤ C * |b - a| := by
  obtain ⟨φ, hφz, hφ⟩ := p.exists_strongDual_apply_eq hp z
  calc p z = ‖φ z‖ := by rw [hφz, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p z)]
    _ = ‖∫ t in a..b, φ (γ t)‖ := by rw [h φ]
    _ ≤ C * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const_ae <|
      hC.mono fun t ht ht' ↦ (hφ _).trans (ht ht')

end Seminorm

/-! ### The weak integral as a function -/

open Classical in
variable (𝕜) in
/-- The weak integral of the curve `γ` from `a` to `b` if it exists, and `0` otherwise. -/
def weakIntervalIntegral (γ : ℝ → E) (a b : ℝ) : E :=
  if h : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z then h.choose else 0

/-- If `γ` has a weak integral from `a` to `b`, then `weakIntervalIntegral 𝕜 γ a b` is one. -/
theorem hasWeakIntervalIntegral_weakIntervalIntegral
    (h : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z) :
    HasWeakIntervalIntegral 𝕜 γ a b (weakIntervalIntegral 𝕜 γ a b) := by
  simpa only [weakIntervalIntegral, dite_eq_left h] using h.choose_spec

/-- The value of `weakIntervalIntegral` is `0` if there is no weak integral. -/
theorem weakIntervalIntegral_undef (h : ¬∃ z, HasWeakIntervalIntegral 𝕜 γ a b z) :
    weakIntervalIntegral 𝕜 γ a b = 0 :=
  dite_eq_right h

/-- `weakIntervalIntegral` depends only on the values of the curve almost everywhere between the
endpoints. The points of `E` need not be separated by the continuous linear functionals: the two
curves have the same weak integrals, so the same one is chosen. -/
theorem weakIntervalIntegral_congr_ae (hγ : ∀ᵐ t, t ∈ Ι a b → γ₁ t = γ₂ t) :
    weakIntervalIntegral 𝕜 γ₁ a b = weakIntervalIntegral 𝕜 γ₂ a b := by
  have h : HasWeakIntervalIntegral 𝕜 γ₁ a b = HasWeakIntervalIntegral 𝕜 γ₂ a b :=
    funext fun _ ↦ propext
      ⟨(·.congr_ae hγ), (·.congr_ae (hγ.mono fun _ ht ht' ↦ (ht ht').symm))⟩
  classical
  exact congrArg (fun P : E → Prop ↦ if h : ∃ z, P z then h.choose else 0) h

/-- If a continuous seminorm `p` is at most `C` on the values of `γ` between `a` and `b`, then
`p (weakIntervalIntegral 𝕜 γ a b) ≤ C * |b - a|`, whether or not the weak integral exists. -/
theorem seminorm_weakIntervalIntegral_le [IsTopologicalAddGroup E] {p : Seminorm 𝕜 E}
    (hp : Continuous p) {C : ℝ} (hC : ∀ᵐ t, t ∈ Ι a b → p (γ t) ≤ C) :
    p (weakIntervalIntegral 𝕜 γ a b) ≤ C * |b - a| := by
  by_cases h : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z
  · exact (hasWeakIntervalIntegral_weakIntervalIntegral h).seminorm_le hp hC
  · rw [weakIntervalIntegral_undef h]
    -- The zero curve satisfies the same bound, since `p (γ t)` is nonnegative.
    exact (hasWeakIntervalIntegral_zero a b).seminorm_le hp <| hC.mono fun t ht ht' ↦
      (map_zero p).trans_le ((apply_nonneg p _).trans (ht ht'))

section SeparatingDual

variable [SeparatingDual 𝕜 E]

/-- `weakIntervalIntegral 𝕜 γ a b` is equal to any weak integral of `γ` from `a` to `b`. -/
theorem HasWeakIntervalIntegral.weakIntervalIntegral_eq (h : HasWeakIntervalIntegral 𝕜 γ a b z) :
    weakIntervalIntegral 𝕜 γ a b = z :=
  (hasWeakIntervalIntegral_weakIntervalIntegral ⟨z, h⟩).unique h

/-- If `γ` has a weak integral, then `weakIntervalIntegral 𝕜 γ a b = z` means that `z` is one. -/
theorem weakIntervalIntegral_eq_iff (h : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z) :
    weakIntervalIntegral 𝕜 γ a b = z ↔ HasWeakIntervalIntegral 𝕜 γ a b z :=
  ⟨fun hz ↦ hz ▸ hasWeakIntervalIntegral_weakIntervalIntegral h, (·.weakIntervalIntegral_eq)⟩

@[simp]
theorem weakIntervalIntegral_const (v : E) (a b : ℝ) :
    weakIntervalIntegral 𝕜 (fun _ ↦ v) a b = ((b - a : ℝ) : 𝕜) • v :=
  (hasWeakIntervalIntegral_const v a b).weakIntervalIntegral_eq

@[simp]
theorem weakIntervalIntegral_same (γ : ℝ → E) (a : ℝ) : weakIntervalIntegral 𝕜 γ a a = 0 :=
  (hasWeakIntervalIntegral_same γ a).weakIntervalIntegral_eq

/-- `weakIntervalIntegral` is additive on curves that have weak integrals. -/
theorem weakIntervalIntegral_add (h₁ : ∃ z, HasWeakIntervalIntegral 𝕜 γ₁ a b z)
    (h₂ : ∃ z, HasWeakIntervalIntegral 𝕜 γ₂ a b z)
    (hγ₁ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₁ t)) volume a b)
    (hγ₂ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₂ t)) volume a b) :
    weakIntervalIntegral 𝕜 (fun t ↦ γ₁ t + γ₂ t) a b =
      weakIntervalIntegral 𝕜 γ₁ a b + weakIntervalIntegral 𝕜 γ₂ a b :=
  ((hasWeakIntervalIntegral_weakIntervalIntegral h₁).add
    (hasWeakIntervalIntegral_weakIntervalIntegral h₂) hγ₁ hγ₂).weakIntervalIntegral_eq

/-- `weakIntervalIntegral` is compatible with subtraction of curves that have weak integrals. -/
theorem weakIntervalIntegral_sub (h₁ : ∃ z, HasWeakIntervalIntegral 𝕜 γ₁ a b z)
    (h₂ : ∃ z, HasWeakIntervalIntegral 𝕜 γ₂ a b z)
    (hγ₁ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₁ t)) volume a b)
    (hγ₂ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ₂ t)) volume a b) :
    weakIntervalIntegral 𝕜 (fun t ↦ γ₁ t - γ₂ t) a b =
      weakIntervalIntegral 𝕜 γ₁ a b - weakIntervalIntegral 𝕜 γ₂ a b :=
  ((hasWeakIntervalIntegral_weakIntervalIntegral h₁).sub
    (hasWeakIntervalIntegral_weakIntervalIntegral h₂) hγ₁ hγ₂).weakIntervalIntegral_eq

/-- `weakIntervalIntegral` is compatible with multiplication by a constant scalar, whether or not
the weak integral exists. -/
@[simp]
theorem weakIntervalIntegral_const_smul (r : 𝕜) (γ : ℝ → E) (a b : ℝ) :
    weakIntervalIntegral 𝕜 (fun t ↦ r • γ t) a b = r • weakIntervalIntegral 𝕜 γ a b := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  by_cases h : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z
  · exact ((hasWeakIntervalIntegral_weakIntervalIntegral h).const_smul r).weakIntervalIntegral_eq
  · rw [weakIntervalIntegral_undef h, smul_zero, weakIntervalIntegral_undef]
    rintro ⟨z, hz⟩
    exact h ⟨r⁻¹ • z, (hasWeakIntervalIntegral_const_smul_iff hr).1 (by rwa [smul_inv_smul₀ hr])⟩

/-- `weakIntervalIntegral` is compatible with negation of the curve, whether or not the weak
integral exists. -/
@[simp]
theorem weakIntervalIntegral_neg (γ : ℝ → E) (a b : ℝ) :
    weakIntervalIntegral 𝕜 (fun t ↦ -γ t) a b = -weakIntervalIntegral 𝕜 γ a b := by
  simpa using weakIntervalIntegral_const_smul (-1 : 𝕜) γ a b

/-- Exchanging the endpoints changes the sign of `weakIntervalIntegral`, whether or not the weak
integral exists. -/
theorem weakIntervalIntegral_symm (γ : ℝ → E) (a b : ℝ) :
    weakIntervalIntegral 𝕜 γ b a = -weakIntervalIntegral 𝕜 γ a b := by
  by_cases h : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z
  · exact (hasWeakIntervalIntegral_weakIntervalIntegral h).symm.weakIntervalIntegral_eq
  · rw [weakIntervalIntegral_undef h, neg_zero,
      weakIntervalIntegral_undef fun ⟨z, hz⟩ ↦ h ⟨-z, hz.symm⟩]

/-- `weakIntervalIntegral` is additive over adjacent intervals on which the weak integrals exist. -/
theorem weakIntervalIntegral_add_adjacent_intervals
    (h₁ : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z) (h₂ : ∃ z, HasWeakIntervalIntegral 𝕜 γ b c z)
    (hab : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ t)) volume a b)
    (hbc : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ t)) volume b c) :
    weakIntervalIntegral 𝕜 γ a b + weakIntervalIntegral 𝕜 γ b c = weakIntervalIntegral 𝕜 γ a c :=
  ((hasWeakIntervalIntegral_weakIntervalIntegral h₁).add_adjacent_intervals
    (hasWeakIntervalIntegral_weakIntervalIntegral h₂) hab hbc).weakIntervalIntegral_eq.symm

end SeparatingDual

/-- A continuous linear map commutes with `weakIntervalIntegral` on curves that have a weak
integral. -/
theorem _root_.ContinuousLinearMap.weakIntervalIntegral_comp_comm [SeparatingDual 𝕜 F]
    (T : E →L[𝕜] F) (h : ∃ z, HasWeakIntervalIntegral 𝕜 γ a b z) :
    weakIntervalIntegral 𝕜 (fun t ↦ T (γ t)) a b = T (weakIntervalIntegral 𝕜 γ a b) :=
  (T.hasWeakIntervalIntegral_comp
    (hasWeakIntervalIntegral_weakIntervalIntegral h)).weakIntervalIntegral_eq

end TauCeti
