/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
public import Mathlib.Algebra.Order.ToIntervalMod
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # Canonical representatives in a period strip

For positive width `w`, the translate of each upper-half-plane point by a suitable integer
multiple of `w` has real part in `[0, w)` and the same imaginary part. The representative is
unchanged under translation by any integer multiple of `w`, and its norm is `O(Im z)` at `i∞`.
This lets one impose growth conditions on nonperiodic functions on a single strip.

A `w`-periodic function takes the same value at a point and at its representative
(`UpperHalfPlane.apply_periodStripRepresentative_of_periodic`), so an exponential bound on the
half-open strip `0 ≤ Re τ < w` is a bound at `i∞`
(`UpperHalfPlane.isBigO_exp_of_isBigO_exp_strip`), as is an explicit pointwise bound on the
closed strip `0 ≤ Re τ ≤ w` (`UpperHalfPlane.isBigO_exp_of_periodic_of_strip_bound`).
-/

public noncomputable section
open Asymptotics Filter UpperHalfPlane
open scoped Topology
namespace UpperHalfPlane

/-- The translate of `z` by `-⌊z.re / w⌋ * w`. For `0 < w`, its real part lies in
`[0, w)`. Its imaginary part is unchanged. -/
def periodStripRepresentative (w : ℝ) (z : ℍ) : ℍ :=
  (((-(Int.floor (z.re / w)) : ℤ) : ℝ) * w) +ᵥ z

@[simp]
theorem periodStripRepresentative_im (w : ℝ) (z : ℍ) :
    (periodStripRepresentative w z).im = z.im := by
  simp [periodStripRepresentative]

/-- The defining translate of the canonical representative. -/
theorem periodStripRepresentative_def (w : ℝ) (z : ℍ) :
    periodStripRepresentative w z = (((-⌊z.re / w⌋ : ℤ) : ℝ) * w) +ᵥ z :=
  (rfl)

@[simp]
theorem coe_periodStripRepresentative (w : ℝ) (z : ℍ) :
    (periodStripRepresentative w z : ℂ) = (((-⌊z.re / w⌋ : ℤ) : ℝ) * w : ℝ) + (z : ℂ) := by
  rw [periodStripRepresentative_def, coe_vadd]

/-- Its real part is the usual remainder after division by the width. -/
@[simp] theorem periodStripRepresentative_re (w : ℝ) (z : ℍ) :
    (periodStripRepresentative w z).re = z.re - ⌊z.re / w⌋ * w := by
  simp only [periodStripRepresentative_def, vadd_re, Int.cast_neg]
  ring

/-- For positive width the representative lies in the half-open strip. -/
theorem periodStripRepresentative_re_mem (w : ℝ) (z : ℍ) (hw : 0 < w) :
    (periodStripRepresentative w z).re ∈ Set.Ico 0 w := by
  have hmod : toIcoMod hw 0 z.re = (periodStripRepresentative w z).re := by
    simp only [toIcoMod, toIcoDiv_eq_floor, sub_zero, zsmul_eq_mul,
      periodStripRepresentative_re]
  rw [← hmod]
  exact toIcoMod_mem_Ico' hw z.re

/-- A point already in the strip is fixed by the canonical representative. -/
@[simp]
theorem periodStripRepresentative_eq_self (w : ℝ) (z : ℍ)
    (hz : z.re ∈ Set.Ico 0 w) : periodStripRepresentative w z = z := by
  have hw : 0 < w := hz.1.trans_lt hz.2
  have hdiv : toIcoDiv hw 0 z.re = (0 : ℤ) :=
    (toIcoDiv_eq_iff hw).mpr (by simpa only [zero_smul, sub_zero, zero_add] using hz)
  rw [toIcoDiv_eq_floor, sub_zero] at hdiv
  simp only [periodStripRepresentative_def, hdiv, neg_zero, Int.cast_zero,
    zero_mul, zero_vadd]

/-- The representative differs by an integer multiple of the period. -/
theorem exists_int_periodStripRepresentative_eq_vadd (w : ℝ) (z : ℍ) :
    ∃ n : ℤ, periodStripRepresentative w z = ((n : ℝ) * w) +ᵥ z :=
  ⟨-⌊z.re / w⌋, periodStripRepresentative_def w z⟩

/-- Translation by an integer multiple of the width leaves the representative unchanged. -/
@[simp]
theorem periodStripRepresentative_int_mul_vadd (w : ℝ) (n : ℤ) (z : ℍ) :
    periodStripRepresentative w (((n : ℝ) * w) +ᵥ z) = periodStripRepresentative w z := by
  by_cases hw : w = 0
  · simp [hw]
  have hre : ((((n : ℝ) * w) +ᵥ z).re / w) = z.re / w + n := by
    rw [vadd_re, add_div, mul_div_cancel_right₀ _ hw, add_comm]
  apply coe_injective
  simp only [coe_periodStripRepresentative, hre, Int.floor_add_intCast, Int.cast_neg,
    Int.cast_add, coe_vadd, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add]
  ring

/-- Translation by one period leaves the representative unchanged. -/
@[simp]
theorem periodStripRepresentative_vadd (w : ℝ) (z : ℍ) :
    periodStripRepresentative w (w +ᵥ z) = periodStripRepresentative w z := by
  simpa only [Int.cast_one, one_mul] using periodStripRepresentative_int_mul_vadd w 1 z

/-- The canonical representative keeps the imaginary part, so it tends to `i∞` along `i∞`. -/
theorem tendsto_periodStripRepresentative_atImInfty (w : ℝ) :
    Tendsto (periodStripRepresentative w) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  simpa only [Function.comp_def, periodStripRepresentative_im] using
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)

/-- A `w`-periodic function takes the same value at a point and at its canonical representative
in the period strip. -/
theorem apply_periodStripRepresentative_of_periodic {α : Type*} {f : ℍ → α} {w : ℝ}
    (hper : Function.Periodic (f ∘ ofComplex) w) (z : ℍ) :
    f (periodStripRepresentative w z) = f z := by
  have htranslate := TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mp hper
  have hline : Function.Periodic (fun x : ℝ ↦ f (x +ᵥ z)) w := fun x ↦ by
    simpa only [add_comm x w, add_vadd] using htranslate (x +ᵥ z)
  obtain ⟨n, hn⟩ := exists_int_periodStripRepresentative_eq_vadd w z
  rw [hn]
  simpa only [zero_add, zero_vadd] using hline.int_mul n 0

/-- For positive width, the norm of the canonical representative of `z` is `O(Im z)` at `i∞`. -/
theorem periodStripRepresentative_isBigO_im (w : ℝ) (hw : 0 < w) :
    (fun z : ℍ ↦ (periodStripRepresentative w z : ℂ)) =O[atImInfty]
      fun z ↦ z.im := by
  have ht : Tendsto (periodStripRepresentative w) atImInfty
      (atImInfty ⊓ 𝓟 {z : ℍ | z.re ∈ Set.Icc 0 w}) :=
    tendsto_inf.2 ⟨tendsto_periodStripRepresentative_atImInfty w,
      tendsto_principal.2 (.of_forall fun z ↦
        Set.Ico_subset_Icc_self (periodStripRepresentative_re_mem w z hw))⟩
  exact ((TauCeti.UpperHalfPlane.isBigO_coe_im_strip 0 w).comp_tendsto ht).congr_right
    (fun z ↦ periodStripRepresentative_im w z)

/-- **From a strip bound to a bound at `i∞`.** A function that is periodic with positive period
`w` and is `O(exp (C · Im τ))` on the half-open period strip `0 ≤ Re τ < w` has the same growth
at `i∞`, since it takes the same value at each point and at its canonical representative. -/
theorem isBigO_exp_of_isBigO_exp_strip {E : Type*} [Norm E] {f : ℍ → E} {w C : ℝ}
    (hw : 0 < w) (hper : Function.Periodic (f ∘ ofComplex) w)
    (hbound : f =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Set.Ico 0 w}]
      fun τ ↦ Real.exp (C * τ.im)) :
    f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  have ht : Tendsto (periodStripRepresentative w) atImInfty
      (atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Set.Ico 0 w}) :=
    tendsto_inf.2 ⟨tendsto_periodStripRepresentative_atImInfty w,
      tendsto_principal.2 (.of_forall fun τ ↦ periodStripRepresentative_re_mem w τ hw)⟩
  exact (hbound.comp_tendsto ht).congr (apply_periodStripRepresentative_of_periodic hper)
    fun τ ↦ by simp only [Function.comp_apply, periodStripRepresentative_im]

/-- **From a pointwise strip bound to a bound at `i∞`.** Let `f` be `w`-periodic with `w > 0`. If
`‖f τ‖ ≤ A exp (B · Im τ)` on the half-strip `0 ≤ Re τ ≤ w`, `Im τ ≥ C`, then
`f = O(exp (B · Im τ))` at `i∞`. This is the pointwise form of `isBigO_exp_of_isBigO_exp_strip`,
for callers that have an explicit bound on the closed strip rather than a filter estimate. -/
theorem isBigO_exp_of_periodic_of_strip_bound {E : Type*} [Norm E] {w : ℝ} {f : ℍ → E}
    (hw : 0 < w) (hper : Function.Periodic (f ∘ ofComplex) w) {A B C : ℝ}
    (hbound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ w → C ≤ τ.im → ‖f τ‖ ≤ A * Real.exp (B * τ.im)) :
    f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im) :=
  isBigO_exp_of_isBigO_exp_strip hw hper <| .of_bound A <| eventually_inf_principal.2 <|
    (atImInfty_mem _).2 ⟨C, fun τ hτ hstrip ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hbound τ hstrip.1 hstrip.2.le hτ⟩

end UpperHalfPlane
