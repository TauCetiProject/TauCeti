/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Decay majorants

Let `G` carry a measure `μq` and let `S` translate `G` on the left through `j : S →* G`.
In applications `μq` computes integrals over a quotient `U \ G` by a subgroup `U` whose left
translations, like those of `S`, fix `A` and the norms `‖W t‖`. Let `w : G → [0, ∞]` be a weight,
such as a power of a length function, and let `W t` (`t : ι`) be a family of functions on `G`.
A *decay majorant* of the family with bound `C` is a measurable left `S`-invariant function
`A : G → [0, ∞]` that dominates every `w * ‖W t‖`, is bounded by a finite number `a`, and has
`a * ∫ A ≤ C` (`TauCeti.IsDecayMajorant`).

A decay majorant controls the weighted `L²` norm: `∫ (w * ‖W t‖)² ≤ a * ∫ A ≤ C`
(`TauCeti.IsDecayMajorant.lintegral_sq_le`), and where `1 ≤ w` it bounds `‖W t‖` by `a`
(`TauCeti.IsDecayMajorant.enorm_le`). When `C` is finite, the majorant has finite integral, and
so do the functions of the family where the weight is at least one
(`TauCeti.IsDecayMajorant.lintegral_lt_top`, `TauCeti.IsDecayMajorant.lintegral_enorm_lt_top`).
Decay majorants are produced from orbital bounds by
`MeasureTheory.MeasurePreserving.exists_smul_lintegral_orbital_majorant`.

## Main definitions

* `TauCeti.IsDecayMajorant j μq w C W A a`: `A ≤ a` is a decay majorant of the family `W` for the
  weight `w`, with `a * ∫ A ≤ C`.

## Main results

* `TauCeti.IsDecayMajorant.lintegral_sq_le`: the weighted `L²` bound.
* `TauCeti.IsDecayMajorant.enorm_le`: the pointwise bound where the weight is at least one.
* `TauCeti.IsDecayMajorant.lintegral_lt_top`, `TauCeti.IsDecayMajorant.lintegral_enorm_lt_top`:
  finiteness of the integrals.
* `TauCeti.IsDecayMajorant.of_enorm_le`: a decay majorant passes to any family pointwise
  dominated in `enorm`.
* `TauCeti.IsDecayMajorant.mul_lintegral_sq_le_of_enorm_le`,
  `TauCeti.IsDecayMajorant.lintegral_sq_le_div_of_enorm_le`: `L²` tail bounds for functions
  dominated by `W t` and supported where the weight is at least `M`.

## References

* For a cut pair `(W, W♭)` of Bessel functions on `G₁`, with `S` the Bessel subgroup, `μq` the
  measure of `U \ G₁`, the weight `ℓ_b ^ (3 r³ f)` and the bound `b ^ (400 r²) · #I`, this is
  `New.IsDecayMajorant` in [lsernau/grh-lean, `New/Spanning/Bessel/Basic.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {G S ι E : Type*} [MulOneClass G] [MulOneClass S] [MeasurableSpace G] [ENorm E]

/-- `A` is a *decay majorant* of the family `W` for the weight `w`, with bound `C`: it is
measurable and invariant under left multiplication by `j s`, it dominates `w * ‖W t‖` for every
`t`, it is bounded by a finite number `a`, and `a * ∫ A ∂μq ≤ C`. -/
structure IsDecayMajorant (j : S →* G) (μq : Measure G) (w : G → ℝ≥0∞) (C : ℝ≥0∞)
    (W : ι → G → E) (A : G → ℝ≥0∞) (a : ℝ≥0∞) : Prop where
  /-- The majorant is measurable. -/
  measurable : Measurable A
  /-- The majorant is invariant under left multiplication by `S`. -/
  apply_mul_left (s : S) (y : G) : A (j s * y) = A y
  /-- The majorant dominates every weighted function of the family. -/
  mul_enorm_le (t : ι) (y : G) : w y * ‖W t y‖ₑ ≤ A y
  /-- The majorant is bounded by `a`. -/
  le_bound (y : G) : A y ≤ a
  /-- The bound is finite. -/
  bound_ne_top : a ≠ ∞
  /-- The bound times the integral of the majorant is at most `C`. -/
  bound_mul_lintegral_le : a * ∫⁻ y, A y ∂μq ≤ C

namespace IsDecayMajorant

variable {j : S →* G} {μq : Measure G} {w : G → ℝ≥0∞} {C : ℝ≥0∞} {W : ι → G → E}
  {A : G → ℝ≥0∞} {a : ℝ≥0∞}

/-- A decay majorant for a bound `C` is one for every larger bound. -/
theorem mono_bound (h : IsDecayMajorant j μq w C W A a) {C' : ℝ≥0∞} (hC : C ≤ C') :
    IsDecayMajorant j μq w C' W A a :=
  { h with bound_mul_lintegral_le := h.bound_mul_lintegral_le.trans hC }

/-- A decay majorant for a weight is one for every smaller weight. -/
theorem mono_weight (h : IsDecayMajorant j μq w C W A a) {w' : G → ℝ≥0∞} (hw : w' ≤ w) :
    IsDecayMajorant j μq w' C W A a :=
  { h with mul_enorm_le := fun t y ↦ le_trans (by gcongr; exact hw y) (h.mul_enorm_le t y) }

/-- Where the weight is at least one, every function of the family is bounded by `a`. -/
theorem enorm_le (h : IsDecayMajorant j μq w C W A a) (t : ι) {y : G} (hy : 1 ≤ w y) :
    ‖W t y‖ₑ ≤ a :=
  calc ‖W t y‖ₑ = 1 * ‖W t y‖ₑ := (one_mul _).symm
    _ ≤ w y * ‖W t y‖ₑ := by gcongr
    _ ≤ a := (h.mul_enorm_le t y).trans (h.le_bound y)

/-- **The weighted `L²` bound.** The squared weighted functions of the family have integral at
most `C`, since `(w * ‖W t‖)² ≤ A * A ≤ a * A`. -/
theorem lintegral_sq_le (h : IsDecayMajorant j μq w C W A a) (t : ι) :
    ∫⁻ y, (w y * ‖W t y‖ₑ) ^ 2 ∂μq ≤ C :=
  calc ∫⁻ y, (w y * ‖W t y‖ₑ) ^ 2 ∂μq ≤ ∫⁻ y, a * A y ∂μq := lintegral_mono fun y ↦ by
        rw [sq]
        exact mul_le_mul' ((h.mul_enorm_le t y).trans (h.le_bound y)) (h.mul_enorm_le t y)
    _ = a * ∫⁻ y, A y ∂μq := lintegral_const_mul a h.measurable
    _ ≤ C := h.bound_mul_lintegral_le

/-- If `C ≠ ∞`, the majorant has finite integral. -/
theorem lintegral_lt_top (h : IsDecayMajorant j μq w C W A a) (hC : C ≠ ∞) :
    ∫⁻ y, A y ∂μq < ∞ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [show A = 0 from funext fun y ↦ nonpos_iff_eq_zero.mp (h.le_bound y)]
  · have hle : ∫⁻ y, A y ∂μq ≤ C / a := (ENNReal.le_div_iff_mul_le (.inl ha)
      (.inl h.bound_ne_top)).mpr (by simpa only [mul_comm] using h.bound_mul_lintegral_le)
    exact hle.trans_lt (ENNReal.div_lt_top hC ha)

/-- If `C ≠ ∞` and `1 ≤ w`, every function of the family has finite integral, being dominated
by the majorant. -/
theorem lintegral_enorm_lt_top (h : IsDecayMajorant j μq w C W A a) (hC : C ≠ ∞)
    (hw : ∀ y, 1 ≤ w y) (t : ι) : ∫⁻ y, ‖W t y‖ₑ ∂μq < ∞ :=
  (lintegral_mono fun y ↦ calc ‖W t y‖ₑ = 1 * ‖W t y‖ₑ := (one_mul _).symm
    _ ≤ w y * ‖W t y‖ₑ := by gcongr; exact hw y
    _ ≤ A y := h.mul_enorm_le t y).trans_lt (h.lintegral_lt_top hC)

/-- A decay majorant for `W` is also a decay majorant for any family pointwise dominated by `W`
in `enorm`. -/
theorem of_enorm_le {ι' E' : Type*} [ENorm E'] {W' : ι' → G → E'}
    (h : IsDecayMajorant j μq w C W A a) (hle : ∀ t' y, ∃ t, ‖W' t' y‖ₑ ≤ ‖W t y‖ₑ) :
    IsDecayMajorant j μq w C W' A a :=
  { h with
    mul_enorm_le := fun t' y ↦ by
      obtain ⟨t, ht⟩ := hle t' y
      exact (mul_le_mul_right ht _).trans (h.mul_enorm_le t y) }

/-- **Tail `L²` bound.** If `g` is pointwise bounded in `enorm` by `W t` and its `enorm` vanishes
outside `{y | M ≤ w y}`, then `M ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μq ≤ C`. -/
theorem mul_lintegral_sq_le_of_enorm_le {E' : Type*} [ENorm E']
    (h : IsDecayMajorant j μq w C W A a) (t : ι) {g : G → E'} {M : ℝ≥0∞}
    (hle : ∀ y, ‖g y‖ₑ ≤ ‖W t y‖ₑ) (hsupp : ∀ y, ‖g y‖ₑ ≠ 0 → M ≤ w y) :
    M ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μq ≤ C := by
  calc M ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μq
      ≤ ∫⁻ y, M ^ 2 * ‖g y‖ₑ ^ 2 ∂μq := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ y, (w y * ‖W t y‖ₑ) ^ 2 ∂μq := lintegral_mono fun y ↦ by
        rcases eq_or_ne ‖g y‖ₑ 0 with hg | hg
        · simp [hg]
        · rw [← mul_pow]
          exact pow_le_pow_left (mul_le_mul' (hsupp y hg) (hle y)) 2
    _ ≤ C := h.lintegral_sq_le t

/-- Division form of `IsDecayMajorant.mul_lintegral_sq_le_of_enorm_le`: for nonzero `M`,
`∫⁻ y, ‖g y‖ₑ ^ 2 ∂μq ≤ C / M ^ 2`. -/
theorem lintegral_sq_le_div_of_enorm_le {E' : Type*} [ENorm E']
    (h : IsDecayMajorant j μq w C W A a) (t : ι) {g : G → E'} {M : ℝ≥0∞}
    (hM0 : M ≠ 0) (hle : ∀ y, ‖g y‖ₑ ≤ ‖W t y‖ₑ)
    (hsupp : ∀ y, ‖g y‖ₑ ≠ 0 → M ≤ w y) :
    ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μq ≤ C / M ^ 2 := by
  rcases eq_or_ne M ∞ with rfl | hM
  · have hg0 : ∀ y, ‖g y‖ₑ = 0 := fun y ↦ by
      by_contra hg
      have hw : w y = ∞ := top_le_iff.mp (hsupp y hg)
      have hW : ‖W t y‖ₑ ≠ 0 := fun h0 ↦ hg (nonpos_iff_eq_zero.mp (h0 ▸ hle y))
      have htop : ∞ ≤ a := by
        calc ∞ = w y * ‖W t y‖ₑ := by rw [hw, ENNReal.top_mul hW]
          _ ≤ A y := h.mul_enorm_le t y
          _ ≤ a := h.le_bound y
      exact h.bound_ne_top (top_le_iff.mp htop)
    simp [hg0]
  · exact (ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero 2 hM0)) (.inl (ENNReal.pow_ne_top hM))).mpr
      (by rw [mul_comm]; exact h.mul_lintegral_sq_le_of_enorm_le t hle hsupp)

end IsDecayMajorant

end TauCeti
