/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Extension
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Topology.ConnectedComponents

/-!
# The horizon radii of the Kerr–Newman family

For `Λ = 0` the function `Δ_r = r² - 2Mr + a² + e²` of the Kerr–Newman family has the roots

`r_± = M ± √(M² - a² - e²)`

when `a² + e² ≤ M²`. The family is *subextremal* if `a² + e² < M²`, with `r_- < r_+`, and *extremal*
if `a² + e² = M²`, with the double root `r_± = M`. If `a² + e² > M²` then `Δ_r` has no zero. Kerr is
the case `e = 0`, and Schwarzschild the case `a = e = 0`, with `r_- = 0` and `r_+ = 2M` for `M ≥ 0`.
The square root is `0` where its argument is negative, so for `a² + e² > M²` both radii below are
`M`, and have no geometric meaning.

The exterior `r > r_+` is a Boyer–Lindquist block when `a² + e² ≤ M²` and either `M ≥ 0` or `a ≠ 0`.
The interior `r_- < r < r_+` is a block when `a² + e² < M²`, and is empty otherwise. The change to
Kerr-star coordinates is explicit: on each interval without `r_±`, in the subextremal case,

`T(r) = r + (r_+² + a²)/(r_+ - r_-) log |r - r_+| - (r_-² + a²)/(r_+ - r_-) log |r - r_-|`,
`P(r) = a/(r_+ - r_-) (log |r - r_+| - log |r - r_-|)`,

and in the extremal case `T(r) = r + 2M log |r - M| - (M² + a²)/(r - M)` and `P(r) = -a/(r - M)`.

## Main definitions

* `TauCeti.Manifold.kerrNewmanOuterRadius`, `TauCeti.Manifold.kerrNewmanInnerRadius`: the radii
  `r_+` and `r_-`.

## Main results

* `TauCeti.Manifold.knadsDeltaR_zero_cosmological_eq_mul_of_le`: the factorization
  `Δ_r = (r - r_-)(r - r_+)`.
* `TauCeti.Manifold.knadsDeltaR_zero_cosmological_eq_zero_iff_of_le`,
  `TauCeti.Manifold.knadsDeltaR_zero_cosmological_neg_iff` and
  `TauCeti.Manifold.knadsDeltaR_zero_cosmological_pos_iff_of_le`: the zeros and the sign of `Δ_r`.
* `TauCeti.Manifold.connectedComponentIn_knadsBlockRadii_of_kerrNewmanOuterRadius_lt` and
  `TauCeti.Manifold.connectedComponentIn_knadsBlockRadii_of_mem_Ioo`: under these conditions the
  exterior and the interior are blocks.
* `TauCeti.Manifold.isKerrStarPrimitive_of_lt` and `TauCeti.Manifold.isKerrStarPrimitive_of_eq`: the
  change of coordinates in the subextremal and in the extremal case.

## References

* R. H. Boyer, R. W. Lindquist, *Maximal analytic extension of the Kerr metric*,
  J. Math. Phys. **8** (1967), 265–281.
* The formulas for `T` and their proofs follow the nonrotating cases in
  `TauCeti.Geometry.Manifold.Lorentzian.Model.Tortoise`:
  `TauCeti.Manifold.hasDerivAt_reissnerNordstromTortoise` for the subextremal and
  `TauCeti.Manifold.hasDerivAt_extremalReissnerNordstromTortoise` for the extremal
  Reissner–Nordström metric.
-/

public section

noncomputable section

open Real Set

namespace TauCeti.Manifold

/-! ### The radii -/

/-- The **outer horizon radius** `r_+ = M + √(M² - a² - e²)` of the Kerr–Newman family, the larger
root of `Δ_r` for `a² + e² ≤ M²`. -/
def kerrNewmanOuterRadius (M a e : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 - e ^ 2)

/-- The **inner horizon radius** `r_- = M - √(M² - a² - e²)` of the Kerr–Newman family, the smaller
root of `Δ_r` for `a² + e² ≤ M²`. -/
def kerrNewmanInnerRadius (M a e : ℝ) : ℝ := M - √(M ^ 2 - a ^ 2 - e ^ 2)

variable {M a e r : ℝ}

theorem kerrNewmanOuterRadius_def (M a e : ℝ) :
    kerrNewmanOuterRadius M a e = M + √(M ^ 2 - a ^ 2 - e ^ 2) := (rfl)

theorem kerrNewmanInnerRadius_def (M a e : ℝ) :
    kerrNewmanInnerRadius M a e = M - √(M ^ 2 - a ^ 2 - e ^ 2) := (rfl)

/-- The sum of the radii is `2M`. -/
theorem kerrNewmanInnerRadius_add_kerrNewmanOuterRadius (M a e : ℝ) :
    kerrNewmanInnerRadius M a e + kerrNewmanOuterRadius M a e = 2 * M := by
  rw [kerrNewmanInnerRadius, kerrNewmanOuterRadius]
  ring

/-- The product of the radii is `a² + e²` when `a² + e² ≤ M²`. -/
theorem kerrNewmanInnerRadius_mul_kerrNewmanOuterRadius (h : a ^ 2 + e ^ 2 ≤ M ^ 2) :
    kerrNewmanInnerRadius M a e * kerrNewmanOuterRadius M a e = a ^ 2 + e ^ 2 := by
  have hs := sq_sqrt (by linarith : 0 ≤ M ^ 2 - a ^ 2 - e ^ 2)
  rw [kerrNewmanInnerRadius, kerrNewmanOuterRadius]
  linear_combination -hs

theorem le_kerrNewmanOuterRadius (M a e : ℝ) : M ≤ kerrNewmanOuterRadius M a e :=
  le_add_of_nonneg_right (sqrt_nonneg _)

theorem kerrNewmanInnerRadius_le_kerrNewmanOuterRadius (M a e : ℝ) :
    kerrNewmanInnerRadius M a e ≤ kerrNewmanOuterRadius M a e :=
  (sub_le_self _ (sqrt_nonneg _)).trans (le_kerrNewmanOuterRadius M a e)

/-- The radii are distinct exactly in the subextremal case. -/
theorem kerrNewmanInnerRadius_lt_kerrNewmanOuterRadius_iff :
    kerrNewmanInnerRadius M a e < kerrNewmanOuterRadius M a e ↔ a ^ 2 + e ^ 2 < M ^ 2 := by
  have h : kerrNewmanInnerRadius M a e < kerrNewmanOuterRadius M a e ↔
      0 < √(M ^ 2 - a ^ 2 - e ^ 2) := by
    rw [kerrNewmanInnerRadius, kerrNewmanOuterRadius]
    constructor <;> intro h <;> linarith
  rw [h, sqrt_pos]
  constructor <;> intro h <;> linarith

/-- For `M ≥ 0` the inner radius is nonnegative. -/
theorem kerrNewmanInnerRadius_nonneg (hM : 0 ≤ M) (a e : ℝ) : 0 ≤ kerrNewmanInnerRadius M a e :=
  sub_nonneg.mpr <| (sqrt_le_left hM).mpr (by nlinarith [sq_nonneg a, sq_nonneg e])

/-- For `M > 0` the inner radius is positive exactly when there is rotation or charge. -/
theorem kerrNewmanInnerRadius_pos_iff (hM : 0 < M) :
    0 < kerrNewmanInnerRadius M a e ↔ a ≠ 0 ∨ e ≠ 0 := by
  rw [kerrNewmanInnerRadius, sub_pos, sqrt_lt' hM, ← not_iff_not, not_lt, not_or, not_not, not_not]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, he⟩ ↦ by simp [ha, he]⟩ <;>
    exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg a, sq_nonneg e])

/-- For `M > 0` the outer radius is positive. -/
theorem kerrNewmanOuterRadius_pos (hM : 0 < M) (a e : ℝ) : 0 < kerrNewmanOuterRadius M a e :=
  hM.trans_le (le_kerrNewmanOuterRadius M a e)

/-- For `M ≤ 0` the outer radius is nonpositive. -/
theorem kerrNewmanOuterRadius_nonpos (hM : M ≤ 0) (a e : ℝ) : kerrNewmanOuterRadius M a e ≤ 0 := by
  have h := (sqrt_le_left (neg_nonneg.mpr hM)).mpr
    (by nlinarith [sq_nonneg a, sq_nonneg e] : M ^ 2 - a ^ 2 - e ^ 2 ≤ (-M) ^ 2)
  rw [kerrNewmanOuterRadius]
  linarith

/-- **The Schwarzschild radius**: without rotation and charge, `r_+ = 2M` for `M ≥ 0`. -/
theorem kerrNewmanOuterRadius_zero_zero (hM : 0 ≤ M) : kerrNewmanOuterRadius M 0 0 = 2 * M := by
  rw [kerrNewmanOuterRadius]
  simp [sqrt_sq hM, two_mul]

/-- Without rotation and charge, `r_- = 0` for `M ≥ 0`. -/
theorem kerrNewmanInnerRadius_zero_zero (hM : 0 ≤ M) : kerrNewmanInnerRadius M 0 0 = 0 := by
  rw [kerrNewmanInnerRadius]
  simp [sqrt_sq hM]

/-- In the extremal case the outer radius is `M`. -/
theorem kerrNewmanOuterRadius_of_eq (h : a ^ 2 + e ^ 2 = M ^ 2) :
    kerrNewmanOuterRadius M a e = M := by
  rw [kerrNewmanOuterRadius, sub_sub, h, sub_self, sqrt_zero, add_zero]

/-- In the extremal case the inner radius is `M`. -/
theorem kerrNewmanInnerRadius_of_eq (h : a ^ 2 + e ^ 2 = M ^ 2) :
    kerrNewmanInnerRadius M a e = M := by
  rw [kerrNewmanInnerRadius, sub_sub, h, sub_self, sqrt_zero, sub_zero]

/-! ### The zeros and the sign of `Δ_r` -/

/-- **The factorization of `Δ_r`** for `Λ = 0` and `a² + e² ≤ M²`. -/
theorem knadsDeltaR_zero_cosmological_eq_mul_of_le (h : a ^ 2 + e ^ 2 ≤ M ^ 2) (r : ℝ) :
    knadsDeltaR M a e 0 r =
      (r - kerrNewmanInnerRadius M a e) * (r - kerrNewmanOuterRadius M a e) := by
  rw [knadsDeltaR_zero_cosmological]
  linear_combination r * kerrNewmanInnerRadius_add_kerrNewmanOuterRadius M a e -
    kerrNewmanInnerRadius_mul_kerrNewmanOuterRadius h

/-- The zeros of `Δ_r` for `Λ = 0` and `a² + e² ≤ M²` are `r_-` and `r_+`. -/
theorem knadsDeltaR_zero_cosmological_eq_zero_iff_of_le (h : a ^ 2 + e ^ 2 ≤ M ^ 2) :
    knadsDeltaR M a e 0 r = 0 ↔
      r = kerrNewmanInnerRadius M a e ∨ r = kerrNewmanOuterRadius M a e := by
  rw [knadsDeltaR_zero_cosmological_eq_mul_of_le h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For `Λ = 0`, `Δ_r` is negative exactly between the radii. In particular it is nowhere negative
unless the parameters are subextremal. -/
theorem knadsDeltaR_zero_cosmological_neg_iff :
    knadsDeltaR M a e 0 r < 0 ↔
      r ∈ Ioo (kerrNewmanInnerRadius M a e) (kerrNewmanOuterRadius M a e) := by
  have h : knadsDeltaR M a e 0 r < 0 ↔ (r - M) ^ 2 < M ^ 2 - a ^ 2 - e ^ 2 := by
    rw [knadsDeltaR_zero_cosmological]
    constructor <;> intro h <;> linarith
  rw [h, sq_lt, mem_Ioo, kerrNewmanInnerRadius, kerrNewmanOuterRadius]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- For `Λ = 0` and `a² + e² ≤ M²`, `Δ_r` is positive exactly outside the closed interval between
the radii. -/
theorem knadsDeltaR_zero_cosmological_pos_iff_of_le (h : a ^ 2 + e ^ 2 ≤ M ^ 2) :
    0 < knadsDeltaR M a e 0 r ↔
      r < kerrNewmanInnerRadius M a e ∨ kerrNewmanOuterRadius M a e < r := by
  have h' := kerrNewmanInnerRadius_le_kerrNewmanOuterRadius M a e
  rw [knadsDeltaR_zero_cosmological_eq_mul_of_le h, mul_pos_iff]
  constructor
  · rintro (⟨-, h₂⟩ | ⟨h₁, -⟩)
    exacts [.inr (by linarith), .inl (by linarith)]
  · rintro (h₁ | h₂)
    exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]

/-- For `Λ = 0`, `Δ_r` is positive for `r > r_+`, with no condition on the parameters. -/
theorem knadsDeltaR_zero_cosmological_pos_of_kerrNewmanOuterRadius_lt
    (hr : kerrNewmanOuterRadius M a e < r) : 0 < knadsDeltaR M a e 0 r := by
  have hM : √(M ^ 2 - a ^ 2 - e ^ 2) < r - M := by
    rw [kerrNewmanOuterRadius] at hr
    linarith
  have h := (sqrt_lt' ((sqrt_nonneg _).trans_lt hM)).mp hM
  rw [knadsDeltaR_zero_cosmological]
  linarith

/-- For `Λ = 0` and `a² + e² > M²`, `Δ_r` is everywhere positive: there are no horizons. -/
theorem knadsDeltaR_zero_cosmological_pos_of_lt (h : M ^ 2 < a ^ 2 + e ^ 2) (r : ℝ) :
    0 < knadsDeltaR M a e 0 r := by
  rw [knadsDeltaR_zero_cosmological]
  nlinarith [sq_nonneg (r - M)]

/-! ### The exterior and the interior as blocks -/

/-- **The exterior is a block**: for `a² + e² ≤ M²`, and `M ≥ 0` if `a = 0`, the component of a
radius `r > r_+` is `(r_+, ∞)`. -/
theorem connectedComponentIn_knadsBlockRadii_of_kerrNewmanOuterRadius_lt (hM : a ≠ 0 ∨ 0 ≤ M)
    (h : a ^ 2 + e ^ 2 ≤ M ^ 2) (hr : kerrNewmanOuterRadius M a e < r) :
    connectedComponentIn (knadsBlockRadii M a e 0) r = Ioi (kerrNewmanOuterRadius M a e) := by
  refine isPreconnected_Ioi.connectedComponentIn_eq_of_closure_inter_subset hr isOpen_Ioi
    (inter_eq_left.mpr fun s hs ↦ mem_knadsBlockRadii.mpr
      ⟨(knadsDeltaR_zero_cosmological_pos_of_kerrNewmanOuterRadius_lt hs).ne',
        hM.imp_right fun hM ↦ ((hM.trans (le_kerrNewmanOuterRadius M a e)).trans_lt hs).ne'⟩) ?_
  rw [closure_Ioi]
  exact fun s hs ↦ hs.1.lt_of_ne fun h0 ↦ (mem_knadsBlockRadii.mp hs.2).1
    ((knadsDeltaR_zero_cosmological_eq_zero_iff_of_le h).mpr (.inr h0.symm))

/-- **The interior is a block**: the component of a radius `r` with `r_- < r < r_+` is
`(r_-, r_+)`. -/
theorem connectedComponentIn_knadsBlockRadii_of_mem_Ioo
    (hr : r ∈ Ioo (kerrNewmanInnerRadius M a e) (kerrNewmanOuterRadius M a e)) :
    connectedComponentIn (knadsBlockRadii M a e 0) r =
      Ioo (kerrNewmanInnerRadius M a e) (kerrNewmanOuterRadius M a e) := by
  have h := (kerrNewmanInnerRadius_lt_kerrNewmanOuterRadius_iff.mp (hr.1.trans hr.2)).le
  have h0 : 0 ∉ Ioo (kerrNewmanInnerRadius M a e) (kerrNewmanOuterRadius M a e) := by
    rw [← knadsDeltaR_zero_cosmological_neg_iff, knadsDeltaR_zero_cosmological, not_lt]
    nlinarith [sq_nonneg a, sq_nonneg e]
  refine isPreconnected_Ioo.connectedComponentIn_eq_of_closure_inter_subset hr isOpen_Ioo
    (inter_eq_left.mpr fun s hs ↦ mem_knadsBlockRadii.mpr
      ⟨(knadsDeltaR_zero_cosmological_neg_iff.mpr hs).ne, .inr (ne_of_mem_of_not_mem hs h0)⟩) ?_
  rw [closure_Ioo (hr.1.trans hr.2).ne]
  exact fun s hs ↦ ⟨hs.1.1.lt_of_ne fun h0 ↦ (mem_knadsBlockRadii.mp hs.2).1
      ((knadsDeltaR_zero_cosmological_eq_zero_iff_of_le h).mpr (.inl h0.symm)),
    hs.1.2.lt_of_ne fun h0 ↦ (mem_knadsBlockRadii.mp hs.2).1
      ((knadsDeltaR_zero_cosmological_eq_zero_iff_of_le h).mpr (.inr h0))⟩

/-! ### The change of coordinates -/

/-- **Kerr-star primitives of a subextremal Kerr–Newman metric.** For `a² + e² < M²` the change to
Kerr-star coordinates is given by logarithms on every set of radii without `r_±`. Mathlib's
`Real.log x` is `log |x|`, so one formula covers the exterior and the interior. -/
theorem isKerrStarPrimitive_of_lt (h : a ^ 2 + e ^ 2 < M ^ 2) {s : Set ℝ}
    (h₁ : kerrNewmanInnerRadius M a e ∉ s) (h₂ : kerrNewmanOuterRadius M a e ∉ s) :
    IsKerrStarPrimitive M a e 0 s
      (fun r ↦ r + (kerrNewmanOuterRadius M a e ^ 2 + a ^ 2) /
          (kerrNewmanOuterRadius M a e - kerrNewmanInnerRadius M a e) *
            log (r - kerrNewmanOuterRadius M a e) -
        (kerrNewmanInnerRadius M a e ^ 2 + a ^ 2) /
          (kerrNewmanOuterRadius M a e - kerrNewmanInnerRadius M a e) *
            log (r - kerrNewmanInnerRadius M a e))
      (fun r ↦ a / (kerrNewmanOuterRadius M a e - kerrNewmanInnerRadius M a e) *
        (log (r - kerrNewmanOuterRadius M a e) - log (r - kerrNewmanInnerRadius M a e))) := by
  have hpq := (sub_pos.mpr (kerrNewmanInnerRadius_lt_kerrNewmanOuterRadius_iff.mpr h)).ne'
  have hΔ (r : ℝ) := knadsDeltaR_zero_cosmological_eq_mul_of_le h.le r
  generalize kerrNewmanOuterRadius M a e = p at *
  generalize kerrNewmanInnerRadius M a e = q at *
  have hp (r) (hr : r ∈ s) : r ≠ p := fun h0 ↦ h₂ (h0 ▸ hr)
  have hq (r) (hr : r ∈ s) : r ≠ q := fun h0 ↦ h₁ (h0 ▸ hr)
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hΔ]
    exact mul_ne_zero (sub_ne_zero.mpr (hq r hr)) (sub_ne_zero.mpr (hp r hr))
  · have hp' := sub_ne_zero.mpr (hp r hr)
    have hq' := sub_ne_zero.mpr (hq r hr)
    refine (((hasDerivAt_id' r).add ((hasDerivAt_log_shift (hp r hr)).const_mul _)).sub
      ((hasDerivAt_log_shift (hq r hr)).const_mul _)).congr_deriv ?_
    rw [hΔ, knadsXi_zero_right]
    field_simp
    ring
  · have hp' := sub_ne_zero.mpr (hp r hr)
    have hq' := sub_ne_zero.mpr (hq r hr)
    refine (((hasDerivAt_log_shift (hp r hr)).sub
      (hasDerivAt_log_shift (hq r hr))).const_mul _).congr_deriv ?_
    rw [hΔ, knadsXi_zero_right]
    field_simp
    ring

/-- **Kerr-star primitives of an extremal Kerr–Newman metric.** For `a² + e² = M²` the change to
Kerr-star coordinates is given by `T(r) = r + 2M log |r - M| - (M² + a²)/(r - M)` and
`P(r) = -a/(r - M)` on every set of radii without the double root `M` of `Δ_r`. The pole term of `T`
is nonzero exactly when `M ≠ 0`; for `M = 0` also `a = e = 0`, and then `T(r) = r` and `P = 0`. -/
theorem isKerrStarPrimitive_of_eq (h : a ^ 2 + e ^ 2 = M ^ 2) {s : Set ℝ} (hs : M ∉ s) :
    IsKerrStarPrimitive M a e 0 s
      (fun r ↦ r + 2 * M * log (r - M) - (M ^ 2 + a ^ 2) / (r - M)) (fun r ↦ -a / (r - M)) := by
  have hΔ (r : ℝ) : knadsDeltaR M a e 0 r = (r - M) ^ 2 := by
    rw [knadsDeltaR_zero_cosmological]
    linear_combination h
  have hM (r) (hr : r ∈ s) : r ≠ M := fun h0 ↦ hs (h0 ▸ hr)
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hΔ]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hM r hr))
  · have hr' := sub_ne_zero.mpr (hM r hr)
    refine (((hasDerivAt_id' r).add ((hasDerivAt_log_shift (hM r hr)).const_mul (2 * M))).sub
      ((hasDerivAt_const r (M ^ 2 + a ^ 2)).div ((hasDerivAt_id' r).sub_const M)
        hr')).congr_deriv ?_
    rw [hΔ, knadsXi_zero_right]
    field_simp
    ring
  · have hr' := sub_ne_zero.mpr (hM r hr)
    refine ((hasDerivAt_const r (-a)).div ((hasDerivAt_id' r).sub_const M) hr').congr_deriv ?_
    rw [hΔ, knadsXi_zero_right]
    field_simp
    ring

end TauCeti.Manifold
