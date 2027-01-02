/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Module
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Analysis.Normed.Group.AddCircle.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moduli of smoothness

For a function `f : G → F` on a normed additive group `G` with a measure `μ`, an exponent `p` and
an order `r`, the modulus of smoothness

`ω_r(f, t)_p = sup_{‖h‖ ≤ t} ‖Δ_h^r f‖_p`

measures the smoothness of `f` in `Lᵖ(μ)` by its iterated forward differences
`Δ_h^r f = ∑_{k=0}^r (-1)^(r-k) C(r, k) f(· + k h)`, Mathlib's `fwdDiff` iterated `r` times
(`fwdDiff_iter_eq_sum_shift` is the binomial expansion). The model cases are a finite-dimensional
real inner product space with Lebesgue measure and the torus with its Haar measure. The modulus
takes values in `ℝ≥0∞`, and `f` need not lie in `Lᵖ`. It is unrelated to the modulus of smoothness
of a normed space, `TauCeti.modulusOfSmoothness`, which measures the geometry of its unit ball.

The interesting range of exponents is `0 < p ≤ ∞`. For `p < 1` the `Lᵖ` seminorm is only a
quasi-seminorm, but it is a `ρ`-seminorm with `ρ = min 1 p` (`TauCeti.eLpNorm_add_rpow_min_le`),
so the bounds below are stated for `ρ`-th powers, the form in which they combine and iterate for
every `p`. For `1 ≤ p` they are the familiar bounds of the modulus itself.

This file proves the elementary properties of the modulus: the modulus of positive order vanishes
for `t ≤ 0`; the modulus is monotone in `t`; its `ρ`-th power is subadditive in `f`; it is
homogeneous; and, when `μ` is invariant under translation,
`ω_{r+k}(f, t)_p ^ ρ ≤ 2 ^ k ω_r(f, t)_p ^ ρ`,
`ω_r(f, t)_p ^ ρ ≤ 2 ^ r ‖f‖_p ^ ρ` (for `p ≠ 0` equivalently
`ω_{r+k}(f, t)_p ≤ 2 ^ (k / ρ) ω_r(f, t)_p` and `ω_r(f, t)_p ≤ 2 ^ (r / ρ) ‖f‖_p`; for `p = 0` the
`ρ`-th powers are all `1`, the factor `2 ^ (k / ρ)` is `(2 ^ k) ^ ρ⁻¹ = 1` in Lean, and the
unpowered bounds hold because `‖·‖_0` only records measurability) and, on a real normed space or on
the torus,
`ω_r(f, m t)_p ^ ρ ≤ m ^ r ω_r(f, t)_p ^ ρ` for `m ≠ 0`. For `p < ∞` and `f ∈ Lᵖ`, the modulus of
every positive order tends to zero with `t`, by the continuity of translation in `Lᵖ`.

For an order `r ≠ 0` and a real dilation factor `a ≥ 0` the bound
`ω_r(f, a t)_p ≤ r ^ (1/p - 1)₊ (1 + a) ^ (r + (1/p - 1)₊) ω_r(f, t)_p` holds, again on a real
normed space and on the torus; in Lean the exponent `(1/p - 1)₊` is `(p⁻¹ - 1).toReal`. For
`p < 1` its exponent of `1 + a` is `r - 1 + 1/p`, as in Kolomoitsev–Tikhonov, Section 2, rather
than the `r / p` that iterating the `ρ`-triangle inequality gives. It rests
on the identity `Δ_{m h}^r f = ∑_{i ∈ {0, …, m - 1}^r} Δ_h^r f(· + (i₁ + ⋯ + iᵣ) h)`: of its `m ^ r`
translates at most `r (m - 1) + 1` are distinct, and the `ρ`-triangle inequality is needed only
across distinct translates. Rounding `a` up to an integer `m ≤ 1 + a` then gives the bound. For
`1 ≤ p` it reads `ω_r(f, a t)_p ≤ (1 + a) ^ r ω_r(f, t)_p`.

## Main declarations

* `MeasureTheory.Measure.modulusOfSmoothness`: the modulus of smoothness `ω_r(f, t)_p`.
* `MeasureTheory.Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness`: a difference with
  a step of norm at most `t`, measured on any set, is bounded by the modulus at `t`.
* `MeasureTheory.Measure.modulusOfSmoothness_add_rpow_min_le`: `ρ`-subadditivity in `f`.
* `MeasureTheory.Measure.modulusOfSmoothness_const_smul`,
  `MeasureTheory.Measure.modulusOfSmoothness_neg`: homogeneity in `f`.
* `MeasureTheory.Measure.modulusOfSmoothness_order_add_rpow_min_le`: raising the order by `k`
  costs at most a factor `2 ^ k` in the `ρ`-th power.
* `MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_two_pow_mul`: the bound by `‖f‖_p`.
* `MeasureTheory.Measure.modulusOfSmoothness_order_add_le`,
  `MeasureTheory.Measure.modulusOfSmoothness_le_two_pow_rpow_inv_mul`: the same two bounds for
  the modulus itself, `ω_{r+k}(f, t)_p ≤ 2 ^ (k / ρ) ω_r(f, t)_p` and
  `ω_r(f, t)_p ≤ 2 ^ (r / ρ) ‖f‖_p`, where the factors `(2 ^ k) ^ ρ⁻¹` and `(2 ^ r) ^ ρ⁻¹` are
  `1` for `p = 0`.
* `MeasureTheory.Measure.modulusOfSmoothness_ne_top`: the modulus is finite if
  `‖f‖_p` is.
* `MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le`: the dilation bound
  `ω_r(f, m t)_p ^ ρ ≤ m ^ r ω_r(f, t)_p ^ ρ` on a real normed space, from the general
  `MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq` and
  `MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_of_exists_nsmul_eq`.
* `TauCeti.eLpNorm_fwdDiff_iter_nsmul_le`:
  `‖Δ_{m h}^r f‖_p ≤ (r (m - 1) + 1) ^ (1/p - 1)₊ m ^ r ‖Δ_h^r f‖_p`, from the bound
  `TauCeti.eLpNorm_sum_comp_add_le` for sums of translates with few distinct shifts.
* `MeasureTheory.Measure.modulusOfSmoothness_mul_le`: the dilation bound
  `ω_r(f, a t)_p ≤ r ^ (1/p - 1)₊ (1 + a) ^ (r + (1/p - 1)₊) ω_r(f, t)_p` for `r ≠ 0` and real
  `a ≥ 0` on a real normed space, from the general
  `MeasureTheory.Measure.modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq`.
* `MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_unitAddTorus` and
  `MeasureTheory.Measure.modulusOfSmoothness_mul_le_unitAddTorus`: both dilation bounds on the
  torus `(ℝ / ℤ)^ι`, where every step of norm at most `m t` is `m` times a step of norm at most `t`
  (`UnitAddTorus.exists_nsmul_eq_and_norm_eq_div`).
* `MeasureTheory.Measure.tendsto_modulusOfSmoothness_zero`: `ω_r(f, t)_p → 0` as `t → 0` for
  `f ∈ Lᵖ`, `p < ∞` and `r ≥ 1`.
* `TauCeti.le_mul_add_sum_of_le_mul_add_sum_succ`: the induction on `r - k` behind the discrete
  form of Marchaud's inequality, for any family of quantities indexed by an order and a radius,
  which bounds each order by the next one; it serves the modulus of smoothness on a group and on
  an interval.

## References

* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Chapter 2, §7.
* Yu. Kolomoitsev, S. Tikhonov, *Properties of moduli of smoothness in `L_p(ℝ^d)`*,
  J. Approx. Theory 257 (2020), Section 2.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal fwdDiff

namespace TauCeti

variable {G F : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] {μ : MeasureTheory.Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞}

open MeasureTheory

/-- Iterated forward differences of an almost everywhere strongly measurable function are almost
everywhere strongly measurable, for a translation-invariant measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fwdDiff_iter {f : G → F}
    (hf : AEStronglyMeasurable f μ) (h : G) (r : ℕ) :
    AEStronglyMeasurable (Δ_[h]^[r] f) μ := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp_measurePreserving (measurePreserving_add_right μ h)).sub ih

/-- A forward difference at most doubles the `ρ`-th power of the `Lᵖ` seminorm, `ρ = min 1 p`,
for a translation-invariant measure: `‖Δ_h f‖_p ^ ρ ≤ 2 ‖f‖_p ^ ρ`. -/
theorem eLpNorm_fwdDiff_rpow_min_le (f : G → F) (h : G) :
    eLpNorm (Δ_[h] f) p μ ^ (min 1 p).toReal ≤ 2 * eLpNorm f p μ ^ (min 1 p).toReal := by
  have hsplit : Δ_[h] f = (fun x ↦ f (x + h)) + -f := by
    ext x
    simp [fwdDiff, sub_eq_add_neg]
  rw [hsplit, two_mul]
  refine (eLpNorm_add_rpow_min_le _ _).trans_eq ?_
  rw [eLpNorm_comp_add_right, eLpNorm_neg]

/-- A forward difference of order `k` multiplies the `ρ`-th power of the `Lᵖ` seminorm,
`ρ = min 1 p`, by at most `2 ^ k`, for a translation-invariant measure. -/
theorem eLpNorm_fwdDiff_iter_rpow_min_le (f : G → F) (h : G) (k : ℕ) :
    eLpNorm (Δ_[h]^[k] f) p μ ^ (min 1 p).toReal ≤ 2 ^ k * eLpNorm f p μ ^ (min 1 p).toReal := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (eLpNorm_fwdDiff_rpow_min_le _ h).trans (mul_le_mul_right ih _)

/-- A forward difference of order `r` with step `m • h` is controlled by the one with step `h`:
`‖Δ_{m h}^r f‖_p ^ ρ ≤ m ^ r ‖Δ_h^r f‖_p ^ ρ`, `ρ = min 1 p`, for `p ≠ 0` and a
translation-invariant measure. Each factor `Δ_{m h}` is a sum of `m` translates of `Δ_h`. -/
theorem eLpNorm_fwdDiff_iter_nsmul_rpow_min_le (hp : p ≠ 0) (f : G → F) (h : G) (m r : ℕ) :
    eLpNorm (Δ_[m • h]^[r] f) p μ ^ (min 1 p).toReal ≤
      m ^ r * eLpNorm (Δ_[h]^[r] f) p μ ^ (min 1 p).toReal := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    -- `Δ_{m h}^{r+1} f` is the sum over `i < m` of the translates by `i • h` of
    -- `Δ_{m h}^r (Δ_h f)`.
    have hsum : Δ_[m • h]^[r + 1] f =
        ∑ i ∈ Finset.range m, fun x ↦ Δ_[m • h]^[r] (Δ_[h] f) (x + i • h) := by
      have hstep : Δ_[m • h] f = ∑ i ∈ Finset.range m, fun x ↦ Δ_[h] f (x + i • h) := by
        ext x
        rw [fwdDiff_nsmul_eq_sum, Finset.sum_apply]
      rw [Function.iterate_succ_apply, hstep, fwdDiff_iter_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ funext (fwdDiff_iter_comp_add _ _ _ _)
    calc eLpNorm (Δ_[m • h]^[r + 1] f) p μ ^ (min 1 p).toReal
        ≤ ∑ i ∈ Finset.range m,
            eLpNorm (fun x ↦ Δ_[m • h]^[r] (Δ_[h] f) (x + i • h)) p μ ^ (min 1 p).toReal := by
          rw [hsum]
          exact eLpNorm_sum_rpow_min_le hp _ _
      _ = m * eLpNorm (Δ_[m • h]^[r] (Δ_[h] f)) p μ ^ (min 1 p).toReal := by
          simp [eLpNorm_comp_add_right]
      _ ≤ m * (m ^ r * eLpNorm (Δ_[h]^[r + 1] f) p μ ^ (min 1 p).toReal) := by
          rw [Function.iterate_succ_apply]
          exact mul_le_mul_right (ih _) _
      _ = m ^ (r + 1) * eLpNorm (Δ_[h]^[r + 1] f) p μ ^ (min 1 p).toReal := by
          rw [pow_succ', mul_assoc]

omit [MeasurableAdd G] [μ.IsAddRightInvariant] in
/-- **Doubling the step of a difference**, for any measure: let `ρ = min 1 p` and let the
differences of order `j + 1` be measured against a monotone family of measures `ν j`. If, for
every `g` and `j`, `‖Δ_{2h}^j (Δ_h (Δ_h g))‖_{Lᵖ(μ)} ^ ρ ≤ 2 ^ j ‖Δ_h^{j+2} g‖_{Lᵖ(ν (j+1))} ^ ρ`,
as when `Δ_{2h}^j` is expanded into `2 ^ j` translates of `Δ_h^j`, then
`‖Δ_h^j g‖_{Lᵖ(μ)} ^ ρ ≤ 2 ^ (-j ρ) ‖Δ_{2h}^j g‖_{Lᵖ(μ)} ^ ρ + 2 ^ j ‖Δ_h^{j+1} g‖_{Lᵖ(ν j)} ^ ρ`.
The proof rests on the identity `Δ_h = 2⁻¹ Δ_{2h} - 2⁻¹ Δ_h²`. -/
theorem eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul_add_of_forall_le [NormedSpace ℝ F]
    {ν : ℕ → Measure G} (hν : Monotone ν) {h : G}
    (hsecond : ∀ (g : G → F) (j : ℕ),
      eLpNorm (Δ_[2 • h]^[j] (Δ_[h] (Δ_[h] g))) p μ ^ (min 1 p).toReal ≤
        2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p (ν (j + 1)) ^ (min 1 p).toReal)
    (g : G → F) (j : ℕ) :
    eLpNorm (Δ_[h]^[j] g) p μ ^ (min 1 p).toReal ≤
      ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ j * eLpNorm (Δ_[2 • h]^[j] g) p μ ^ (min 1 p).toReal +
        2 ^ j * eLpNorm (Δ_[h]^[j + 1] g) p (ν j) ^ (min 1 p).toReal := by
  set ρ := (min 1 p).toReal
  have ha : (2⁻¹ : ℝ≥0∞) ^ ρ ≤ 1 := ENNReal.rpow_le_one (by norm_num) ENNReal.toReal_nonneg
  have hhalf : ‖(2⁻¹ : ℝ)‖ₑ ^ ρ = (2⁻¹ : ℝ≥0∞) ^ ρ ∧ ‖(-2⁻¹ : ℝ)‖ₑ ^ ρ = (2⁻¹ : ℝ≥0∞) ^ ρ := by
    simp [eNorm_eq_nnNorm, ENNReal.coe_inv]
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    set X := eLpNorm (Δ_[h]^[j + 1 + 1] g) p (ν (j + 1)) ^ ρ
    set Y := eLpNorm (Δ_[2 • h]^[j + 1] g) p μ ^ ρ
    -- `Δ_h g = 2⁻¹ • Δ_{2h} g - 2⁻¹ • Δ_h (Δ_h g)`
    have hsplit : Δ_[h] g = (2⁻¹ : ℝ) • Δ_[2 • h] g + (-2⁻¹ : ℝ) • Δ_[h] (Δ_[h] g) := by
      ext x
      simp only [fwdDiff, two_nsmul, Pi.add_apply, Pi.smul_apply, ← add_assoc]
      module
    have hfirst : eLpNorm (Δ_[2 • h]^[j] (Δ_[h] g)) p μ ^ ρ ≤
        (2⁻¹ : ℝ≥0∞) ^ ρ * Y + (2⁻¹ : ℝ≥0∞) ^ ρ * (2 ^ j * X) := by
      rw [hsplit, fwdDiff_iter_add, fwdDiff_iter_const_smul, fwdDiff_iter_const_smul]
      refine (eLpNorm_add_rpow_min_le _ _).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul,
        ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
        ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, hhalf.1, hhalf.2]
      simp only [Y, Function.iterate_succ_apply]
      gcongr
      exact hsecond g j
    -- the difference of order `j + 2` from the induction hypothesis, against `ν (j + 1)`
    have hmono : eLpNorm (Δ_[h]^[j + 1] (Δ_[h] g)) p (ν j) ^ ρ ≤ X := by
      simp only [X, Function.iterate_succ_apply]
      exact ENNReal.rpow_le_rpow (eLpNorm_mono_measure _ (hν j.le_succ)) ENNReal.toReal_nonneg
    calc eLpNorm (Δ_[h]^[j + 1] g) p μ ^ ρ
        ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ j * eLpNorm (Δ_[2 • h]^[j] (Δ_[h] g)) p μ ^ ρ + 2 ^ j * X := by
          simpa only [Function.iterate_succ_apply] using
            (ih (Δ_[h] g)).trans (add_le_add_right (mul_le_mul_right hmono _) _)
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ j * ((2⁻¹ : ℝ≥0∞) ^ ρ * Y + (2⁻¹ : ℝ≥0∞) ^ ρ * (2 ^ j * X)) +
            2 ^ j * X := by
          gcongr
      _ = ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * Y +
            (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * 2 ^ j + 2 ^ j) * X := by
          ring
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * Y + 2 ^ (j + 1) * X := by
          gcongr
          calc ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * 2 ^ j + 2 ^ j ≤ 1 * 2 ^ j + 2 ^ j := by
                gcongr
                exact pow_le_one₀ bot_le ha
            _ = 2 ^ (j + 1) := by ring

/-- **The step bound for differences with few distinct shifts**: for a translation-invariant
measure,
`‖Δ_{m h}^r f‖_p ≤ (r (m - 1) + 1) ^ (1/p - 1)₊ m ^ r ‖Δ_h^r f‖_p`. The difference `Δ_{m h}^r f` is
a sum of `m ^ r` translates of `Δ_h^r f` with at most `r (m - 1) + 1` distinct shifts
(`TauCeti.fwdDiff_iter_nsmul_eq_sum`). For `1 ≤ p` the factor is `m ^ r`; for `p < 1`, `r ≥ 2`
and `m ≥ 2` it is smaller than the factor `m ^ (r / p)` of
`TauCeti.eLpNorm_fwdDiff_iter_nsmul_rpow_min_le`. -/
theorem eLpNorm_fwdDiff_iter_nsmul_le (f : G → F) (h : G) (m r : ℕ) :
    eLpNorm (Δ_[m • h]^[r] f) p μ ≤
      ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * m ^ r *
        eLpNorm (Δ_[h]^[r] f) p μ := by
  have hsum : Δ_[m • h]^[r] f =
      ∑ i : Fin r → Fin m, fun x ↦ Δ_[h]^[r] f (x + (∑ j, (i j : ℕ)) • h) := by
    ext x
    simp only [fwdDiff_iter_nsmul_eq_sum, Finset.sum_apply]
  rw [hsum]
  exact eLpNorm_sum_comp_add_sum_nsmul_le _ h m r

/-- Every nonnegative real dilation admits a positive integer majorant whose subdivision
factor is at most `r ^ e * (1 + a) ^ (r + e)` for positive order `r` and `e ≥ 0`. -/
theorem exists_nat_ge_and_rpow_mul_pow_le {r : ℕ} (hr : r ≠ 0) {e : ℝ} (he : 0 ≤ e)
    (a : ℝ≥0) :
    ∃ m : ℕ, m ≠ 0 ∧ (a : ℝ) ≤ m ∧
      ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ^ e * m ^ r ≤
        (r : ℝ≥0∞) ^ e * (1 + (a : ℝ≥0∞)) ^ ((r : ℝ) + e) := by
  refine ⟨⌊a⌋₊ + 1, Nat.succ_ne_zero _, by exact_mod_cast (Nat.lt_succ_floor a).le, ?_⟩
  have ha : (⌊a⌋₊ : ℝ≥0∞) ≤ a := by exact_mod_cast Nat.floor_le a.coe_nonneg
  have hr' : (1 : ℝ≥0∞) ≤ r := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hr)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  calc
    _ ≤ (r * (1 + (a : ℝ≥0∞))) ^ e * (1 + (a : ℝ≥0∞)) ^ r := by
      rw [mul_add, mul_one, add_comm (r : ℝ≥0∞), add_comm 1 (a : ℝ≥0∞)]
      gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ he, add_comm (r : ℝ),
        ENNReal.rpow_add _ _ (by positivity) (by simp), ENNReal.rpow_natCast, mul_assoc]

section MarchaudInduction

open Finset

/-- The weights of the norm terms in the induction behind Marchaud's inequality:
`∑_{j < N} a ^ (j k) a ^ ((N - j) (k + 1)) ≤ (1 - a)⁻¹ a ^ (N k)`. -/
private theorem sum_pow_mul_pow_sub_le (a : ℝ≥0∞) (k N : ℕ) :
    ∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1)) ≤ (1 - a)⁻¹ * a ^ (N * k) := by
  calc ∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1))
      = (∑ j ∈ range N, a ^ (N - j)) * a ^ (N * k) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hj).le
        rw [Nat.add_sub_cancel_left, ← pow_add, ← pow_add]
        ring
    _ ≤ (1 - a)⁻¹ * a ^ (N * k) := by
        gcongr
        exact (sum_le_sum_of_subset (range_subset_range.2 N.le_succ)).trans
          (ENNReal.sum_range_pow_sub_le_inv_one_sub a N)

/-- The weights of the modulus terms in the induction behind Marchaud's inequality: regrouping a
double sum by `m = i + j`,
`∑_{j < N} a ^ (j k) ∑_{i < N - j} a ^ (i (k + 1)) w(i + j) ≤ (1 - a)⁻¹ ∑_{m < N} a ^ (m k) w(m)`.
-/
private theorem sum_pow_mul_sum_pow_mul_le (a : ℝ≥0∞) (k N : ℕ) (w : ℕ → ℝ≥0∞) :
    ∑ j ∈ range N, a ^ (j * k) * ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j) ≤
      (1 - a)⁻¹ * ∑ m ∈ range N, a ^ (m * k) * w m := by
  simp_rw [mul_sum]
  rw [← sum_range_diag_flip N fun j i ↦ a ^ (j * k) * (a ^ (i * (k + 1)) * w (i + j))]
  refine sum_le_sum fun m _ ↦ ?_
  calc ∑ j ∈ range (m + 1), a ^ (j * k) * (a ^ ((m - j) * (k + 1)) * w (m - j + j))
      = (∑ j ∈ range (m + 1), a ^ (m - j)) * (a ^ (m * k) * w m) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
        rw [Nat.add_sub_cancel_left, add_comm l j]
        ring
    _ ≤ (1 - a)⁻¹ * (a ^ (m * k) * w m) := by
        gcongr
        exact ENNReal.sum_range_pow_sub_le_inv_one_sub a m

/-- The two weight bounds combined: with `g = (1 - a)⁻¹`,
`∑_{j < N} a ^ (j k) C (a ^ ((N - j) (k + 1)) F + ∑_{i < N - j} a ^ (i (k + 1)) w(i + j)) ≤
C (g a ^ (N k) F + g ∑_{m < N} a ^ (m k) w(m))`. -/
private theorem sum_pow_mul_mul_add_sum_le (a C F : ℝ≥0∞) (k N : ℕ) (w : ℕ → ℝ≥0∞) :
    ∑ j ∈ range N, a ^ (j * k) * (C * (a ^ ((N - j) * (k + 1)) * F +
        ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j))) ≤
      C * ((1 - a)⁻¹ * a ^ (N * k) * F + (1 - a)⁻¹ * ∑ m ∈ range N, a ^ (m * k) * w m) := by
  calc ∑ j ∈ range N, a ^ (j * k) * (C * (a ^ ((N - j) * (k + 1)) * F +
        ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j)))
      = C * ((∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1))) * F +
          ∑ j ∈ range N, a ^ (j * k) * ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j)) := by
        simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
        gcongr
        exacts [sum_pow_mul_pow_sub_le a k N, sum_pow_mul_sum_pow_mul_le a k N w]

/-- The constant in the induction behind Marchaud's inequality:
`B 2 ^ k (1 + C g) ≤ B 2 ^ r g C` for `k < r` and `C, g ≥ 1`. -/
private theorem mul_two_pow_mul_one_add_mul_le {k r : ℕ} (hkr : k < r) (B : ℝ≥0∞) {C g : ℝ≥0∞}
    (hC : 1 ≤ C) (hg : 1 ≤ g) : B * 2 ^ k * (1 + C * g) ≤ B * 2 ^ r * g * C := by
  calc B * 2 ^ k * (1 + C * g) ≤ B * 2 ^ k * (C * g + C * g) := by
        gcongr; exact one_le_mul hC hg
    _ = B * 2 ^ (k + 1) * g * C := by ring
    _ ≤ B * 2 ^ r * g * C := by gcongr; exacts [one_le_two, hkr]

/-- **The induction behind Marchaud's inequality**, for an abstract family `ω k t` of nonnegative
quantities indexed by an order `k` and a radius `t`, such as the `ρ`-th powers of the moduli of
smoothness of a fixed function. Let `B ≥ 1` and suppose that for every order `k < r` each `ω k t`
is bounded by
the quantities of order `k + 1` at the dyadic radii `2 ^ j t`, `j < N`, and a remainder `F`:
`ω k t ≤ B 2 ^ k (a ^ (N k) F + ∑_{j < N} a ^ (j k) ω (k + 1) (2 ^ j t))`, whenever
`2 ^ N t ≤ T`. Then for every `k < r`, with `g = (1 - a)⁻¹`,

`ω k t ≤ (B 2 ^ r g) ^ (r - k) (a ^ (N k) F + ∑_{m < N} a ^ (m k) ω r (2 ^ m t))`

whenever `2 ^ N t ≤ T`. The bound `T` on the largest radius lets the hypothesis hold only on a
bounded range of radii, as for the modulus of smoothness on an interval. -/
theorem le_mul_add_sum_of_le_mul_add_sum_succ {ω : ℕ → ℝ → ℝ≥0∞} {a B F : ℝ≥0∞} {r : ℕ}
    {T : ℝ} (hB : 1 ≤ B)
    (hsucc : ∀ k < r, ∀ (N : ℕ) (t : ℝ), 2 ^ N * t ≤ T →
      ω k t ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) * ω (k + 1) (2 ^ j * t)))
    {k : ℕ} (hkr : k < r) (N : ℕ) {t : ℝ} (hNt : 2 ^ N * t ≤ T) :
    ω k t ≤ (B * 2 ^ r * (1 - a)⁻¹) ^ (r - k) *
      (a ^ (N * k) * F + ∑ m ∈ range N, a ^ (m * k) * ω r (2 ^ m * t)) := by
  set g : ℝ≥0∞ := (1 - a)⁻¹
  have hg : 1 ≤ g := ENNReal.one_le_inv.2 tsub_le_self
  have hrg : 1 ≤ B * 2 ^ r * g := one_le_mul (one_le_mul hB (one_le_pow₀ one_le_two)) hg
  -- induction on the gap `d + 1 = r - k` between the orders
  suffices h : ∀ d k : ℕ, k + d + 1 = r → ∀ (N : ℕ) (t : ℝ), 2 ^ N * t ≤ T →
      ω k t ≤ (B * 2 ^ r * g) ^ (d + 1) *
        (a ^ (N * k) * F + ∑ m ∈ range N, a ^ (m * k) * ω r (2 ^ m * t)) by
    have h' := h (r - k - 1) k (by omega) N t hNt
    rwa [show r - k - 1 + 1 = r - k by omega] at h'
  intro d
  induction d with
  | zero =>
    rintro k rfl N t hNt
    refine (hsucc k (by omega) N t hNt).trans ?_
    gcongr ?_ * _
    calc B * 2 ^ k ≤ B * 2 ^ (k + 0 + 1) := by gcongr; exacts [one_le_two, by omega]
      _ ≤ (B * 2 ^ (k + 0 + 1) * g) ^ (0 + 1) := by
        rw [pow_one]
        exact le_mul_of_one_le_right bot_le hg
  | succ d ih =>
    rintro k hk N t hNt
    set C' := (B * 2 ^ r * g) ^ (d + 1)
    set W : ℕ → ℝ≥0∞ := fun m ↦ ω r (2 ^ m * t)
    set S := ∑ m ∈ range N, a ^ (m * k) * W m
    -- bound `ω k` by `ω (k + 1)`, then each `ω (k + 1)` by `ω r` through the induction hypothesis
    calc ω k t
        ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) * ω (k + 1) (2 ^ j * t)) :=
          hsucc k (by omega) N t hNt
      _ ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) *
            (C' * (a ^ ((N - j) * (k + 1)) * F +
              ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * W (i + j)))) := by
          gcongr with j hj
          have hj' : 2 ^ (N - j) * (2 ^ j * t) ≤ T := by
            rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_range.1 hj).le]
          simpa only [W, pow_add, mul_assoc] using ih (k + 1) (by omega) (N - j) (2 ^ j * t) hj'
      _ ≤ B * 2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) := by
          gcongr
          exact sum_pow_mul_mul_add_sum_le a C' F k N W
      _ ≤ B * 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) := by
          rw [show B * 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) =
            B * 2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) +
              B * 2 ^ k * S by ring]
          exact le_self_add
      _ ≤ (B * 2 ^ r * g) ^ (d + 1 + 1) * (a ^ (N * k) * F + S) := by
          rw [pow_succ' _ (d + 1)]
          gcongr ?_ * _
          exact mul_two_pow_mul_one_add_mul_le (by omega) B (one_le_pow₀ hrg) hg

end MarchaudInduction

end TauCeti

namespace MeasureTheory.Measure

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [NormedAddCommGroup F]
  (μ : Measure G) (p : ℝ≥0∞) (r : ℕ) (f : G → F) {t : ℝ}

/-- The **modulus of smoothness** `ω_r(f, t)_p = sup_{‖h‖ ≤ t} ‖Δ_h^r f‖_p` of order `r` of a
function `f` on a normed additive group with a measure `μ`, where `Δ_h^r f` is the iterated
forward difference
`Δ_h^r f = ∑_{k=0}^r (-1)^(r-k) C(r, k) f(· + k h)`. It takes values in `ℝ≥0∞`. -/
def modulusOfSmoothness (t : ℝ) : ℝ≥0∞ :=
  ⨆ (h : G) (_ : ‖h‖ ≤ t), eLpNorm (Δ_[h]^[r] f) p μ

/-- The modulus of smoothness is the supremum of `‖Δ_h^r f‖_p` over the steps `h` of norm at most
`t`. -/
theorem modulusOfSmoothness_def (t : ℝ) :
    μ.modulusOfSmoothness p r f t = ⨆ (h : G) (_ : ‖h‖ ≤ t), eLpNorm (Δ_[h]^[r] f) p μ :=
  (rfl)

variable {μ p r f}

/-- Each difference with a step of norm at most `t` is bounded by the modulus at `t`. -/
theorem eLpNorm_fwdDiff_iter_le_modulusOfSmoothness {h : G} (hh : ‖h‖ ≤ t) :
    eLpNorm (Δ_[h]^[r] f) p μ ≤ μ.modulusOfSmoothness p r f t :=
  le_iSup₂ (f := fun h (_ : ‖h‖ ≤ t) ↦ eLpNorm (Δ_[h]^[r] f) p μ) h hh

/-- Each difference with a step of norm at most `t`, measured on any set `s`, is bounded by the
modulus at `t`. -/
theorem eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness {h : G} (hh : ‖h‖ ≤ t) (s : Set G) :
    eLpNorm (Δ_[h]^[r] f) p (μ.restrict s) ≤ μ.modulusOfSmoothness p r f t :=
  (eLpNorm_mono_measure _ restrict_le_self).trans (eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh)

/-- The modulus at `t` is at most `c` exactly when every difference with a step of norm at most
`t` is. -/
theorem modulusOfSmoothness_le_iff {c : ℝ≥0∞} :
    μ.modulusOfSmoothness p r f t ≤ c ↔ ∀ h : G, ‖h‖ ≤ t → eLpNorm (Δ_[h]^[r] f) p μ ≤ c :=
  iSup₂_le_iff

/-- For `0 < s`, the `s`-th power of the modulus at `t` is at most `c` exactly when the `s`-th
power of every difference with a step of norm at most `t` is. -/
theorem modulusOfSmoothness_rpow_le_iff {s : ℝ} (hs : 0 < s) {c : ℝ≥0∞} :
    μ.modulusOfSmoothness p r f t ^ s ≤ c ↔
      ∀ h : G, ‖h‖ ≤ t → eLpNorm (Δ_[h]^[r] f) p μ ^ s ≤ c := by
  simp only [modulusOfSmoothness, ENNReal.iSup_rpow_of_pos hs, iSup₂_le_iff]

/-- The modulus of positive order vanishes for `t ≤ 0`: every admissible step is `0`. -/
theorem modulusOfSmoothness_of_nonpos (hr : r ≠ 0) (ht : t ≤ 0) :
    μ.modulusOfSmoothness p r f t = 0 := by
  refine le_antisymm (modulusOfSmoothness_le_iff.2 fun h hh ↦ ?_) bot_le
  obtain rfl : h = 0 := norm_le_zero_iff.1 (hh.trans ht)
  rw [TauCeti.fwdDiff_iter_zero_step f hr, eLpNorm_zero]

/-- The modulus of order `0` at `t ≥ 0` is the `Lᵖ` seminorm of `f`. -/
@[simp]
theorem modulusOfSmoothness_order_zero (ht : 0 ≤ t) :
    μ.modulusOfSmoothness p 0 f t = eLpNorm f p μ :=
  le_antisymm (modulusOfSmoothness_le_iff.2 fun _ _ ↦ le_rfl)
    (eLpNorm_fwdDiff_iter_le_modulusOfSmoothness (r := 0) (h := (0 : G)) (by simpa using ht))

/-- The modulus of smoothness is monotone in `t`. -/
theorem modulusOfSmoothness_mono : Monotone (μ.modulusOfSmoothness p r f) :=
  fun _ _ hst ↦ modulusOfSmoothness_le_iff.2 fun _ hh ↦
    eLpNorm_fwdDiff_iter_le_modulusOfSmoothness (hh.trans hst)

variable (f) in
/-- **`ρ`-subadditivity of the modulus**, `ρ = min 1 p`:
`ω_r(f + g, t)_p ^ ρ ≤ ω_r(f, t)_p ^ ρ + ω_r(g, t)_p ^ ρ`. -/
theorem modulusOfSmoothness_add_rpow_min_le (g : G → F) (t : ℝ) :
    μ.modulusOfSmoothness p r (f + g) t ^ (min 1 p).toReal ≤
      μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal +
        μ.modulusOfSmoothness p r g t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  rw [fwdDiff_iter_add]
  refine (TauCeti.eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ?_) <;>
    gcongr <;> exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh

variable (f) in
/-- **Homogeneity of the modulus**: `ω_r(c • f, t)_p = ‖c‖ ω_r(f, t)_p`. -/
@[simp]
theorem modulusOfSmoothness_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (c : 𝕜) (t : ℝ) :
    μ.modulusOfSmoothness p r (c • f) t = ‖c‖ₑ * μ.modulusOfSmoothness p r f t := by
  simp only [modulusOfSmoothness, fwdDiff_iter_const_smul, eLpNorm_const_smul, ENNReal.mul_iSup]

variable (f) in
/-- The modulus of smoothness of `-f` is that of `f`. -/
@[simp]
theorem modulusOfSmoothness_neg (t : ℝ) :
    μ.modulusOfSmoothness p r (-f) t = μ.modulusOfSmoothness p r f t := by
  have hneg (h : G) : Δ_[h]^[r] (-f) = -Δ_[h]^[r] f := by
    simpa using fwdDiff_iter_const_smul h (-1 : ℤ) f r
  simp only [modulusOfSmoothness, hneg, eLpNorm_neg]

section Invariant

variable [MeasurableAdd G] [μ.IsAddRightInvariant]

variable (f) in
/-- **Raising the order of the modulus** by `k` multiplies its `ρ`-th power, `ρ = min 1 p`, by at
most `2 ^ k`: `ω_{r+k}(f, t)_p ^ ρ ≤ 2 ^ k ω_r(f, t)_p ^ ρ`, for a translation-invariant
measure. -/
theorem modulusOfSmoothness_order_add_rpow_min_le (r k : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p (r + k) f t ^ (min 1 p).toReal ≤
      2 ^ k * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  rw [add_comm r k, Function.iterate_add_apply]
  refine (TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le _ h k).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh

variable (f) in
/-- **The modulus is bounded by the function**: `ω_r(f, t)_p ^ ρ ≤ 2 ^ r ‖f‖_p ^ ρ`,
`ρ = min 1 p`, for a translation-invariant measure. -/
theorem modulusOfSmoothness_rpow_min_le_two_pow_mul (r : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal ≤
      2 ^ r * eLpNorm f p μ ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  exact (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h _ ↦
    TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le f h r

variable (f) in
/-- **Raising the order of the modulus** by `k` costs at most a factor `2 ^ (k / ρ)`,
`ρ = min 1 p`: `ω_{r+k}(f, t)_p ≤ 2 ^ (k / ρ) ω_r(f, t)_p`, for a translation-invariant
measure. For `p = 0` the factor `(2 ^ k) ^ ρ⁻¹` is `1`. -/
theorem modulusOfSmoothness_order_add_le (r k : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p (r + k) f t ≤
      (2 ^ k) ^ (min 1 p).toReal⁻¹ * μ.modulusOfSmoothness p r f t := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    refine modulusOfSmoothness_le_iff.2 fun h hh ↦ ?_
    by_cases hm : AEStronglyMeasurable (Δ_[h]^[r] f) μ
    · rw [add_comm r k, Function.iterate_add_apply, eLpNorm_exponent_zero (hm.fwdDiff_iter h k)]
      exact bot_le
    · exact (eLpNorm_of_not_aestronglyMeasurable hm).symm.trans_le
        (eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh) |>.trans' le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (modulusOfSmoothness_order_add_rpow_min_le f r k t)

variable (f) in
/-- **The modulus is bounded by the function**: `ω_r(f, t)_p ≤ 2 ^ (r / ρ) ‖f‖_p`,
`ρ = min 1 p`, for a translation-invariant measure. For `p = 0` the factor `(2 ^ r) ^ ρ⁻¹` is
`1`. -/
theorem modulusOfSmoothness_le_two_pow_rpow_inv_mul (r : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ≤ (2 ^ r) ^ (min 1 p).toReal⁻¹ * eLpNorm f p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    by_cases hm : AEStronglyMeasurable f μ
    · exact ((modulusOfSmoothness_le_iff (c := 0)).2 fun h _ ↦
        (eLpNorm_exponent_zero (hm.fwdDiff_iter h r)).le).trans bot_le
    · rw [eLpNorm_of_not_aestronglyMeasurable hm]
      exact le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (modulusOfSmoothness_rpow_min_le_two_pow_mul f r t)

/-- The modulus of smoothness of a function with finite `Lᵖ` seminorm is finite, for a
translation-invariant measure. -/
theorem modulusOfSmoothness_ne_top (hf : eLpNorm f p μ ≠ ⊤) (r : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf)
    (modulusOfSmoothness_le_two_pow_rpow_inv_mul f r t)

variable (f) in
/-- **The dilation bound** `ω_r(f, m t)_p ^ ρ ≤ m ^ r ω_r(f, t)_p ^ ρ`, `ρ = min 1 p`, for `p ≠ 0`,
a translation-invariant measure and `m ∈ ℕ`, provided every step of norm at most `m t` is `m`
times a step of norm at most `t`. On a real normed space and on the torus this always holds
(`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le`,
`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_unitAddTorus`). -/
theorem modulusOfSmoothness_mul_rpow_min_le_of_exists_nsmul_eq (hp : p ≠ 0) (r m : ℕ) (t : ℝ)
    (hdiv : ∀ h : G, ‖h‖ ≤ m * t → ∃ h' : G, ‖h'‖ ≤ t ∧ m • h' = h) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal := by
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  obtain ⟨h', hh', rfl⟩ := hdiv h hh
  refine (TauCeti.eLpNorm_fwdDiff_iter_nsmul_rpow_min_le hp f h' m r).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh'

omit [MeasurableSpace G] [MeasurableAdd G] in
/-- If every `h` is `m` times an element of norm at most `‖h‖ / m`, `m ≠ 0`, then every step of
norm at most `m t` is `m` times a step of norm at most `t`. -/
private theorem exists_nsmul_eq_of_norm_le_mul {m : ℕ} (hm : m ≠ 0) {t : ℝ}
    (hdiv : ∀ h : G, ∃ h' : G, m • h' = h ∧ ‖h'‖ ≤ ‖h‖ / m) {h : G} (hh : ‖h‖ ≤ m * t) :
    ∃ h' : G, ‖h'‖ ≤ t ∧ m • h' = h := by
  obtain ⟨h', rfl, hh'⟩ := hdiv h
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  exact ⟨h', hh'.trans ((div_le_iff₀ hm').2 (by rwa [mul_comm])), rfl⟩

variable (f) in
/-- **The dilation bound** `ω_r(f, m t)_p ^ ρ ≤ m ^ r ω_r(f, t)_p ^ ρ`, `ρ = min 1 p`, for `m ≠ 0`
and a translation-invariant measure, provided every `h` is `m` times an element of norm at most
`‖h‖ / m`. This holds on a real normed space
(`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le`) and on the torus
(`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_unitAddTorus`). -/
theorem modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq (r : ℕ) {m : ℕ}
    (hm : m ≠ 0) (t : ℝ) (hdiv : ∀ h : G, ∃ h' : G, m • h' = h ∧ ‖h'‖ ≤ ‖h‖ / m) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm) : (1 : ℝ≥0∞) ≤ m)
  exact modulusOfSmoothness_mul_rpow_min_le_of_exists_nsmul_eq f hp r m t fun _ ↦
    exists_nsmul_eq_of_norm_le_mul hm hdiv

variable (f) in
/-- **The dilation bound on a real normed space**: `ω_r(f, m t)_p ^ ρ ≤ m ^ r ω_r(f, t)_p ^ ρ`,
`ρ = min 1 p`, for `m ≠ 0` and a translation-invariant measure. -/
theorem modulusOfSmoothness_mul_rpow_min_le [NormedSpace ℝ G] (r : ℕ) {m : ℕ} (hm : m ≠ 0)
    (t : ℝ) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal :=
  modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq f r hm t fun h ↦
    (TauCeti.exists_nsmul_eq_and_norm_eq_div h hm).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

variable (f) in
/-- **The dilation bound for integer factors**
`ω_r(f, m t)_p ≤ (r (m - 1) + 1) ^ (1/p - 1)₊ m ^ r ω_r(f, t)_p`, for a translation-invariant
measure and `m ∈ ℕ`, provided every step of norm at most `m t` is `m` times
a step of norm at most `t`. For `1 ≤ p` the factor is `m ^ r`. -/
theorem modulusOfSmoothness_mul_le_of_exists_nsmul_eq (r m : ℕ) (t : ℝ)
    (hdiv : ∀ h : G, ‖h‖ ≤ m * t → ∃ h' : G, ‖h'‖ ≤ t ∧ m • h' = h) :
    μ.modulusOfSmoothness p r f (m * t) ≤
      ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * m ^ r *
        μ.modulusOfSmoothness p r f t := by
  refine modulusOfSmoothness_le_iff.2 fun h hh ↦ ?_
  obtain ⟨h', hh', rfl⟩ := hdiv h hh
  refine (TauCeti.eLpNorm_fwdDiff_iter_nsmul_le f h' m r).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh'

variable (f) in
/-- **The dilation bound**
`ω_r(f, a t)_p ≤ r ^ (1/p - 1)₊ (1 + a) ^ (r + (1/p - 1)₊) ω_r(f, t)_p` for every real `a ≥ 0`,
order `r ≠ 0` and translation-invariant measure, provided every `h` is `n` times an element
of norm at most `‖h‖ / n`, for each `n ≠ 0`. For `1 ≤ p` it reads
`ω_r(f, a t)_p ≤ (1 + a) ^ r ω_r(f, t)_p`. The hypothesis holds on a real normed space
(`MeasureTheory.Measure.modulusOfSmoothness_mul_le`) and on the torus
(`MeasureTheory.Measure.modulusOfSmoothness_mul_le_unitAddTorus`). -/
theorem modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq {r : ℕ} (hr : r ≠ 0)
    (a : ℝ≥0) (t : ℝ) (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ h : G, ∃ h' : G, n • h' = h ∧ ‖h'‖ ≤ ‖h‖ / n) :
    μ.modulusOfSmoothness p r f (a * t) ≤
      (r : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * (1 + (a : ℝ≥0∞)) ^ ((r : ℝ) + (p⁻¹ - 1).toReal) *
        μ.modulusOfSmoothness p r f t := by
  rcases le_total t 0 with ht | ht
  · rw [modulusOfSmoothness_of_nonpos hr (mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg ht)]
    exact bot_le
  obtain ⟨m, hm, ham, hbound⟩ :=
    TauCeti.exists_nat_ge_and_rpow_mul_pow_le hr (ENNReal.toReal_nonneg (a := p⁻¹ - 1)) a
  refine (modulusOfSmoothness_mono (mul_le_mul_of_nonneg_right ham ht)).trans ?_
  refine (modulusOfSmoothness_mul_le_of_exists_nsmul_eq f r m t fun _ ↦
    exists_nsmul_eq_of_norm_le_mul hm (hdiv m hm)).trans ?_
  exact mul_le_mul_left hbound _

variable (f) in
/-- **The dilation bound on a real normed space**
`ω_r(f, a t)_p ≤ r ^ (1/p - 1)₊ (1 + a) ^ (r + (1/p - 1)₊) ω_r(f, t)_p` for every real `a ≥ 0`,
order `r ≠ 0` and translation-invariant measure. -/
theorem modulusOfSmoothness_mul_le [NormedSpace ℝ G] {r : ℕ} (hr : r ≠ 0) (a : ℝ≥0) (t : ℝ) :
    μ.modulusOfSmoothness p r f (a * t) ≤
      (r : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * (1 + (a : ℝ≥0∞)) ^ ((r : ℝ) + (p⁻¹ - 1).toReal) *
        μ.modulusOfSmoothness p r f t :=
  modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq f hr a t fun _ hn h ↦
    (TauCeti.exists_nsmul_eq_and_norm_eq_div h hn).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

/-- **The modulus tends to zero**: for `p < ∞`, `f ∈ Lᵖ` and an order `r ≠ 0`,
`ω_r(f, t)_p → 0` as `t → 0`, for a translation-invariant, locally finite measure on a Borel space
that is inner regular for compact sets on sets of finite measure. These hypotheses give the
continuity of translation in `Lᵖ`. -/
theorem tendsto_modulusOfSmoothness_zero [BorelSpace G] [μ.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) (hr : r ≠ 0) (hf : MemLp f p μ) :
    Tendsto (μ.modulusOfSmoothness p r f) (𝓝 0) (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr fun t ↦ (le_antisymm
      (modulusOfSmoothness_le_iff.2 fun h _ ↦ ?_) bot_le).symm
    exact (eLpNorm_exponent_zero (hf.aestronglyMeasurable.fwdDiff_iter h r)).le
  have hρ := ENNReal.toReal_min_one_pos hp0
  -- The modulus of order one tends to zero by the continuity of translation in `Lᵖ`.
  have hone : Tendsto (μ.modulusOfSmoothness p 1 f) (𝓝 0) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (ENNReal.tendsto_nhds_zero.1 (hf.tendsto_eLpNorm_comp_add_sub hp) ε hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    refine modulusOfSmoothness_le_iff.2 fun h hh ↦ hball ?_
    rw [dist_zero_right]
    exact hh.trans_lt ((le_abs_self t).trans_lt (by simpa using ht))
  -- Higher orders are controlled by the first: `ω_r ^ ρ ≤ 2 ^ (r - 1) ω_1 ^ ρ`.
  have hpow : Tendsto (fun t ↦ μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal) (𝓝 0) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ 2 ^ (r - 1) * μ.modulusOfSmoothness p 1 f t ^ (min 1 p).toReal)
        (𝓝 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := 2 ^ (r - 1)) (hone.ennrpow_const (min 1 p).toReal)
        (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      rwa [ENNReal.zero_rpow_of_pos hρ, mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun t ↦ ?_
    have hr1 : 1 + (r - 1) = r := by omega
    simpa only [hr1] using modulusOfSmoothness_order_add_rpow_min_le f 1 (r - 1) t
  simpa [ENNReal.rpow_rpow_inv hρ.ne', ENNReal.zero_rpow_of_pos (inv_pos.2 hρ)] using
    hpow.ennrpow_const (min 1 p).toReal⁻¹

end Invariant

section Torus

variable {ι : Type*} [Fintype ι] {μ : Measure (UnitAddTorus ι)} [μ.IsAddRightInvariant]

variable (f : UnitAddTorus ι → F)

/-- **The dilation bound on the torus** `ω_r(f, m t)_p ^ ρ ≤ m ^ r ω_r(f, t)_p ^ ρ`,
`ρ = min 1 p`, for `m ≠ 0` and a translation-invariant measure on `(ℝ / ℤ)^ι`. -/
theorem modulusOfSmoothness_mul_rpow_min_le_unitAddTorus (r : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal :=
  modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq f r hm t fun h ↦
    (h.exists_nsmul_eq_and_norm_eq_div hm).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

/-- **The dilation bound on the torus**
`ω_r(f, a t)_p ≤ r ^ (1/p - 1)₊ (1 + a) ^ (r + (1/p - 1)₊) ω_r(f, t)_p` for every real `a ≥ 0`,
order `r ≠ 0` and translation-invariant measure on `(ℝ / ℤ)^ι`. -/
theorem modulusOfSmoothness_mul_le_unitAddTorus {r : ℕ} (hr : r ≠ 0) (a : ℝ≥0) (t : ℝ) :
    μ.modulusOfSmoothness p r f (a * t) ≤
      (r : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * (1 + (a : ℝ≥0∞)) ^ ((r : ℝ) + (p⁻¹ - 1).toReal) *
        μ.modulusOfSmoothness p r f t :=
  modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq f hr a t fun _ hn h ↦
    (h.exists_nsmul_eq_and_norm_eq_div hn).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

end Torus

end MeasureTheory.Measure
