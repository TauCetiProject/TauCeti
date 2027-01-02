/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb
import TauCeti.Topology.ContinuousOn.CompactDomination

/-!
# A uniform strict power mean inequality

For `1 ≤ q` and nonnegative `s`, `t`, the power mean inequality
`(s + t) ^ q ≤ 2 ^ (q - 1) * (s ^ q + t ^ q)` is `NNReal.rpow_add_le_mul_rpow_add_rpow`. So
`u ^ q ≤ 2 ^ (q - 1) * (s ^ q + t ^ q)` for every `0 ≤ u ≤ s + t`. For `1 < q` this inequality
for `u ^ q` is strict unless `s = t` and `u = s + t`: if `s ≠ t`, by strict convexity of
`t ↦ t ^ q`, and if `u < s + t`, because `t ↦ t ^ q` is strictly increasing.

The improvement is uniform once `u` is bounded away from `2 * s`: for each `0 < δ` there is
`κ > 0` with `u ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (s ^ q + t ^ q)` whenever `0 ≤ s`, `0 ≤ t`,
`0 ≤ u ≤ s + t` and `u ≤ (2 - δ) * s`. Since `(2 - δ) * s ≤ s` for `δ ≥ 1`, it is enough to treat
`0 < δ ≤ 1`. The right-hand side is symmetric in `s` and `t`, and the cutoff is not, but it
survives passing to the larger scale: if `s ≤ t`, then `u ≤ (2 - δ) * s ≤ (2 - δ) * t` because
`2 - δ ≥ 0`. So it is enough to treat `t ≤ s`. If `s = 0`, then `t = u = 0` and both sides vanish.
Otherwise, rescaling to `s = 1`, the strict inequality holds at `u = min (1 + r) (2 - δ)` for every
ratio `r = t / s ∈ [0, 1]`: by strict convexity when `r < 1`, and because `2 - δ < 2` when
`r = 1`. Compactness of `[0, 1]` makes the gap a uniform fraction of the right-hand side. This is
the scalar step of `TauCeti.exists_forall_norm_add_rpow_le`: in a uniformly convex space, the
power mean inequality for `‖a + b‖ ^ q` improves by a uniform factor below `1` when `a` and `b`
are separated relative to their size, `η (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a - b‖ ^ q` with `η > 0`. Without
such a relative separation there is no uniform improvement.

## Main results

* `Real.rpow_add_le_mul_rpow_add_rpow`: the power mean inequality
  `(s + t) ^ q ≤ 2 ^ (q - 1) * (s ^ q + t ^ q)` for `1 ≤ q`, `0 ≤ s` and `0 ≤ t`, in `ℝ`.
* `Real.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow`: the bound
  `(s + t) ^ q ≤ 2 ^ (max q 1 - 1) * (s ^ q + t ^ q)`, valid for every `0 ≤ q`.
* `Real.rpow_add_rpow_le_mul_rpow_add`: for `0 ≤ q ≤ 1` the reverse power mean inequality
  `s ^ q + t ^ q ≤ 2 ^ (1 - q) * (s + t) ^ q`.
* `Real.rpow_le_mul_rpow_add_rpow_of_le_add`: hence
  `u ^ q ≤ 2 ^ (q - 1) * (a ^ q * x ^ q + b ^ q * y ^ q)` whenever `0 ≤ u ≤ a x + b y`, for
  nonnegative `a`, `b`, `x` and `y`.
* `Real.rpow_lt_mul_rpow_add_rpow_of_le_add_of_ne_or_lt_add`:
  `u ^ q < 2 ^ (q - 1) * (s ^ q + t ^ q)` for `1 < q`, `0 ≤ s`, `0 ≤ t` and `0 ≤ u ≤ s + t`, when
  `s ≠ t` or `u < s + t`.
* `Real.exists_rpow_le_of_le_add_of_le_two_sub_mul`: for `1 < q` and `0 < δ` there is `κ > 0`
  with `u ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (s ^ q + t ^ q)` whenever `0 ≤ s`, `0 ≤ t`,
  `0 ≤ u ≤ s + t` and `u ≤ (2 - δ) * s`.
* `Real.sum_rpow_sum_filter_le`: `∑ i, (∑ j ~ i, x j) ^ p ≤ M ^ (p - 1) * N * ∑ j, x j ^ p` for
  `1 ≤ p` and `x ≥ 0`, for a relation `~` under which each `i` has at most `M` related `j` and
  each `j` at most `N` related `i`.
* `Real.le_mul_sum_rpow_rpow_of_le_sum_mul`: for Hölder conjugates `r` and `q`, the bounds
  `S ≤ ∑ a i b i` and `∑ b i ^ r ≤ c S ^ (r - 1)` give `S ≤ c (∑ a i ^ q) ^ (r - 1)`, by Hölder's
  inequality and absorbing the resulting power of `S`.
* `ENNReal.le_two_rpow_mul_add_of_rpow_le`: for `0 < ρ ≤ 1`, the `ρ`-triangle inequality
  `c ^ ρ ≤ a ^ ρ + b ^ ρ` in `ℝ≥0∞` gives `c ≤ 2 ^ (ρ⁻¹ - 1) * (a + b)`, by the power mean
  inequality `ENNReal.rpow_add_le_mul_rpow_add_rpow` with the exponent `ρ⁻¹ ≥ 1`.
* `ENNReal.add_sq_le`: the square of a sum in `ℝ≥0∞` is at most twice the sum of the squares.
-/

public section

namespace Real

/-- **The power mean inequality for two reals.** For `1 ≤ q`, `0 ≤ s` and `0 ≤ t`,
`(s + t) ^ q ≤ 2 ^ (q - 1) * (s ^ q + t ^ q)`. This is `NNReal.rpow_add_le_mul_rpow_add_rpow`
in `ℝ`. -/
theorem rpow_add_le_mul_rpow_add_rpow {q s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 1 ≤ q) :
    (s + t) ^ q ≤ 2 ^ (q - 1) * (s ^ q + t ^ q) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨s, hs⟩ ⟨t, ht⟩ hq

/-- **The power mean inequality for every nonnegative exponent.** For `0 ≤ q`, `0 ≤ s` and
`0 ≤ t`, `(s + t) ^ q ≤ 2 ^ (max q 1 - 1) * (s ^ q + t ^ q)`. For `1 ≤ q` this is
`Real.rpow_add_le_mul_rpow_add_rpow`, and for `q ≤ 1` the constant is `1` and this is
Mathlib's `Real.rpow_add_le_add_rpow`. This is the real form of
`ENNReal.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow`. -/
theorem rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow {q s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hq : 0 ≤ q) : (s + t) ^ q ≤ 2 ^ (max q 1 - 1) * (s ^ q + t ^ q) := by
  rcases le_total 1 q with h | h
  · rw [max_eq_left h]
    exact rpow_add_le_mul_rpow_add_rpow hs ht h
  · rw [max_eq_right h, sub_self, rpow_zero, one_mul]
    exact rpow_add_le_add_rpow hs ht hq h

/-- **The power mean inequality for an exponent at most one.** For `0 ≤ q ≤ 1`, `0 ≤ s` and `0 ≤ t`,
`s ^ q + t ^ q ≤ 2 ^ (1 - q) * (s + t) ^ q`, with equality for `s = t`. This is the concavity of
`t ↦ t ^ q` at the midpoint, and complements Mathlib's `Real.rpow_add_le_add_rpow`. -/
theorem rpow_add_rpow_le_mul_rpow_add {q s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) : s ^ q + t ^ q ≤ 2 ^ (1 - q) * (s + t) ^ q := by
  have h := (concaveOn_rpow hq hq1).2 (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [← mul_add, ← mul_add, mul_rpow (by norm_num) (add_nonneg hs ht),
    div_rpow zero_le_one zero_le_two, one_rpow] at h
  rw [rpow_sub two_pos, rpow_one, div_mul_eq_mul_div, mul_div_assoc]
  linarith [h, one_div_mul_eq_div (2 ^ q : ℝ) ((s + t) ^ q)]

/-- **The power mean inequality below a weighted sum.** For `1 ≤ q`, nonnegative `a`, `b`, `x`
and `y`, and `0 ≤ u ≤ a x + b y`, `u ^ q ≤ 2 ^ (q - 1) * (a ^ q * x ^ q + b ^ q * y ^ q)`. -/
theorem rpow_le_mul_rpow_add_rpow_of_le_add {q u a b x y : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : u ≤ a * x + b * y) :
    u ^ q ≤ 2 ^ (q - 1) * (a ^ q * x ^ q + b ^ q * y ^ q) := by
  rw [← mul_rpow ha hx, ← mul_rpow hb hy]
  exact (rpow_le_rpow hu h (zero_le_one.trans hq)).trans
    (rpow_add_le_mul_rpow_add_rpow (mul_nonneg ha hx) (mul_nonneg hb hy) hq)

/-- **A strict power mean inequality.** For `1 < q`, `0 ≤ s`, `0 ≤ t` and `0 ≤ u ≤ s + t`,
`u ^ q < 2 ^ (q - 1) * (s ^ q + t ^ q)` unless `s = t` and `u = s + t`. -/
theorem rpow_lt_mul_rpow_add_rpow_of_le_add_of_ne_or_lt_add (u : ℝ) {q s t : ℝ} (hq : 1 < q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hus : u ≤ s + t) (hne : s ≠ t ∨ u < s + t) :
    u ^ q < 2 ^ (q - 1) * (s ^ q + t ^ q) := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_ne s t with rfl | hst
  · -- Equal inputs: then `u < s + s`, and the power mean inequality finishes.
    calc u ^ q < (s + s) ^ q := rpow_lt_rpow hu (hne.resolve_left fun h ↦ h rfl) hq0
      _ ≤ 2 ^ (q - 1) * (s ^ q + s ^ q) := rpow_add_le_mul_rpow_add_rpow hs hs hq.le
  · -- Distinct inputs: strict convexity at the midpoint `(s + t) / 2`.
    have hstrict := (strictConvexOn_rpow hq).2 (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht) hst
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    calc u ^ q ≤ (s + t) ^ q := rpow_le_rpow hu hus hq0.le
      _ = 2 ^ q * (1 / 2 * s + 1 / 2 * t) ^ q := by
        rw [← mul_rpow zero_le_two (by positivity)]
        ring_nf
      _ < 2 ^ q * (1 / 2 * s ^ q + 1 / 2 * t ^ q) := by gcongr
      _ = 2 ^ (q - 1) * (s ^ q + t ^ q) := by
        rw [rpow_sub_one two_ne_zero]
        ring

/-- The normalized gap behind `Real.exists_rpow_le_of_le_add_of_le_two_sub_mul`: for `1 < q` and
`0 < δ ≤ 2`, at `s = 1` and `t = r ∈ [0, 1]`, the `q`-th power of the largest admissible
`u = min (1 + r) (2 - δ)` is a uniform fraction below the power mean bound. -/
private theorem exists_min_rpow_le_one_sub_mul {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (hδ2 : δ ≤ 2) :
    ∃ κ, 0 < κ ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1,
      min (1 + r) (2 - δ) ^ q ≤ (1 - κ) * (2 ^ (q - 1) * (1 + r ^ q)) := by
  have hq0 : 0 < q := by linarith
  set f : ℝ → ℝ := fun r ↦ 2 ^ (q - 1) * (1 + r ^ q)
  set m : ℝ → ℝ := fun r ↦ min (1 + r) (2 - δ)
  -- Pointwise the bound `f r` strictly exceeds `m r ^ q`, so the gap is positive.
  have hgap (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : m r ^ q < f r := by
    have hne : (1 : ℝ) ≠ r ∨ m r < 1 + r :=
      (ne_or_eq 1 r).imp_right fun h ↦ (min_le_right _ _).trans_lt (by linarith)
    have h := (m r).rpow_lt_mul_rpow_add_rpow_of_le_add_of_ne_or_lt_add hq zero_le_one hr.1
      (le_min (by linarith [hr.1]) (by linarith)) (min_le_left _ _) hne
    rwa [one_rpow] at h
  have := continuous_rpow_const hq0.le
  have hfc : Continuous f := by fun_prop
  have hmc : Continuous fun r ↦ m r ^ q := by fun_prop
  -- On the compact `[0, 1]`, `f` is dominated by a multiple `A` of the gap.
  obtain ⟨A, hA, hAf⟩ := isCompact_Icc.exists_pos_forall_lt_mul hfc.continuousOn
    (hfc.sub hmc).continuousOn (fun r hr ↦ (sub_pos.2 (hgap r hr)).le)
    (fun r hr h0 ↦ absurd h0 (sub_pos.2 (hgap r hr)).ne')
  refine ⟨A⁻¹, inv_pos.2 hA, fun r hr ↦ ?_⟩
  have h : A⁻¹ * f r < f r - m r ^ q := by
    rw [inv_mul_lt_iff₀ hA]
    exact hAf r hr
  have h' : m r ^ q ≤ (1 - A⁻¹) * f r := by linarith
  simpa only [m, f] using h'

/-- **A uniform strict power mean inequality.** For `1 < q` and `0 < δ` there is `κ > 0`
such that `u ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (s ^ q + t ^ q)` whenever `0 ≤ s`, `0 ≤ t` and
`0 ≤ u ≤ min (s + t) ((2 - δ) * s)`. This is the scalar part of
`TauCeti.exists_forall_norm_add_rpow_le`. -/
theorem exists_rpow_le_of_le_add_of_le_two_sub_mul {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    ∃ κ, 0 < κ ∧ ∀ s t u : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → u ≤ s + t → u ≤ (2 - δ) * s →
      u ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (s ^ q + t ^ q) := by
  -- For `δ > 1` the bound `u ≤ (2 - δ) * s` implies the case `δ = 1`.
  wlog hδ1 : δ ≤ 1 generalizing δ
  · obtain ⟨κ, hκ, h⟩ := this one_pos le_rfl
    refine ⟨κ, hκ, fun s t u hs ht hu hus hu2 ↦ h s t u hs ht hu hus ?_⟩
    nlinarith [not_le.1 hδ1]
  have hq0 : 0 < q := by linarith
  obtain ⟨κ, hκ, hgap⟩ := exists_min_rpow_le_one_sub_mul hq hδ (by linarith)
  refine ⟨κ, hκ, fun s t u hs ht hu hus hu2 ↦ ?_⟩
  -- The bound is symmetric in `s` and `t`, and `u ≤ (2 - δ) * s` persists when `s` grows.
  wlog hts : t ≤ s generalizing s t
  · have hst := (not_le.1 hts).le
    have h := this t s ht hs (by linarith)
      (hu2.trans (mul_le_mul_of_nonneg_left hst (by linarith))) hst
    rwa [add_comm (t ^ q)] at h
  rcases hs.eq_or_lt with rfl | hs
  · obtain rfl : t = 0 := le_antisymm hts ht
    obtain rfl : u = 0 := le_antisymm (by simpa using hus) hu
    simp [zero_rpow hq0.ne']
  -- Rescale to `s = 1` with ratio `r = t / s ∈ [0, 1]`.
  set r := t / s with hr_def
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht hs.le, div_le_one_of_le₀ hts hs.le⟩
  have hv : u / s ≤ min (1 + r) (2 - δ) := by
    refine le_min ?_ ?_ <;> rw [div_le_iff₀ hs]
    · rw [hr_def, add_mul, div_mul_cancel₀ _ hs.ne', one_mul]
      exact hus
    · linarith
  have hsq : 0 < s ^ q := rpow_pos_of_pos hs q
  calc u ^ q = s ^ q * (u / s) ^ q := by
        rw [div_rpow hu hs.le, mul_div_cancel₀ _ hsq.ne']
    _ ≤ s ^ q * min (1 + r) (2 - δ) ^ q :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow (div_nonneg hu hs.le) hv hq0.le) hsq.le
    _ ≤ s ^ q * ((1 - κ) * (2 ^ (q - 1) * (1 + r ^ q))) :=
        mul_le_mul_of_nonneg_left (hgap r hr) hsq.le
    _ = (1 - κ) * 2 ^ (q - 1) * (s ^ q + t ^ q) := by
        rw [hr_def, div_rpow ht hs.le]
        field_simp

/-- **Power sums with bounded overlap.** Let `r` relate the elements of `s` to those of `t` so that
every `i ∈ s` is related to at most `M` elements of `t`, and every `j ∈ t` to at most `N` elements
of `s`. For `1 ≤ p` and `x ≥ 0` on `t`, the `p`-th powers of the partial sums of `x` over the
related elements satisfy `∑ i, (∑ j ~ i, x j) ^ p ≤ M ^ (p - 1) * N * ∑ j, x j ^ p`. -/
theorem sum_rpow_sum_filter_le {ι κ : Type*} {s : Finset ι} {t : Finset κ} (r : ι → κ → Prop)
    [DecidableRel r] {M N : ℕ}
    (hM : ∀ i ∈ s, (t.filter (r i)).card ≤ M) (hN : ∀ j ∈ t, (s.filter (r · j)).card ≤ N)
    {x : κ → ℝ} (hx : ∀ j ∈ t, 0 ≤ x j) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, (∑ j ∈ t with r i j, x j) ^ p ≤ (M : ℝ) ^ (p - 1) * N * ∑ j ∈ t, x j ^ p := by
  have hxp (j : κ) (hj : j ∈ t) : 0 ≤ x j ^ p := rpow_nonneg (hx j hj) p
  calc ∑ i ∈ s, (∑ j ∈ t with r i j, x j) ^ p
      ≤ ∑ i ∈ s, (M : ℝ) ^ (p - 1) * ∑ j ∈ t with r i j, x j ^ p :=
        Finset.sum_le_sum fun i hi ↦ by
          refine (rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hp
            fun j hj ↦ hx j (Finset.mem_filter.1 hj).1).trans ?_
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow (Nat.cast_nonneg _)
            (Nat.cast_le.2 (hM i hi)) (by linarith))
            (Finset.sum_nonneg fun j hj ↦ hxp j (Finset.mem_filter.1 hj).1)
    _ = (M : ℝ) ^ (p - 1) * ∑ j ∈ t, (s.filter (r · j)).card * x j ^ p := by
        rw [← Finset.mul_sum, Finset.sum_comm' (t' := t) (s' := fun j ↦ s.filter (r · j))
          (by simp only [Finset.mem_filter]; tauto)]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ (p - 1) * ∑ j ∈ t, N * x j ^ p := by
        gcongr with j hj
        · exact hxp j hj
        · exact hN j hj
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- **Absorbing Hölder's inequality for finite sums.** Let `r` and `q` be Hölder conjugate, let
`a` and `b` be nonnegative on `s` and let `0 ≤ c`. If `S ≤ ∑ i ∈ s, a i * b i` and
`∑ i ∈ s, b i ^ r ≤ c * S ^ (r - 1)`, then `S ≤ c * (∑ i ∈ s, a i ^ q) ^ (r - 1)`. -/
theorem le_mul_sum_rpow_rpow_of_le_sum_mul {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    {r q c S : ℝ} (hrq : r.HolderConjugate q) (hc : 0 ≤ c) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (h₁ : S ≤ ∑ i ∈ s, a i * b i)
    (h₂ : ∑ i ∈ s, b i ^ r ≤ c * S ^ (r - 1)) :
    S ≤ c * (∑ i ∈ s, a i ^ q) ^ (r - 1) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ q := Finset.sum_nonneg fun i hi ↦ rpow_nonneg (ha i hi) q
  rcases le_or_gt S 0 with hS | hS
  · exact hS.trans (by positivity)
  have hr := hrq.lt
  -- Hölder's inequality gives `S ≤ N * (c * S ^ (r - 1)) ^ (1 / r)`.
  set N := (∑ i ∈ s, a i ^ q) ^ (1 / q)
  have hN : 0 ≤ N := by positivity
  have hle : S ≤ N * (c * S ^ (r - 1)) ^ (1 / r) :=
    h₁.trans ((inner_le_Lp_mul_Lq_of_nonneg s hrq.symm ha hb).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (Finset.sum_nonneg fun i hi ↦
        rpow_nonneg (hb i hi) r) h₂ (by positivity)) hN))
  have hNr : N ^ r = (∑ i ∈ s, a i ^ q) ^ (r - 1) := by
    rw [← rpow_mul hA, one_div_mul_eq_div, hrq.div_conj_eq_sub_one]
  -- Absorb the factor `S ^ (1 - 1 / r)` on the right.
  have h₃ : (c * S ^ (r - 1)) ^ (1 / r) = c ^ r⁻¹ * S ^ (1 - r⁻¹) := by
    rw [one_div, mul_rpow hc (rpow_nonneg hS.le _), ← rpow_mul hS.le, sub_mul,
      mul_inv_cancel₀ (by linarith), one_mul]
  rw [← hNr, mul_comm]
  exact le_rpow_mul_of_le_mul_rpow_mul_rpow (by linarith) hN hc (h₃ ▸ hle)

end Real

namespace ENNReal

/-- The square of a sum in `ℝ≥0∞` is at most twice the sum of the squares. Mathlib's `add_sq_le` is
the same inequality in an ordered ring, which `ℝ≥0∞` is not. -/
theorem add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := rpow_add_le_mul_rpow_add_rpow a b one_le_two
  norm_num [rpow_two] at h
  exact h

/-- For `0 < ρ ≤ 1`, the constant `2 ^ (ρ⁻¹ - 1)` of the power mean inequality with the exponent
`ρ⁻¹` is at least `1`. -/
theorem one_le_two_rpow_inv_sub_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (1 : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1) := by
  rcases (sub_nonneg.2 (one_le_inv₀ hρ₀ |>.2 hρ₁)).eq_or_lt with h | h
  · rw [← h, ENNReal.rpow_zero]
  · exact ENNReal.one_le_rpow one_le_two h

/-- The `ρ`-triangle inequality `c ^ ρ ≤ a ^ ρ + b ^ ρ`, `0 < ρ ≤ 1`, gives
`c ≤ 2 ^ (ρ⁻¹ - 1) (a + b)`. -/
theorem le_two_rpow_mul_add_of_rpow_le {a b c : ℝ≥0∞} {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (h : c ^ ρ ≤ a ^ ρ + b ^ ρ) : c ≤ 2 ^ (ρ⁻¹ - 1) * (a + b) := by
  calc c = (c ^ ρ) ^ ρ⁻¹ := (ENNReal.rpow_rpow_inv hρ₀.ne' c).symm
    _ ≤ (a ^ ρ + b ^ ρ) ^ ρ⁻¹ := ENNReal.rpow_le_rpow h (inv_nonneg.2 hρ₀.le)
    _ ≤ 2 ^ (ρ⁻¹ - 1) * ((a ^ ρ) ^ ρ⁻¹ + (b ^ ρ) ^ ρ⁻¹) :=
      ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_inv₀ hρ₀ |>.2 hρ₁)
    _ = 2 ^ (ρ⁻¹ - 1) * (a + b) := by
      rw [ENNReal.rpow_rpow_inv hρ₀.ne', ENNReal.rpow_rpow_inv hρ₀.ne']

end ENNReal
