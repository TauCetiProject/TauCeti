/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SumIntegralComparisons.NatFloor

/-!
# Tails of regularly varying series

Let `a` be a regularly varying sequence with index `ρ < -1`, in the sense that its extension
`x ↦ a ⌈x⌉₊` to the real line is regularly varying. Then `a` is summable, and its tails satisfy the
discrete form of Karamata's theorem,

```text
∑_{j ≥ k} a j ∼ k a k / (-(ρ + 1))     as k → ∞.
```

For the masses `p k = P(ξ = k)` of a law on `ℕ` this compares the tail `P(ξ ≥ k)` with the single
mass `p k`: for `p k ∼ L k / k ^ (1 + θ)` with `θ > 0` and `L` slowly varying, it gives
`P(ξ ≥ k) ∼ k p k / θ`. Such comparisons between a tail and an individual mass are what local
limit theorems and the analysis of a single large jump use.

## Main results

* `TauCeti.IsRegularlyVarying.summable_of_natCeil`: a regularly varying sequence of index `ρ < -1`
  is summable.
* `TauCeti.IsRegularlyVarying.tendsto_tsum_nat_add_div_of_natCeil`: **Karamata's theorem for
  tails of series**, `(∑' j, a (j + k)) / (k a k) → (-(ρ + 1))⁻¹`.

## Implementation notes

The tail is an integral of a step function (`TauCeti.integral_Ioi_natFloor_eq_tsum`): for `k ≥ 1`,
`∫_{t > 1} a ⌊k t⌋₊ / a k dt = (∑' j, a (j + k)) / (k a k)`. The integrands converge pointwise to
`t ^ ρ` by regular variation, and Potter's bound dominates them by a multiple of `t ^ σ` for any
`ρ < σ < -1`, uniformly in `k`, so dominated convergence gives the limit `∫_{t > 1} t ^ ρ dt`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Proposition 1.5.10 for
  the integral form of the tail estimate and §1.9 for regularly varying sequences.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {ρ : ℝ} {a : ℕ → ℝ}

/-- A regularly varying sequence with index `ρ < -1` is summable. -/
theorem IsRegularlyVarying.summable_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    (hρ : ρ < -1) : Summable a := by
  have hε : 0 < (-1 - ρ) / 2 := by linarith
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_rpow.2 (show ρ + (-1 - ρ) / 2 < -1 by linarith)) ?_
  filter_upwards [h.eventually_rpow_le_and_le_rpow_of_natCeil hε] with n hn
  rw [Real.norm_of_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hn.1)]
  exact hn.2

/-- The rescaled step function `t ↦ a ⌊k t⌋₊ / a k` on `(1, ∞)` is dominated, for all large `k`,
by `C 2 ^ (-σ) t ^ σ`, for any `σ > ρ` and `C > 1`. -/
private theorem eventually_forall_norm_div_le (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    {σ C : ℝ} (hσ : ρ < σ) (hσ0 : σ ≤ 0) (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Ioi (1 : ℝ),
      ‖a ⌊k * t⌋₊ / a k‖ ≤ C * 2 ^ (-σ) * t ^ σ := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  filter_upwards [h.eventually_forall_le_mul_rpow_mul_of_natCeil hσ hC,
    eventually_forall_ge_atTop.2 hpos, eventually_ge_atTop 1] with k hle hpos hk t ht
  have ht0 : (0 : ℝ) < t := one_pos.trans ht
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set m := ⌊(k : ℝ) * t⌋₊
  have hkm : k ≤ m := Nat.le_floor (le_mul_of_one_le_right hk0.le ht.le)
  have hm : (k : ℝ) * t / 2 ≤ m := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hk.trans hkm
    linarith [Nat.lt_floor_add_one ((k : ℝ) * t)]
  have hmk : t / 2 ≤ (m : ℝ) / k := by
    rw [le_div_iff₀ hk0]
    linarith
  rw [Real.norm_of_nonneg (div_nonneg (hpos m hkm).le (hpos k le_rfl).le),
    div_le_iff₀ (hpos k le_rfl)]
  refine (hle m hkm).trans (mul_le_mul_of_nonneg_right ?_ (hpos k le_rfl).le)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_lt_one.trans hC).le
  calc ((m : ℝ) / k) ^ σ ≤ (t / 2) ^ σ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hmk hσ0
    _ = 2 ^ (-σ) * t ^ σ := by
        rw [Real.div_rpow ht0.le zero_le_two, Real.rpow_neg zero_le_two, div_eq_inv_mul]

/-- **Karamata's theorem for tails of series.** If `a` is a regularly varying sequence with index
`ρ < -1`, then `∑_{j ≥ k} a j ∼ k a k / (-(ρ + 1))`: the ratio of the tail `∑' j, a (j + k)` and
`k a k` tends to `(-(ρ + 1))⁻¹`. -/
theorem IsRegularlyVarying.tendsto_tsum_nat_add_div_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : ρ < -1) :
    Tendsto (fun k : ℕ ↦ (∑' j, a (j + k)) / (k * a k)) atTop (𝓝 (-(ρ + 1))⁻¹) := by
  set σ := (ρ - 1) / 2
  have hσ : ρ < σ := by simp only [σ]; linarith
  have hσ1 : σ < -1 := by simp only [σ]; linarith
  set F : ℕ → ℝ → ℝ := fun k t ↦ a ⌊k * t⌋₊ / a k
  set g : ℝ → ℝ := fun t ↦ 2 * 2 ^ (-σ) * t ^ σ
  have hg : IntegrableOn g (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hσ1 one_pos).const_mul _
  have hFm (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ioi 1)) :=
    ((measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const_mul (k : ℝ)))).div_const
      _).aestronglyMeasurable
  have hbound := eventually_forall_norm_div_le h hσ (by linarith) one_lt_two
  -- The integrals of the rescaled step functions converge to `∫_{t > 1} t ^ ρ dt`.
  have hlim : Tendsto (fun k ↦ ∫ t in Ioi 1, F k t) atTop (𝓝 (∫ t in Ioi (1 : ℝ), t ^ ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall hFm)
      (hbound.mono fun k hk ↦ (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hk)) hg
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_))
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    refine h.tendsto_div_of_natCeil (Or.inl ht0.ne') tendsto_id ?_
    simpa [Function.comp_def, mul_comm] using
      (tendsto_nat_floor_mul_div_atTop ht0.le).comp tendsto_natCast_atTop_atTop
  rw [integral_Ioi_rpow_of_lt hρ one_pos, Real.one_rpow, neg_div, ← div_neg, one_div] at hlim
  -- For large `k`, each integral is the normalized tail.
  refine hlim.congr' ?_
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  filter_upwards [hbound, hpos, eventually_ge_atTop 1] with k hk hak hk1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hFi : IntegrableOn (F k) (Ioi 1) :=
    hg.mono' (hFm k) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hk))
  have hi : IntegrableOn (fun t : ℝ ↦ a ⌊t⌋₊) (Ioi ((k : ℝ) * 1)) := by
    rw [← integrableOn_Ioi_comp_mul_left_iff _ _ hk0]
    refine (hFi.const_mul (a k)).congr (.of_forall fun t ↦ ?_)
    simp only [F, mul_div_cancel₀ _ hak.ne']
  simp only [F, integral_div]
  rw [integral_comp_mul_left_Ioi (fun t ↦ a ⌊t⌋₊) 1 hk0, mul_one,
    integral_Ioi_natFloor_eq_tsum k (by simpa using hi), smul_eq_mul, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv, mul_comm (k : ℝ)⁻¹, mul_assoc]

end TauCeti
