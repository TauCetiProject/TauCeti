/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Normed.Lp.Infty
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Separated

/-!
# Strong measurability of coordinatewise suprema in `ℓ^∞`

The space `TauCeti.BoundedFn ι = ℓ^∞(ι)` is not separable when `ι` is infinite, so a pointwise
supremum of strongly measurable `ℓ^∞(ι)`-valued functions taken coordinate by coordinate need not
be strongly measurable, even if each function takes only finitely many values
(`TauCeti.BoundedFn.exists_not_aestronglyMeasurable_iSupAbs_Iic`). This file shows that it is, up
to a null set, when on almost every path the values form a totally bounded set.
Every finite subfamily gives a strongly measurable coordinatewise supremum, because that
supremum is a Lipschitz function of finitely many values; total boundedness makes these finite
suprema converge in norm (`TauCeti.BoundedFn.tendsto_iSupAbs_finset_of_totallyBounded`).

For a process indexed by the integers this applies to the coordinatewise running maximum
`ω ↦ (i ↦ sup_{j ≤ n} |f j ω i|)` whenever the past of almost every path converges in `ℓ^∞(ι)`.
The norm of this running maximum is the scalar running maximum `sup_{j ≤ n} ‖f j ω‖`
(`TauCeti.BoundedFn.norm_iSupAbs`), so its `Lᵖ` seminorm is that of the scalar maximal function
(`TauCeti.BoundedFn.eLpNorm_iSupAbs_eq_of_totallyBounded`), and Doob-type bounds for the scalar
maximal function bound it in the Bochner spaces `Lᵖ(Ω; ℓ^∞(ι))`.

Without such a hypothesis on the past the running maximum can fail to be strongly measurable. On
the unit interval, let `f j ω` be the indicator in `ℓ^∞(ℕ)` of a code for the dyadic interval of
generation `-j` containing `ω`. Each `f j` is strongly measurable with finitely many values and
norm `1`, but the running maximum at `ω` records every dyadic interval of large generation
containing `ω`. Distinct points therefore have running maxima at distance `1`, and an injective map
with uncountably many separated values on an atomless space is not strongly measurable
(`MeasureTheory.not_aestronglyMeasurable_of_injective_of_isSeparated`).

## Main results

* `TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_of_totallyBounded`: for a countable family of
  almost everywhere strongly measurable functions with almost surely totally bounded values, the
  coordinatewise supremum of absolute values is almost everywhere strongly measurable.
* `TauCeti.BoundedFn.eLpNorm_iSupAbs_eq_of_totallyBounded`: for such a family the `Lᵖ` seminorm
  of the coordinatewise supremum is that of the scalar supremum of the norms, so the former lies
  in the Bochner space `Lᵖ(Ω; ℓ^∞(ι))` exactly when the latter lies in `Lᵖ(Ω)`.
* `TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_Iic_of_tendsto_atBot`: the coordinatewise
  running maximum of an integer-indexed process whose paths converge at `-∞` is almost everywhere
  strongly measurable.
* `TauCeti.BoundedFn.exists_not_aestronglyMeasurable_iSupAbs_Iic`: on an unbounded past this
  fails without such a hypothesis, even for finitely-valued levels of norm `1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.BoundedFn

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Coordinatewise suprema of totally bounded families are strongly measurable.** Let `x` be a
countable family of almost everywhere strongly measurable functions with values in `ℓ^∞(ι)`.
If almost every path `k ↦ x k ω` has totally bounded range, then the coordinatewise supremum
`ω ↦ (i ↦ ⨆ k, |x k ω i|)` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_iSupAbs_of_totallyBounded [Countable κ]
    {x : κ → Ω → BoundedFn ι} (hx : ∀ k, AEStronglyMeasurable (x k) μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun k ↦ x k ω)) :
    AEStronglyMeasurable (fun ω ↦ iSupAbs fun k ↦ x k ω) μ := by
  classical
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset κ)) (fun s ↦ ?_)
    (htb.mono fun ω hω ↦ tendsto_iSupAbs_finset_of_totallyBounded hω)
  -- On a finite window the supremum is a Lipschitz function of finitely many values.
  have hpi : AEStronglyMeasurable (fun ω (k : s) ↦ x k ω) μ := by
    have hsum : (fun ω (k : s) ↦ x k ω) = fun ω ↦ ∑ k : s, Pi.single k (x k ω) := by
      ext ω k : 2
      simp
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (continuous_single k).comp_aestronglyMeasurable (hx k)
  exact lipschitzWith_iSupAbs.continuous.comp_aestronglyMeasurable hpi

/-- The `Lᵖ` seminorm of the coordinatewise supremum of absolute values of a countable family
with almost surely totally bounded values is that of the scalar supremum of the norms. Hence the
coordinatewise supremum lies in the Bochner space `Lᵖ(Ω; ℓ^∞(ι))` exactly when the scalar
supremum `ω ↦ ⨆ k, ‖x k ω‖` lies in `Lᵖ(Ω)`. -/
theorem eLpNorm_iSupAbs_eq_of_totallyBounded [Countable κ] {x : κ → Ω → BoundedFn ι}
    (hx : ∀ k, AEStronglyMeasurable (x k) μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun k ↦ x k ω)) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ iSupAbs fun k ↦ x k ω) p μ = eLpNorm (fun ω ↦ ⨆ k, ‖x k ω‖) p μ := by
  refine eLpNorm_congr_norm_ae (aestronglyMeasurable_iSupAbs_of_totallyBounded hx htb)
    (AEMeasurable.iSup fun k ↦ (hx k).norm.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [htb] with ω hω
  rw [norm_iSupAbs (bddAbove_range_norm_of_totallyBounded hω),
    Real.norm_of_nonneg (Real.iSup_nonneg fun k ↦ norm_nonneg _)]

/-- **Coordinatewise running maxima with a backward limit are strongly measurable.** Let `f` be
an integer-indexed process of almost everywhere strongly measurable functions with values in
`ℓ^∞(ι)`, and suppose almost every path converges as the time tends to `-∞`. Then for every `n`
the coordinatewise running maximum `ω ↦ (i ↦ ⨆ j ≤ n, |f j ω i|)` is almost everywhere strongly
measurable. This covers in particular processes started at a finite time, extended to earlier
times as constants. -/
theorem aestronglyMeasurable_iSupAbs_Iic_of_tendsto_atBot {f : ℤ → Ω → BoundedFn ι}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hlim : ∀ᵐ ω ∂μ, ∃ b, Tendsto (fun j ↦ f j ω) atBot (𝓝 b)) (n : ℤ) :
    AEStronglyMeasurable (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) μ := by
  refine aestronglyMeasurable_iSupAbs_of_totallyBounded (fun j ↦ hf j) ?_
  filter_upwards [hlim] with ω ⟨b, hb⟩
  have htime : Tendsto (fun k : ℕ ↦ n - (k : ℤ)) atTop atBot := by
    refine tendsto_atBot.2 fun j ↦ ?_
    filter_upwards [eventually_ge_atTop (n - j).toNat] with k hk
    omega
  have hrange : (range fun j : Iic n ↦ f j ω) = range fun k : ℕ ↦ f (n - k) ω := by
    ext y
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      refine ⟨(n - j).toNat, ?_⟩
      rw [mem_Iic] at hj
      simp only
      congr 1
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨⟨n - k, by simp⟩, rfl⟩
  rw [hrange]
  exact (hb.comp htime).cauchySeq.totallyBounded_range

section Counterexample

/-! ### An unbounded past can destroy strong measurability -/

/-- The code in `ℕ` of the dyadic interval of generation `k` containing `ω`: the pair of `k` and
the integer part of `2 ^ k * ω`. -/
private noncomputable def dyadicCode (k : ℕ) (ω : unitInterval) : ℕ :=
  Nat.pair k ⌊(2 : ℝ) ^ k * ω⌋₊

/-- The indicator, in `ℓ^∞(ℕ)`, of the code of the dyadic interval of generation `(-j).toNat`
containing `ω`. -/
private noncomputable def dyadicSpike (j : ℤ) (ω : unitInterval) : BoundedFn ℕ :=
  lp.single ∞ (dyadicCode (-j).toNat ω) 1

/-- The dyadic spike at time `j` is a function of the integer part of `2 ^ (-j).toNat * ω`. -/
private theorem dyadicSpike_eq_comp (j : ℤ) :
    dyadicSpike j = (fun m : ℕ ↦ (lp.single ∞ (Nat.pair (-j).toNat m) 1 : BoundedFn ℕ)) ∘
      fun ω : unitInterval ↦ ⌊(2 : ℝ) ^ (-j).toNat * ω⌋₊ :=
  rfl

private theorem norm_dyadicSpike (j : ℤ) (ω : unitInterval) : ‖dyadicSpike j ω‖ = 1 := by
  rw [dyadicSpike, lp.norm_single ENNReal.zero_lt_top, norm_one]

private theorem bddAbove_range_norm_dyadicSpike {κ : Type*} (e : κ → ℤ) (ω : unitInterval) :
    BddAbove (range fun k ↦ ‖dyadicSpike (e k) ω‖) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact (norm_dyadicSpike _ _).le⟩

/-- Two distinct points of `[0, 1]` lie in distinct dyadic intervals of every large enough
generation. -/
private theorem exists_le_floor_ne {ω ω' : unitInterval} (h : ω ≠ ω') (K : ℕ) :
    ∃ k, K ≤ k ∧ ⌊(2 : ℝ) ^ k * ω⌋₊ ≠ ⌊(2 : ℝ) ^ k * ω'⌋₊ := by
  -- Reduce to `ω < ω'`, then take `k` with `2 ^ k * (ω' - ω) > 1`.
  wlog hlt : (ω : ℝ) < ω' generalizing ω ω'
  · obtain ⟨k, hk, hne⟩ := this h.symm
      ((lt_or_gt_of_ne (Subtype.coe_injective.ne h)).resolve_left hlt)
    exact ⟨k, hk, hne.symm⟩
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (1 / ((ω' : ℝ) - ω)) one_lt_two
  refine ⟨max K k₀, le_max_left _ _, fun heq ↦ ?_⟩
  have hpos : 0 < (ω' : ℝ) - ω := sub_pos.2 hlt
  have hpow : (2 : ℝ) ^ k₀ ≤ 2 ^ max K k₀ := pow_le_pow_right₀ one_le_two (le_max_right _ _)
  have hgap : 1 < (2 : ℝ) ^ max K k₀ * ω' - 2 ^ max K k₀ * ω := by
    rw [← mul_sub]
    rw [div_lt_iff₀ hpos] at hk₀
    nlinarith
  have h1 := Nat.floor_le (mul_nonneg (pow_nonneg zero_le_two (max K k₀)) ω.property.1)
  have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ max K k₀ * ω')
  rw [heq] at h1
  linarith

/-- The coordinatewise running maxima of the dyadic spikes at two distinct points are at distance
at least `1`. -/
private theorem one_le_dist_iSupAbs_dyadicSpike (n : ℤ) {ω ω' : unitInterval} (h : ω ≠ ω') :
    1 ≤ dist (iSupAbs fun j : Iic n ↦ dyadicSpike j ω)
      (iSupAbs fun j : Iic n ↦ dyadicSpike j ω') := by
  obtain ⟨k, hk, hne⟩ := exists_le_floor_ne h (-n).toNat
  have hj : -(k : ℤ) ∈ Iic n := by rw [mem_Iic]; omega
  set G := iSupAbs fun j : Iic n ↦ dyadicSpike j ω
  set G' := iSupAbs fun j : Iic n ↦ dyadicSpike j ω'
  -- At the coordinate of the generation-`k` interval containing `ω`, `G` is `1`.
  have hge : 1 ≤ G (dyadicCode k ω) := by
    refine le_of_eq_of_le ?_ (abs_apply_le_iSupAbs_apply
      (bddAbove_range_norm_dyadicSpike (fun j : Iic n ↦ (j : ℤ)) ω) ⟨_, hj⟩ (dyadicCode k ω))
    simp [dyadicSpike]
  -- No spike at `ω'` charges that coordinate, so `G'` vanishes there.
  have hle : G' (dyadicCode k ω) ≤ 0 := by
    refine iSupAbs_apply_le le_rfl fun j ↦ ?_
    rw [dyadicSpike, lp.single_apply_ne _ _ _ fun hcode ↦ ?_, abs_zero]
    obtain ⟨hk', hfloor⟩ := Nat.pair_eq_pair.1 hcode
    rw [← hk'] at hfloor
    exact hne hfloor
  rw [dist_eq_norm]
  linarith [le_abs_self (G (dyadicCode k ω) - G' (dyadicCode k ω)),
    lp.infty_abs_apply_sub_le_norm G G' (dyadicCode k ω)]

/-- **Coordinatewise running maxima over an unbounded past need not be strongly measurable.**
There is an integer-indexed process `f` on the unit interval with values in `ℓ^∞(ℕ)` such that

* every `f j` is strongly measurable and takes only finitely many values,
* every `f j ω` has norm `1`, so the scalar running maximum `⨆ j ≤ n, ‖f j ω‖` is identically `1`,

and yet, for every time `n`, the coordinatewise running maximum
`ω ↦ iSupAbs fun j : Iic n ↦ f j ω`, whose coordinates are `⨆ j ≤ n, |f j ω i|`
(`TauCeti.BoundedFn.iSupAbs_apply`), is not almost everywhere strongly measurable. Hence no almost
everywhere strongly measurable function has these coordinates almost everywhere.

Here `f j ω` is the indicator of the code of the dyadic interval of generation `-j` containing `ω`,
so the running maximum at `ω` records all the dyadic intervals of large generation containing `ω`,
and distinct points have running maxima at distance `1`. No path has a totally bounded past, so
this does not contradict `TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_of_totallyBounded`. -/
theorem exists_not_aestronglyMeasurable_iSupAbs_Iic :
    ∃ f : ℤ → unitInterval → BoundedFn ℕ, (∀ j, StronglyMeasurable (f j)) ∧
      (∀ j, (range (f j)).Finite) ∧ (∀ j ω, ‖f j ω‖ = 1) ∧
      ∀ n : ℤ, ¬AEStronglyMeasurable (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) volume := by
  refine ⟨dyadicSpike, fun j ↦ ?_, fun j ↦ ?_, norm_dyadicSpike, fun n ↦ ?_⟩
  · rw [dyadicSpike_eq_comp]
    exact StronglyMeasurable.of_discrete.comp_measurable
      (Nat.measurable_floor.comp (measurable_const.mul measurable_subtypeVal))
  · -- The integer part of `2 ^ k * ω` is at most `2 ^ k`.
    rw [dyadicSpike_eq_comp, range_comp]
    refine ((finite_Iic (2 ^ (-j).toNat)).subset ?_).image _
    rintro _ ⟨ω, rfl⟩
    refine mem_Iic.2 (Nat.floor_le_of_le ?_)
    push_cast
    exact mul_le_of_le_one_right (pow_nonneg zero_le_two _) ω.property.2
  · -- The running maxima at distinct points are at distance at least `1`.
    refine not_aestronglyMeasurable_of_injective_of_isSeparated (ε := 1 / 2)
      (fun ω ω' heq ↦ ?_) ?_ (by simp)
    · by_contra hne
      have := one_le_dist_iSupAbs_dyadicSpike n hne
      rw [heq, dist_self] at this
      exact absurd this (by norm_num)
    · rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩ hne
      have hωω' : ω ≠ ω' := fun h ↦ hne (by rw [h])
      rw [edist_dist]
      calc (1 / 2 : ℝ≥0∞) < ENNReal.ofReal 1 := by norm_num
        _ ≤ ENNReal.ofReal (dist _ _) :=
          ENNReal.ofReal_le_ofReal (one_le_dist_iSupAbs_dyadicSpike n hωω')

end Counterexample

end TauCeti.BoundedFn
