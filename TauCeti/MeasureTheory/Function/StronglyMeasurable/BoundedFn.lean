/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Normed.Lp.Infty

/-!
# Strong measurability of coordinatewise suprema in `ℓ^∞`

The space `TauCeti.BoundedFn ι = ℓ^∞(ι)` is not separable when `ι` is infinite, so a pointwise
supremum of strongly measurable `ℓ^∞(ι)`-valued functions taken coordinate by coordinate need not
be strongly measurable, even if each function takes only finitely many values. This file shows
that it is, up to a null set, when on almost every path the values form a totally bounded set.
Every finite subfamily gives a strongly measurable coordinatewise supremum, because that
supremum is a Lipschitz function of finitely many values; total boundedness makes these finite
suprema converge in norm (`TauCeti.BoundedFn.tendsto_iSupAbs_finset_of_totallyBounded`).

For a process indexed by the integers this applies to the coordinatewise running maximum
`ω ↦ (i ↦ sup_{j ≤ n} |f j ω i|)` whenever the past of almost every path converges in `ℓ^∞(ι)`.
The norm of this running maximum is the scalar running maximum `sup_{j ≤ n} ‖f j ω‖`
(`TauCeti.BoundedFn.norm_iSupAbs`), so its `Lᵖ` seminorm is that of the scalar maximal function
(`TauCeti.BoundedFn.eLpNorm_iSupAbs_eq_of_totallyBounded`), and Doob-type bounds for the scalar
maximal function bound it in the Bochner spaces `Lᵖ(Ω; ℓ^∞(ι))`.

Countably many coordinates suffice to compute the norms of a countable family of almost
everywhere strongly measurable `ℓ^∞(ι)`-valued functions almost everywhere
(`TauCeti.BoundedFn.exists_countable_ae_eNorm_eq_iSup`), because each of them almost surely takes
values in a separable set. This reduces estimates for such families to countably many scalar
coordinates.

## Main results

* `TauCeti.BoundedFn.exists_countable_ae_eNorm_eq_iSup`: for a countable family of almost
  everywhere strongly measurable functions, a countable set of coordinates computes all the
  extended norms almost everywhere.
* `TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_of_totallyBounded`: for a countable family of
  almost everywhere strongly measurable functions with almost surely totally bounded values, the
  coordinatewise supremum of absolute values is almost everywhere strongly measurable.
* `TauCeti.BoundedFn.eLpNorm_iSupAbs_eq_of_totallyBounded`: for such a family the `Lᵖ` seminorm
  of the coordinatewise supremum is that of the scalar supremum of the norms, so the former lies
  in the Bochner space `Lᵖ(Ω; ℓ^∞(ι))` exactly when the latter lies in `Lᵖ(Ω)`.
* `TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_Iic_of_tendsto_atBot`: the coordinatewise
  running maximum of an integer-indexed process whose paths converge at `-∞` is almost everywhere
  strongly measurable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.BoundedFn

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Countably many coordinates norm a countable family almost everywhere.** For a countable
family of almost everywhere strongly measurable functions with values in `ℓ^∞(ι)`, there is a
countable set `ι₀` of coordinates such that, almost everywhere, the extended norm of every member
of the family is the supremum of the extended norms of its coordinates in `ι₀`. -/
theorem exists_countable_ae_eNorm_eq_iSup [Countable κ] {x : κ → Ω → BoundedFn ι}
    (hx : ∀ k, AEStronglyMeasurable (x k) μ) :
    ∃ ι₀ : Set ι, ι₀.Countable ∧ ∀ᵐ ω ∂μ, ∀ k, ‖x k ω‖ₑ = ⨆ i : ι₀, ‖x k ω i‖ₑ := by
  choose S hS hxS using fun k ↦ (hx k).isSeparable_ae_range
  obtain ⟨ι₀, hι₀, hnorm⟩ :=
    exists_countable_eNorm_eq_iSup_of_isSeparable (TopologicalSpace.IsSeparable.iUnion hS)
  refine ⟨ι₀, hι₀, ?_⟩
  filter_upwards [ae_all_iff.2 hxS] with ω hω k
  exact hnorm _ (mem_iUnion.2 ⟨k, hω k⟩)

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

end TauCeti.BoundedFn
