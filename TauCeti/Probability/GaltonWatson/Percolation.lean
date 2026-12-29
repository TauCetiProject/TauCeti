/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Thinning
public import TauCeti.Probability.GaltonWatson.Tree
public import TauCeti.Probability.Percolation.Tree.Basic
import TauCeti.Combinatorics.Tree.Plane.LocalTopology
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.GaltonWatson.ClusterTree
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# The percolation probability of a Bienaymé–Galton–Watson tree

Let `T` be the Bienaymé–Galton–Watson (BGW) tree of an offspring law `ν` on `ℕ`, of mean
`m ∈ [0, ∞]`, and let `θ_T(p)` be the probability that Bernoulli(`p`) bond percolation on `T` has an
infinite open cluster at the root. The open cluster is a BGW tree whose offspring law is the
binomial thinning `thinLaw p ν`, of mean `p m`. So the average of `θ_T(p)` over the tree is the
survival probability of the thinned process, and the extinction criterion decides when `θ_T(p)`
vanishes for almost every tree: exactly when `p m ≤ 1`, apart from the case `p = 1` on the ray.

The exceptional null set can be chosen independently of `p`, because `θ_T` is nondecreasing and
the condition `p m ≤ 1` holds up to and including a largest parameter. In particular a BGW tree
other than the ray almost surely does not percolate at `p = 1 / m`. No moment condition is assumed.

## Main statements

* `MeasureTheory.Measure.integral_percolationProb_bgwLaw`: the mean of `θ_T(p)` over the BGW tree is
  `1 - q`, with `q` the extinction probability of `thinLaw p ν`.
* `MeasureTheory.Measure.ae_percolationProb_eq_zero_iff`: for a fixed `p`, almost surely
  `θ_T(p) = 0` if and only if `p m ≤ 1` and it is not the case that `p = 1` and `ν = δ₁`.
* `MeasureTheory.Measure.ae_forall_percolationProb_eq_zero`: if `ν ≠ δ₁`, then almost surely
  `θ_T(p) = 0` for all `p` with `p m ≤ 1` at once.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.2, (5.7) and the proof of Proposition 5.9 (p. 141).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree TauCeti.Probability
  unitInterval
open scoped ENNReal

namespace MeasureTheory.Measure

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- **The annealed percolation probability** (Lyons–Peres, (5.7)). The percolation probability
`θ_T(p)`, averaged over the BGW tree `T` with offspring law `ν`, is the survival probability of the
branching process with the thinned offspring law. -/
theorem integral_percolationProb_bgwLaw (p : I) :
    ∫ T, T.percolationProb p ∂bgwLaw ν = 1 - (thinLaw p ν).extinctionProb := by
  have hfin : MeasurableSet {T : LocallyFiniteTree | ¬T.IsFinite} :=
    measurableSet_setOf_isFinite.compl
  calc ∫ T, T.percolationProb p ∂bgwLaw ν
      = ∫ T, setBer((Set.univ : Set (List ℕ)), p).real {ω | ¬(T.keptTree ω).IsFinite}
          ∂bgwLaw ν := by
        simp only [percolationProb_eq_setBernoulli_real_keptTree (Set.subset_univ _)]
    _ = ((bgwLaw ν).prod setBer((Set.univ : Set (List ℕ)), p)).real
          ((fun x ↦ x.1.keptTree x.2) ⁻¹' {T | ¬T.IsFinite}) :=
        integral_measureReal_prodMk_left (measurable_keptTree hfin) (measure_ne_top _ _)
    _ = (bgwLaw (thinLaw p ν)).real {T | ¬T.IsFinite} := by
        rw [← map_measureReal_apply measurable_keptTree hfin,
          map_keptTree_prod_setBernoulli ν p (Set.subset_univ _)]
    _ = 1 - (thinLaw p ν).extinctionProb := by
        rw [← bgwLaw_isFinite, ← probReal_compl_eq_one_sub measurableSet_setOf_isFinite,
          Set.compl_ofPred]

/-- **When a BGW tree almost surely does not percolate.** For a fixed `p`, almost surely
`θ_T(p) = 0` if and only if `p m ≤ 1`, where `m` is the offspring mean, and it is not the case that
`p = 1` and every individual has exactly one child. -/
theorem ae_percolationProb_eq_zero_iff (p : I) :
    (∀ᵐ T ∂bgwLaw ν, T.percolationProb p = 0) ↔
      ENNReal.ofReal p * ν.offspringMean ≤ 1 ∧ ¬(p = 1 ∧ ν {1} = 1) := by
  have hint : Integrable (fun T ↦ T.percolationProb p) (bgwLaw ν) :=
    .of_bound (by fun_prop) 1 <| .of_forall fun T ↦ by
      rw [Real.norm_of_nonneg (T.percolationProb_nonneg p)]
      exact T.percolationProb_le_one p
  rw [← offspringMean_thinLaw, ← thinLaw_singleton_one_eq_one_iff, ← ne_eq,
    ← extinctionProb_eq_one_iff, eq_comm (b := (1 : ℝ)), ← sub_eq_zero,
    ← integral_percolationProb_bgwLaw,
    integral_eq_zero_iff_of_nonneg (fun T ↦ T.percolationProb_nonneg p) hint]
  simp only [Filter.EventuallyEq, Pi.zero_apply]

/-- **No percolation at or below `1 / m`** (Lyons–Peres, proof of Proposition 5.9). Unless every
individual has exactly one child, almost surely `θ_T(p) = 0` for all `p` with `p m ≤ 1` at once,
where `m` is the offspring mean. -/
theorem ae_forall_percolationProb_eq_zero (h1 : ν {1} ≠ 1) :
    ∀ᵐ T ∂bgwLaw ν, ∀ p : I, ENNReal.ofReal p * ν.offspringMean ≤ 1 → T.percolationProb p = 0 := by
  -- the largest parameter with `p m ≤ 1` is `min 1 m⁻¹`
  have hne : min 1 ν.offspringMean⁻¹ ≠ ∞ := (min_le_left _ _).trans_lt ENNReal.one_lt_top |>.ne
  let p₀ : I := ⟨(min 1 ν.offspringMean⁻¹).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)⟩
  have hp₀ : ENNReal.ofReal p₀ = min 1 ν.offspringMean⁻¹ := ENNReal.ofReal_toReal hne
  have hle : ENNReal.ofReal p₀ * ν.offspringMean ≤ 1 := by
    rw [hp₀]
    exact (mul_le_mul_left (min_le_right _ _) _).trans (ENNReal.inv_mul_le_one _)
  filter_upwards [(ae_percolationProb_eq_zero_iff ν p₀).2 ⟨hle, fun h ↦ h1 h.2⟩] with T hT p hp
  refine le_antisymm (hT ▸ T.percolationProb_mono ?_) (T.percolationProb_nonneg p)
  refine Subtype.coe_le_coe.1 <| (ENNReal.ofReal_le_ofReal_iff p₀.property.1).1 ?_
  rw [hp₀, le_min_iff, ENNReal.le_inv_iff_mul_le]
  exact ⟨by simpa using p.property.2, hp⟩

end MeasureTheory.Measure
