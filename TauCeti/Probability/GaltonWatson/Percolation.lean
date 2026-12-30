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
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.GaltonWatson.ClusterTree
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# The percolation probability of a Bienaymé–Galton–Watson tree

Let `T` be the Bienaymé–Galton–Watson (BGW) tree of an offspring law `ν` on `ℕ`, of mean
`m ∈ [0, ∞]`, and let `θ_T(p)` be the probability that Bernoulli(`p`) bond percolation on `T` has an
infinite open cluster at the root. The open cluster is a BGW tree whose offspring law is the
binomial thinning `thinLaw p ν`, of mean `p m`. So the average of `θ_T(p)` over the tree is the
survival probability of the thinned process, and the extinction criterion decides, for each fixed
`p`, whether `θ_T(p)` vanishes for almost every tree: it does exactly when `p m ≤ 1`, apart from the
case `p = 1` on the ray.

The exceptional null set can be chosen independently of `p`, because `θ_T` is nondecreasing and
the condition `p m ≤ 1` holds up to and including a largest parameter. In particular a BGW tree
other than the ray almost surely does not percolate at `p = min 1 m⁻¹`, which is `1 / m` when
`m ≥ 1`. No moment condition is assumed.

## Main statements

* `MeasureTheory.Measure.integral_percolationProb_bgwLaw`: the mean of `θ_T(p)` over the BGW tree is
  `1 - q`, with `q` the extinction probability of `thinLaw p ν`.
* `MeasureTheory.Measure.ae_percolationProb_eq_zero_iff_extinctionProb_thinLaw_eq_one`: for fixed
  `p`, the assertion that `θ_T(p) = 0` almost surely holds if and only if the process with offspring
  law `thinLaw p ν` has extinction probability `1`.
* `MeasureTheory.Measure.ae_percolationProb_eq_zero_iff`: for fixed `p`, the assertion that
  `θ_T(p) = 0` almost surely holds if and only if `p m ≤ 1` and it is not the case that `p = 1` and
  `ν = δ₁`.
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

/-- For fixed `p`, the assertion that `θ_T(p) = 0` almost surely holds if and only if the branching
process with the thinned offspring law dies out almost surely. -/
theorem ae_percolationProb_eq_zero_iff_extinctionProb_thinLaw_eq_one (p : I) :
    (∀ᵐ T ∂bgwLaw ν, T.percolationProb p = 0) ↔ (thinLaw p ν).extinctionProb = 1 := by
  have hint : Integrable (fun T ↦ T.percolationProb p) (bgwLaw ν) :=
    .of_bound (by fun_prop) 1 <| .of_forall fun T ↦ by
      rw [Real.norm_of_nonneg (T.percolationProb_nonneg p)]
      exact T.percolationProb_le_one p
  have hzero := integral_eq_zero_iff_of_nonneg (fun T ↦ T.percolationProb_nonneg p) hint
  rw [integral_percolationProb_bgwLaw, sub_eq_zero] at hzero
  exact hzero.symm.trans eq_comm

/-- **When a BGW tree almost surely does not percolate.** For fixed `p`, the assertion that
`θ_T(p) = 0` almost surely holds if and only if `p m ≤ 1`, where `m` is the offspring mean, and it
is not the case that `p = 1` and every individual has exactly one child. -/
theorem ae_percolationProb_eq_zero_iff (p : I) :
    (∀ᵐ T ∂bgwLaw ν, T.percolationProb p = 0) ↔
      ENNReal.ofReal p * ν.offspringMean ≤ 1 ∧ ¬(p = 1 ∧ ν {1} = 1) := by
  simp only [ae_percolationProb_eq_zero_iff_extinctionProb_thinLaw_eq_one,
    extinctionProb_eq_one_iff, offspringMean_thinLaw, ne_eq, thinLaw_singleton_one_eq_one_iff]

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
