/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Finset
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate
public import TauCeti.Probability.PointProcess.Finite.DLR
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Probability.PointProcess.Finite.PointMeasure

/-!
# Infinite-volume Gibbs point processes

An *infinite-volume Gibbs measure* for the activity `z`, the inverse temperature `β` and an energy
`H` of finite configurations is a stationary law `P` of a point process that satisfies the
*Dobrushin–Lanford–Ruelle (DLR) equations*: for every bounded measurable set `Δ` of positive
volume and every measurable function `F ≥ 0`,
`∫ F(γ) P(dγ) = ∫ (1 / Z_Δ(γ)) ∫ F(y ∪ γ_{Δᶜ}) w_Δ(y | γ) π_Δ(dy) P(dγ)`.
Here `π_Δ` is the law of the Poisson process of unit intensity in `Δ`, `w_Δ(y | γ)` is the DLR
weight `TauCeti.Probability.dlrWeight` of the inner configuration `y` given the points of `γ` in
the closed `R`-thickening of `Δ`, and `Z_Δ(γ) = ∫ w_Δ(y | γ) π_Δ(dy)`. The cutoff radius
`R` limits which points of `γ` enter the weight. The definition assumes neither
`IsFiniteRange H R` nor `IsHereditaryEnergy H`. For a hereditary energy of finite range `R`,
this gives the usual DLR equation since more distant points do not change the weight
(`TauCeti.Probability.dlrWeight_filter_cthickening`).

The definition, DLR equations and normalization result use an additive topological group `G`
with a pseudometric, its Borel σ-algebra and a reference measure `volume`. The laws are measures
on `TauCeti.PointMeasure G`, whose elements may have multiple points. When `G` is σ-compact
and standard Borel and `volume ≠ 0`, the DLR equations exclude multiple points almost surely.
The classical case is `G = ℝ^d`.

## Main definitions

* `TauCeti.Probability.IsInfiniteGibbs P z β R H`: `P` is an infinite-volume Gibbs measure.

## Main results

* `TauCeti.Probability.IsInfiniteGibbs.lintegral_eq`: the DLR equation.
* `TauCeti.Probability.IsInfiniteGibbs.lintegral_eq_pointMeasure`: the DLR equation for
  measurable functions on point measures.
* `TauCeti.Probability.IsInfiniteGibbs.ae_lintegral_dlrWeight_ne_zero_and_ne_top`: the
  normalization `Z_Δ(γ)` is almost surely positive and finite.
* `TauCeti.Probability.IsInfiniteGibbs.ae_isSimple`: on a σ-compact standard Borel group
  with nonzero reference measure, almost every configuration is simple.

## References

* D. Dereudre, Introduction to the theory of Gibbs point processes, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  Definition 5.8 and (5.18)–(5.19), p. 199.

The definition is adapted from `MSSS/GibbsPointProcesses/InfiniteVolume.lean` of B. Braams,
`lean-MSSS`, <https://github.com/bjbraams/lean-MSSS>.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti.Probability

variable {G : Type*} [PseudoMetricSpace G] [MeasureSpace G] [BorelSpace G] [AddGroup G]
  [IsTopologicalAddGroup G]

/-- `P` is an *infinite-volume Gibbs measure* for the activity `z`, the inverse temperature `β`
and energy `H` with cutoff radius `R`: a probability measure on point measures invariant under
translations that satisfies the DLR equation in every bounded measurable set `Δ` of positive
volume, for every measurable `F ≥ 0`. In the equation the points of `γ` in `Δ` are replaced by a
finite set `y`, whose law has density proportional to
`dlrWeight z β H Δ y (localConfig γ (cthickening R Δ))` with respect to the Poisson reference law
`poissonConfigLaw volume Δ`. -/
def IsInfiniteGibbs (P : Measure (PointMeasure G)) (z : ℝ≥0) (β R : ℝ)
    (H : Finset G → WithTop ℝ) : Prop :=
  IsProbabilityMeasure P ∧ VAddInvariantMeasure G (PointMeasure G) P ∧
    ∀ Δ : Set G, MeasurableSet Δ → Bornology.IsBounded Δ → 0 < volume Δ →
      ∀ F : Measure G → ℝ≥0∞, Measurable F →
        ∫⁻ γ, F (γ : Measure G) ∂P = ∫⁻ γ,
          (∫⁻ y, F ((∑ ξ ∈ y, Measure.dirac ξ) + (γ : Measure G).restrict Δᶜ) *
              dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
                ∂poissonConfigLaw volume Δ) /
            ∫⁻ y, dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
              ∂poissonConfigLaw volume Δ ∂P

variable {P : Measure (PointMeasure G)} {z : ℝ≥0} {β R : ℝ} {H : Finset G → WithTop ℝ}

/-- The definition of an infinite-volume Gibbs measure, unfolded. -/
theorem isInfiniteGibbs_iff : IsInfiniteGibbs P z β R H ↔
    IsProbabilityMeasure P ∧ VAddInvariantMeasure G (PointMeasure G) P ∧
      ∀ Δ : Set G, MeasurableSet Δ → Bornology.IsBounded Δ → 0 < volume Δ →
        ∀ F : Measure G → ℝ≥0∞, Measurable F →
          ∫⁻ γ, F (γ : Measure G) ∂P = ∫⁻ γ,
            (∫⁻ y, F ((∑ ξ ∈ y, Measure.dirac ξ) + (γ : Measure G).restrict Δᶜ) *
                dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
                  ∂poissonConfigLaw volume Δ) /
              ∫⁻ y, dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
                ∂poissonConfigLaw volume Δ ∂P :=
  Iff.rfl

namespace IsInfiniteGibbs

/-- An infinite-volume Gibbs measure is a probability measure. -/
theorem isProbabilityMeasure (hP : IsInfiniteGibbs P z β R H) : IsProbabilityMeasure P :=
  hP.1

/-- An infinite-volume Gibbs measure is stationary: it is invariant under translations. -/
theorem vaddInvariantMeasure (hP : IsInfiniteGibbs P z β R H) :
    VAddInvariantMeasure G (PointMeasure G) P :=
  hP.2.1

/-- **The DLR equation** of an infinite-volume Gibbs measure in a bounded measurable set `Δ` of
positive volume. -/
theorem lintegral_eq (hP : IsInfiniteGibbs P z β R H) {Δ : Set G} (hΔ : MeasurableSet Δ)
    (hb : Bornology.IsBounded Δ) (hpos : 0 < volume Δ) {F : Measure G → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ γ, F (γ : Measure G) ∂P = ∫⁻ γ,
      (∫⁻ y, F ((∑ ξ ∈ y, Measure.dirac ξ) + (γ : Measure G).restrict Δᶜ) *
          dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
            ∂poissonConfigLaw volume Δ) /
        ∫⁻ y, dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
          ∂poissonConfigLaw volume Δ ∂P :=
  hP.2.2 Δ hΔ hb hpos F hF

/-- The DLR equation for measurable functions on point measures in a bounded measurable
set `Δ` of positive volume. -/
theorem lintegral_eq_pointMeasure (hP : IsInfiniteGibbs P z β R H) {Δ : Set G}
    (hΔ : MeasurableSet Δ) (hb : Bornology.IsBounded Δ) (hpos : 0 < volume Δ)
    {F : PointMeasure G → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ γ, F γ ∂P = ∫⁻ γ,
      (∫⁻ y, F (PointMeasure.ofFinset y + γ.restrict Δᶜ) *
          dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
            ∂poissonConfigLaw volume Δ) /
        ∫⁻ y, dlrWeight z β H Δ y ((γ : Measure G).localConfig (Metric.cthickening R Δ))
          ∂poissonConfigLaw volume Δ ∂P := by
  have hcomp : Measurable[MeasurableSpace.comap PointMeasure.toMeasure inferInstance] F := by
    rwa [← PointMeasure.measurableSpace_eq_comap]
  obtain ⟨f, hf, rfl⟩ := hcomp.exists_eq_measurable_comp
  simpa [Function.comp_def] using hP.lintegral_eq hΔ hb hpos hf

/-- For an infinite-volume Gibbs measure, the normalization of the DLR weight in a bounded
measurable set `Δ` of positive volume is almost surely positive and finite. -/
theorem ae_lintegral_dlrWeight_ne_zero_and_ne_top (hP : IsInfiniteGibbs P z β R H) {Δ : Set G}
    (hΔ : MeasurableSet Δ) (hb : Bornology.IsBounded Δ) (hpos : 0 < volume Δ) :
    ∀ᵐ (γ : PointMeasure G) ∂P, (∫⁻ y, dlrWeight z β H Δ y
        ((γ : Measure G).localConfig (Metric.cthickening R Δ)) ∂poissonConfigLaw volume Δ) ≠ 0 ∧
      (∫⁻ y, dlrWeight z β H Δ y
        ((γ : Measure G).localConfig (Metric.cthickening R Δ)) ∂poissonConfigLaw volume Δ) ≠ ∞ := by
  have := hP.isProbabilityMeasure
  set Z : PointMeasure G → ℝ≥0∞ := fun γ ↦ ∫⁻ y, dlrWeight z β H Δ y
    ((γ : Measure G).localConfig (Metric.cthickening R Δ)) ∂poissonConfigLaw volume Δ
  have hone : ∫⁻ γ, Z γ / Z γ ∂P = 1 := by
    simpa [Z] using (hP.lintegral_eq hΔ hb hpos (F := fun _ ↦ 1) measurable_const).symm
  -- The quotients are at most `1` and have mean `1`, so they are almost surely `1`.
  have heq : (fun γ ↦ Z γ / Z γ) =ᵐ[P] fun _ ↦ 1 :=
    ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ ↦ ENNReal.div_self_le_one)
      (by simp [hone]) aemeasurable_const (by simp [hone])
  filter_upwards [heq] with γ h1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show Z γ = 0 from h, ENNReal.zero_div] at h1
    simp at h1
  · rw [show Z γ = ∞ from h, ENNReal.div_top] at h1
    simp at h1

/-- Almost every configuration of an infinite-volume Gibbs measure has only simple points in a
given bounded measurable set `Δ` of positive volume. -/
private theorem ae_isSimple_restrict [StandardBorelSpace G] [SigmaCompactSpace G]
    (hP : IsInfiniteGibbs P z β R H) {Δ : Set G} (hΔ : MeasurableSet Δ)
    (hb : Bornology.IsBounded Δ) (hpos : 0 < volume Δ) : ∀ᵐ γ ∂P, (γ.restrict Δ).IsSimple := by
  have hE : MeasurableSet {γ : PointMeasure G | ¬(γ.restrict Δ).IsSimple} :=
    (PointMeasure.measurableSet_setOf_isSimple.preimage (PointMeasure.measurable_restrict hΔ)).compl
  -- Replacing the points in `Δ` by a finite set leaves no multiple point there.
  have hnot (y : Finset G) (γ : PointMeasure G) :
      PointMeasure.ofFinset y + γ.restrict Δᶜ ∉ {ξ | ¬(ξ.restrict Δ).IsSimple} := by
    rw [mem_ofPred, not_not, PointMeasure.restrict_add, PointMeasure.restrict_restrict _ hΔ,
      inter_compl_self, PointMeasure.restrict_empty, add_zero]
    exact (PointMeasure.isSimple_ofFinset y).restrict Δ
  have h0 := hP.lintegral_eq_pointMeasure hΔ hb hpos (measurable_one.indicator hE)
  rw [ae_iff, ← lintegral_indicator_one hE]
  simpa only [indicator_of_notMem (hnot _ _), zero_mul, lintegral_zero, ENNReal.zero_div] using h0

/-- On a σ-compact standard Borel group with nonzero reference measure, almost every
configuration of an infinite-volume Gibbs measure has no multiple points. -/
theorem ae_isSimple [StandardBorelSpace G] [SigmaCompactSpace G] [NeZero (volume : Measure G)]
    (hP : IsInfiniteGibbs P z β R H) : ∀ᵐ γ ∂P, γ.IsSimple := by
  obtain ⟨N, hN⟩ := exists_pos_ball (0 : G) (NeZero.ne (volume : Measure G))
  have hU : ⋃ n : ℕ, Metric.ball (0 : G) (max N n : ℕ) = univ := by
    apply eq_univ_of_univ_subset
    rw [← Metric.iUnion_ball_nat (0 : G)]
    exact iUnion_mono fun n ↦ Metric.ball_subset_ball (by gcongr; exact le_max_right N n)
  have h (n : ℕ) : ∀ᵐ γ ∂P, (γ.restrict (Metric.ball 0 (max N n : ℕ))).IsSimple :=
    hP.ae_isSimple_restrict Metric.isOpen_ball.measurableSet Metric.isBounded_ball
      (hN.trans_le (measure_mono (Metric.ball_subset_ball (by gcongr; exact le_max_left N n))))
  filter_upwards [ae_all_iff.2 h] with γ hγ
  exact (PointMeasure.isSimple_iff_forall_restrict hU).2 hγ

end IsInfiniteGibbs

end TauCeti.Probability
