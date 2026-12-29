/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate
public import TauCeti.Probability.PointProcess.Finite.DLR
import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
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
the closed `R`-thickening of `Δ`, and `Z_Δ(γ) = ∫ w_Δ(y | γ) π_Δ(dy)`. The parameter `R` is the
range of the energy: for a hereditary energy of finite range `R` the points of `γ` farther from
`Δ` do not change the weight (`TauCeti.Probability.dlrWeight_filter_cthickening`).

The laws are measures on `TauCeti.PointMeasure G`, whose elements may have multiple points. The
DLR equations exclude them: an infinite-volume Gibbs measure is carried by simple point measures.
The definition and the results are stated on an additive topological group `G` with a
pseudometric and a reference measure `volume`; the classical case is `G = ℝ^d`.

## Main definitions

* `TauCeti.Probability.IsInfiniteGibbs P z β R H`: `P` is an infinite-volume Gibbs measure.

## Main results

* `TauCeti.Probability.IsInfiniteGibbs.lintegral_eq`: the DLR equation.
* `TauCeti.Probability.IsInfiniteGibbs.ae_lintegral_dlrWeight_ne_zero_and_ne_top`: the
  normalization `Z_Δ(γ)` is almost surely positive and finite.
* `TauCeti.Probability.IsInfiniteGibbs.ae_isSimple`: an infinite-volume Gibbs measure is carried
  by simple point measures.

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
and the energy `H` of range `R`: a probability measure on point measures that is invariant under
translations and satisfies the DLR equation in every bounded measurable set `Δ` of positive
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
  obtain ⟨g, -, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq P fun γ ↦ Z γ / Z γ
  have hg1 : g =ᵐ[P] fun _ ↦ 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le
      (.of_forall fun γ ↦ (hgle γ).trans ENNReal.div_self_le_one) ?_ aemeasurable_const ?_
    · rw [← hgeq, hone]; exact ENNReal.one_ne_top
    · rw [← hgeq, hone]; simp
  filter_upwards [hg1] with γ hγ
  have h1 : 1 ≤ Z γ / Z γ := hγ ▸ hgle γ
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
  -- The DLR equation takes functions of measures, so extend the event to a set of measures.
  obtain ⟨B, hB, hBE⟩ : ∃ B : Set (Measure G), MeasurableSet B ∧
      (fun γ : PointMeasure G ↦ (γ : Measure G)) ⁻¹' B = {γ | ¬(γ.restrict Δ).IsSimple} := hE
  have hmem (γ : PointMeasure G) : (γ : Measure G) ∈ B ↔ ¬(γ.restrict Δ).IsSimple :=
    Set.ext_iff.1 hBE γ
  -- Replacing the points in `Δ` by a finite set of points leaves no multiple point there.
  have hnot (y : Finset G) (γ : PointMeasure G) :
      (∑ ξ ∈ y, Measure.dirac ξ) + (γ : Measure G).restrict Δᶜ ∉ B := by
    have h : (∑ ξ ∈ y, Measure.dirac ξ) + (γ : Measure G).restrict Δᶜ =
        (PointMeasure.ofFinset y + γ.restrict Δᶜ : PointMeasure G) := by simp
    rw [h, hmem, not_not, PointMeasure.restrict_add, PointMeasure.restrict_restrict _ hΔ,
      inter_compl_self, PointMeasure.restrict_empty, add_zero]
    exact (PointMeasure.isSimple_ofFinset y).restrict Δ
  have h0 := hP.lintegral_eq hΔ hb hpos (measurable_one.indicator hB)
  simp only [indicator_of_notMem (hnot _ _), zero_mul, lintegral_zero, ENNReal.zero_div] at h0
  rw [ae_iff, ← hBE, ← lintegral_indicator_one (hB.preimage PointMeasure.measurable_toMeasure),
    ← h0]
  rfl

/-- **Infinite-volume Gibbs measures are simple.** Almost every configuration of an
infinite-volume Gibbs measure has no multiple points. -/
theorem ae_isSimple [StandardBorelSpace G] [SigmaCompactSpace G] [NeZero (volume : Measure G)]
    (hP : IsInfiniteGibbs P z β R H) : ∀ᵐ γ ∂P, γ.IsSimple := by
  have hU : ⋃ n : ℕ, Metric.ball (0 : G) n = univ := Metric.iUnion_ball_nat 0
  -- The balls about `0` increase to the whole space, so all large ones have positive volume.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < volume (Metric.ball (0 : G) N) := by
    by_contra! h
    refine NeZero.ne (volume : Measure G) (Measure.measure_univ_eq_zero.1 ?_)
    rw [← hU]
    exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (h n)
  have h (n : ℕ) : ∀ᵐ γ ∂P, (γ.restrict (Metric.ball 0 (max N n : ℕ))).IsSimple :=
    hP.ae_isSimple_restrict Metric.isOpen_ball.measurableSet Metric.isBounded_ball
      (hN.trans_le (measure_mono (Metric.ball_subset_ball (by gcongr; exact le_max_left N n))))
  filter_upwards [ae_all_iff.2 h] with γ hγ
  refine PointMeasure.isSimple_def.2 fun x ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hU ▸ mem_univ x)
  have hx := PointMeasure.isSimple_def.1 (hγ n) x
  have hmem : x ∈ Metric.ball (0 : G) (max N n : ℕ) :=
    Metric.ball_subset_ball (by gcongr; exact le_max_right N n) hn
  rwa [PointMeasure.toMeasure_restrict, Measure.restrict_apply (measurableSet_singleton x),
    inter_eq_left.2 (singleton_subset_iff.2 hmem)] at hx

end IsInfiniteGibbs

end TauCeti.Probability
