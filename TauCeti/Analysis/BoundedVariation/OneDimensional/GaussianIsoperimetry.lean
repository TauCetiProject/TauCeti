/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.Weighted
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import TauCeti.Analysis.BoundedVariation.OneDimensional.Structure
import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
import TauCeti.Probability.Distributions.Gaussian.IntervalShift
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Order.OpenInterval

/-!
# The Gaussian isoperimetric inequality on the line

Write `γ = gaussianReal 0 1` for the standard Gaussian measure on `ℝ`, `φ` for its density, `Φ`
for its distribution function and `I = φ ∘ Φ⁻¹` for the Gaussian isoperimetric function
(`TauCeti.Probability.gaussianIsoperimetricProfile`). Every Lebesgue-measurable `s ⊆ ℝ` satisfies

`P_γ(s) ≥ I(γ(s))`

(`TauCeti.Real.ofReal_gaussianIsoperimetricProfile_le_gaussianPerimeter`), with equality exactly
when `γ(s)` is `0` or `1`, or `s` agrees almost everywhere with a half-line `(-∞, c)` or `(c, ∞)`
(`TauCeti.Real.gaussianPerimeter_eq_ofReal_gaussianIsoperimetricProfile_iff`). This is the
one-dimensional case of the Gaussian isoperimetric theorem, the base case of its proof in higher
dimensions by Ehrhard symmetrisation, which replaces the sections of a set along lines by
half-lines.

## Proof

If `P_γ(s) < ∞`, then `s` has locally finite perimeter, so `s` agrees almost everywhere with an
open set `W` whose components, open intervals, have pairwise disjoint closures and whose frontier
is the essential boundary of `s`
(`TauCeti.Real.exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter`).
Hence `P_γ(s) = Σ_{t ∈ ∂W} φ(t)` (`TauCeti.Real.gaussianPerimeter_eq_tsum_essentialBoundary`) is
at least the sum, over the components `C` of `W`, of `Σ_{t ∈ ∂C} φ(t)`. A half-line `(-∞, b)` or
`(b, ∞)` has `Σ_{t ∈ ∂C} φ(t) = φ(b) = I(γ(C))`, and a bounded interval `(a, b)` has
`φ(a) + φ(b) > I(γ(C))` by the interval-shifting inequality
(`TauCeti.Probability.gaussianIsoperimetricProfile_cdf_sub_cdf_lt`). Countable subadditivity of `I`
(`TauCeti.Probability.ofReal_gaussianIsoperimetricProfile_tsum_le`) then gives
`I(γ(W)) ≤ Σ_C I(γ(C)) ≤ P_γ(s)`. In the case of equality no component is bounded, and by strict
subadditivity (`TauCeti.Probability.ofReal_gaussianIsoperimetricProfile_tsum_lt`) there is only
one component when `0 < γ(s) < 1`, so `W` is a half-line.

This proof replaces the induction on the number of bounded components of
Cianchi–Fusco–Maggi–Pratelli by the subadditivity of `I` over the components.

## References

* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, *On the isoperimetric deficit in Gauss space*,
  American Journal of Mathematics 133 (2011), 131–186; preprint on cvgmt (paper 1587),
  Proposition 3.1.
* V. N. Sudakov, B. S. Tsirelson, *Extremal properties of half-spaces for spherically invariant
  measures*, Zap. Nauchn. Sem. LOMI 41 (1974), 14–24.
* C. Borell, *The Brunn–Minkowski inequality in Gauss space*, Invent. Math. 30 (1975), 207–216.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter ConnectedComponents
open scoped ENNReal

namespace TauCeti.Real

open TauCeti.Probability

variable {s W : Set ℝ}

/-- A bounded open interval `(a, b)` has `I(γ(a, b)) < φ(a) + φ(b)`. -/
private theorem ofReal_gaussianIsoperimetricProfile_lt_tsum_frontier_Ioo {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal (gaussianIsoperimetricProfile ((gaussianReal 0 1).real (Ioo a b))) <
      ∑' t : frontier (Ioo a b), ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
  rw [frontier_Ioo hab, show ({a, b} : Set ℝ) = ((({a, b} : Finset ℝ)) : Set ℝ) by simp,
    Finset.tsum_subtype' ({a, b} : Finset ℝ) fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t),
    Finset.sum_pair hab.ne, ← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _),
    measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hab.le subset_rfl Ioo_subset_Icc_self]
  refine (ENNReal.ofReal_lt_ofReal_iff (add_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
    (gaussianPDFReal_pos _ _ _ one_ne_zero))).2 ?_
  simpa using gaussianIsoperimetricProfile_cdf_sub_cdf_lt a b

/-- A nonempty open interval `W ⊆ ℝ` has `I(γ(W)) ≤ Σ_{t ∈ ∂W} φ(t)`, strictly if `W` is
bounded. -/
private theorem ofReal_gaussianIsoperimetricProfile_le_tsum_frontier_of_isPreconnected
    (ho : IsOpen W) (hc : IsPreconnected W) (hne : W.Nonempty) :
    ENNReal.ofReal (gaussianIsoperimetricProfile ((gaussianReal 0 1).real W)) ≤
        ∑' t : frontier W, ENNReal.ofReal (gaussianPDFReal 0 1 t) ∧
      (BddBelow W → BddAbove W →
        ENNReal.ofReal (gaussianIsoperimetricProfile ((gaussianReal 0 1).real W)) <
          ∑' t : frontier W, ENNReal.ofReal (gaussianPDFReal 0 1 t)) := by
  by_cases hb : BddBelow W <;> by_cases ha : BddAbove W
  · have h := hc.eq_Ioo_csInf_csSup_of_isOpen ho hne hb ha
    obtain ⟨x, hx⟩ := hne
    rw [h] at hx ⊢
    have hlt := ofReal_gaussianIsoperimetricProfile_lt_tsum_frontier_Ioo (hx.1.trans hx.2)
    exact ⟨hlt.le, fun _ _ => hlt⟩
  · refine ⟨le_of_eq ?_, fun _ h => absurd h ha⟩
    rw [hc.eq_Ioi_csInf_of_isOpen ho hb ha, frontier_Ioi, tsum_singleton (f := fun t =>
      ENNReal.ofReal (gaussianPDFReal 0 1 t)), measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
    simp [gaussianPDFReal_zero_neg]
  · refine ⟨le_of_eq ?_, fun h _ => absurd h hb⟩
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [hc.eq_Iio_csSup_of_isOpen ho hb ha, frontier_Iio, tsum_singleton (f := fun t =>
      ENNReal.ofReal (gaussianPDFReal 0 1 t)), measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
      gaussianIsoperimetricProfile_cdf]
  · refine ⟨?_, fun h _ => absurd h hb⟩
    simp [hc.eq_univ_of_unbounded hb ha]

/-- The Gaussian measure of an open set `W ⊆ ℝ` is the sum of the Gaussian measures of its
components, which are open, and if distinct components have disjoint closures, the sum of `f`
over the frontier of `W` is at least the sum over the frontiers of the components. -/
private theorem measure_eq_tsum_and_tsum_frontier_le (ho : IsOpen W)
    (hd : Pairwise fun c d : ConnectedComponents W =>
      Disjoint (closure c.carrierIn) (closure d.carrierIn)) (f : ℝ → ℝ≥0∞) :
    (∀ c : ConnectedComponents W, IsOpen c.carrierIn) ∧
      gaussianReal 0 1 W = ∑' c : ConnectedComponents W, gaussianReal 0 1 c.carrierIn ∧
      ∑' c : ConnectedComponents W, ∑' t : frontier c.carrierIn, f t ≤ ∑' t : frontier W, f t := by
  have hco (c : ConnectedComponents W) : IsOpen c.carrierIn := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [carrierIn_mk]
    exact ho.connectedComponentIn
  have hfr (c : ConnectedComponents W) : frontier c.carrierIn ⊆ frontier W := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [carrierIn_mk, ho.frontier_eq]
    exact fun t ht => ⟨closure_mono (connectedComponentIn_subset _ _) ht.1,
      frontier_connectedComponentIn_subset_compl ho x ht⟩
  have : Countable (ConnectedComponents W) :=
    pairwise_disjoint_carrierIn.countable_of_isOpen_disjoint hco carrierIn_nonempty
  refine ⟨hco, ?_, ?_⟩
  · conv_lhs => rw [← iUnion_carrierIn (s := W)]
    exact measure_iUnion pairwise_disjoint_carrierIn fun c => (hco c).measurableSet
  · rw [← tsum_iUnion fun c _ d _ hcd =>
      (hd hcd).mono frontier_subset_closure frontier_subset_closure]
    exact tsum_mono_subtype f (iUnion_subset hfr)

/-- **The Gaussian isoperimetric inequality for open subsets of the line.** If distinct
components of an open set `W ⊆ ℝ` have disjoint closures, then `I(γ(W)) ≤ Σ_{t ∈ ∂W} φ(t)`. -/
private theorem ofReal_gaussianIsoperimetricProfile_le_tsum_frontier (ho : IsOpen W)
    (hd : Pairwise fun c d : ConnectedComponents W =>
      Disjoint (closure c.carrierIn) (closure d.carrierIn)) :
    ENNReal.ofReal (gaussianIsoperimetricProfile ((gaussianReal 0 1).real W)) ≤
      ∑' t : frontier W, ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
  obtain ⟨hco, hmeas, hfr⟩ :=
    measure_eq_tsum_and_tsum_frontier_le ho hd fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)
  rw [measureReal_def, hmeas]
  refine ((ofReal_gaussianIsoperimetricProfile_tsum_le _).trans
    (tsum_le_tsum fun c => ?_)).trans hfr
  exact (ofReal_gaussianIsoperimetricProfile_le_tsum_frontier_of_isPreconnected (hco c)
    (isPreconnected_carrierIn c) (carrierIn_nonempty c)).1

/-- **Equality for open subsets of the line.** If distinct components of an open set `W ⊆ ℝ` have
disjoint closures, `0 < γ(W) < 1` and `I(γ(W)) = Σ_{t ∈ ∂W} φ(t)`, then `W` is a half-line. -/
private theorem exists_eq_Iio_or_eq_Ioi_of_tsum_frontier_eq (ho : IsOpen W)
    (hd : Pairwise fun c d : ConnectedComponents W =>
      Disjoint (closure c.carrierIn) (closure d.carrierIn))
    (h0 : gaussianReal 0 1 W ≠ 0) (h1 : gaussianReal 0 1 W ≠ 1)
    (heq : ∑' t : frontier W, ENNReal.ofReal (gaussianPDFReal 0 1 t) =
      ENNReal.ofReal (gaussianIsoperimetricProfile ((gaussianReal 0 1).real W))) :
    ∃ c, W = Iio c ∨ W = Ioi c := by
  obtain ⟨hco, hmeas, hfr⟩ :=
    measure_eq_tsum_and_tsum_frontier_le ho hd fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)
  have hcomp (c : ConnectedComponents W) :=
    ofReal_gaussianIsoperimetricProfile_le_tsum_frontier_of_isPreconnected (hco c)
      (isPreconnected_carrierIn c) (carrierIn_nonempty c)
  -- The chain `I(γ(W)) ≤ Σ_C I(γ(C)) ≤ Σ_C Σ_{∂C} φ ≤ Σ_{∂W} φ` has equal ends.
  have hA := ofReal_gaussianIsoperimetricProfile_tsum_le fun c : ConnectedComponents W =>
    gaussianReal 0 1 c.carrierIn
  rw [← hmeas, ← measureReal_def] at hA
  have hB := tsum_le_tsum fun c => (hcomp c).1
  have hP : ∑' t : frontier W, ENNReal.ofReal (gaussianPDFReal 0 1 t) ≠ ⊤ :=
    heq ▸ ENNReal.ofReal_ne_top
  -- No component is bounded: a bounded one would make the middle inequality strict.
  have hunb (c : ConnectedComponents W) (hb : BddBelow c.carrierIn) :
      ¬BddAbove c.carrierIn := fun ha =>
    (hA.trans_lt ((ENNReal.tsum_lt_tsum (ne_top_of_le_ne_top hP (hB.trans hfr))
      (fun c => (hcomp c).1) ((hcomp c).2 hb ha)).trans_le hfr)).ne heq.symm
  -- There is only one component: two would make the first inequality strict.
  have hone (c d : ConnectedComponents W) : c = d := by
    by_contra hcd
    have hpos (c : ConnectedComponents W) : gaussianReal 0 1 c.carrierIn ≠ 0 := fun h =>
      (hco c).measure_ne_zero volume (carrierIn_nonempty c)
        (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    have hlt := ofReal_gaussianIsoperimetricProfile_tsum_lt (hmeas ▸ prob_le_one) hcd (hpos c)
      (hpos d)
    rw [← hmeas, ← measureReal_def] at hlt
    exact (hlt.trans_le (hB.trans hfr)).ne heq.symm
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h0
  have hW : W = (ConnectedComponents.mk (⟨x, hx⟩ : W)).carrierIn := by
    conv_lhs => rw [← iUnion_carrierIn (s := W)]
    exact (iUnion_subset fun c => (hone c _).symm ▸ subset_rfl).antisymm (subset_iUnion _ _)
  have hc : IsPreconnected W := hW ▸ isPreconnected_carrierIn _
  by_cases hb : BddBelow W <;> by_cases ha : BddAbove W
  · exact (hunb _ (by rwa [← hW]) (by rwa [← hW])).elim
  · exact ⟨_, Or.inr (hc.eq_Ioi_csInf_of_isOpen ho hb ha)⟩
  · exact ⟨_, Or.inl (hc.eq_Iio_csSup_of_isOpen ho hb ha)⟩
  · exact absurd (by rw [hc.eq_univ_of_unbounded hb ha, measure_univ]) h1

/-- A set of finite Gaussian perimeter on the line agrees almost everywhere with an open set `W`
whose components have pairwise disjoint closures and whose Gaussian perimeter is
`Σ_{t ∈ ∂W} φ(t)`. -/
private theorem exists_isOpen_of_gaussianPerimeter_ne_top (hs : NullMeasurableSet s)
    (h : gaussianPerimeter s ≠ ⊤) :
    ∃ W : Set ℝ, IsOpen W ∧
      (Pairwise fun c d : ConnectedComponents W =>
        Disjoint (closure c.carrierIn) (closure d.carrierIn)) ∧
      gaussianPerimeter s = ∑' t : frontier W, ENNReal.ofReal (gaussianPDFReal 0 1 t) ∧
      s =ᵐ[volume] W := by
  rw [gaussianPerimeter_eq_tsum_essentialBoundary hs] at h ⊢
  -- Finite Gaussian perimeter: on a ball, `φ` is bounded below, so `∂ᵉs` meets it finitely.
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ⊤ := by
    intro K hK _
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    refine ⟨⟨Metric.ball 0 R, Metric.isOpen_ball⟩, hR, ?_⟩
    rw [perimeter_eq_encard_essentialBoundary_inter hs]
    obtain ⟨m, hm, hmφ⟩ := (isCompact_closedBall (0 : ℝ) R).exists_forall_le'
      (contDiff_gaussianPDFReal 0 1 (n := 0)).continuous.continuousOn
      fun x _ => gaussianPDFReal_pos 0 1 x one_ne_zero
    refine ENat.toENNReal_ne_top.2 <| Set.encard_ne_top_iff.2
      (((ENNReal.finite_const_le_of_tsum_ne_top h (ENNReal.ofReal_pos.2 hm).ne').image
        Subtype.val).subset ?_)
    rintro t ⟨ht, htU⟩
    exact ⟨⟨t, ht⟩, ENNReal.ofReal_le_ofReal (hmφ t (Metric.ball_subset_closedBall htU)), rfl⟩
  obtain ⟨W, ho, hd, hfr, -, hae⟩ :=
    exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter hs hfin
  simp only [Opens.coe_top, inter_univ] at hfr hae
  refine ⟨W, ho, fun c d hcd => ?_, by rw [hfr], hae⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  rw [carrierIn_mk, carrierIn_mk]
  exact hd x y fun h => hcd (carrierIn_injective (by rw [carrierIn_mk, carrierIn_mk, h]))

/-- **The Gaussian isoperimetric inequality on the line.** Every Lebesgue-measurable `s ⊆ ℝ` has
Gaussian perimeter at least `I(γ(s))`, where `γ` is the standard Gaussian measure and `I` the
Gaussian isoperimetric function. -/
theorem ofReal_gaussianIsoperimetricProfile_le_gaussianPerimeter (hs : NullMeasurableSet s) :
    ENNReal.ofReal (gaussianIsoperimetricProfile ((gaussianReal 0 1).real s)) ≤
      gaussianPerimeter s := by
  rcases eq_or_ne (gaussianPerimeter s) ⊤ with h | h
  · rw [h]
    exact le_top
  obtain ⟨W, ho, hd, hP, hae⟩ := exists_isOpen_of_gaussianPerimeter_ne_top hs h
  rw [hP, measureReal_congr ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hae)]
  exact ofReal_gaussianIsoperimetricProfile_le_tsum_frontier ho hd

/-- **Equality in the Gaussian isoperimetric inequality on the line.** A Lebesgue-measurable
`s ⊆ ℝ` has Gaussian perimeter `I(γ(s))` exactly when `γ(s)` is `0` or `1`, or `s` agrees almost
everywhere with a half-line `(-∞, c)` or `(c, ∞)`. -/
theorem gaussianPerimeter_eq_ofReal_gaussianIsoperimetricProfile_iff (hs : NullMeasurableSet s) :
    gaussianPerimeter s = ENNReal.ofReal (gaussianIsoperimetricProfile ((gaussianReal 0 1).real s))
      ↔ gaussianReal 0 1 s = 0 ∨ gaussianReal 0 1 s = 1 ∨
        ∃ c, s =ᵐ[volume] Iio c ∨ s =ᵐ[volume] Ioi c := by
  have hac := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hac' := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  constructor
  · intro heq
    by_cases h0 : gaussianReal 0 1 s = 0
    · exact Or.inl h0
    by_cases h1 : gaussianReal 0 1 s = 1
    · exact Or.inr (Or.inl h1)
    obtain ⟨W, ho, hd, hP, hae⟩ :=
      exists_isOpen_of_gaussianPerimeter_ne_top hs (heq ▸ ENNReal.ofReal_ne_top)
    have hγ : gaussianReal 0 1 s = gaussianReal 0 1 W := measure_congr (hac.ae_le hae)
    obtain ⟨c, hc | hc⟩ := exists_eq_Iio_or_eq_Ioi_of_tsum_frontier_eq ho hd (hγ ▸ h0) (hγ ▸ h1)
      (by rw [← hP, heq, measureReal_def, measureReal_def, hγ])
    exacts [Or.inr (Or.inr ⟨c, Or.inl (hc ▸ hae)⟩), Or.inr (Or.inr ⟨c, Or.inr (hc ▸ hae)⟩)]
  · rintro (h0 | h1 | ⟨c, hc | hc⟩)
    · rw [gaussianPerimeter_congr_ae (ae_eq_empty.2 (hac' h0)), gaussianPerimeter_empty,
        measureReal_def, h0]
      simp
    · rw [gaussianPerimeter_congr_ae (ae_eq_univ.2 (hac' ((prob_compl_eq_zero_iff₀
        (hs.mono_ac hac)).2 h1))), gaussianPerimeter_univ, measureReal_def, h1]
      simp
    · have hIio : {x : ℝ | inner ℝ x (1 : ℝ) < c} = Iio c := by
        ext x
        simp
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      rw [gaussianPerimeter_congr_ae hc, measureReal_congr (hac.ae_le hc), ← hIio,
        gaussianPerimeter_setOf_inner_lt (by simp) c, hIio, measureReal_congr Iio_ae_eq_Iic,
        ← cdf_eq_real, gaussianIsoperimetricProfile_cdf]
    · have hIoi : {x : ℝ | c < inner ℝ x (1 : ℝ)} = Ioi c := by
        ext x
        simp
      rw [gaussianPerimeter_congr_ae hc, measureReal_congr (hac.ae_le hc), ← hIoi,
        gaussianPerimeter_setOf_lt_inner (by simp) c, hIoi,
        measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
      simp [gaussianPDFReal_zero_neg]

end TauCeti.Real
