/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Weak
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance

/-!
# Distortion is bounded by twice the transportation distance

Sturm's comparison for the unhalved Gromov–Wasserstein convention follows by bounding the change
in a pairwise distance by the sum of the two cross distances. Under the product of a probability
plan with itself each of these has the same seminorm as the original transportation cost. At
exponent infinity the bound becomes equality: gluing along the support of a near-optimal plan
provides a metric coupling with half the distortion as its cross-distance bound.

## References

* K.-T. Sturm, *The space of spaces: curvature bounds and gradient flows on the space of metric
  measure spaces*, arXiv:1208.0434, Proposition 2.6(i).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Changing both endpoints of a distance changes it by at most their two cross distances. -/
theorem IsMetricCoupling.edist_edist_le_add {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    (x x' : X) (y y' : Y) : edist (edist x x') (edist y y') ≤ f x y + f x' y' := by
  rw [ENNReal.edist_le_iff_le_add_right]
  constructor
  · have h := (hf.edist_left_le x x' y).trans
      (add_le_add_right (hf.le_add_edist_right x' y y') _)
    simpa [edist_comm y' y, add_comm, add_left_comm, add_assoc] using h
  · have h := (hf.edist_right_le x y y').trans
      (add_le_add_right (hf.le_edist_add_left x x' y') _)
    simpa [add_comm, add_left_comm, add_assoc] using h

variable [MeasurableSpace X] [MeasurableSpace Y]
  [OpensMeasurableSpace (X × X)] [OpensMeasurableSpace (Y × Y)] [OpensMeasurableSpace (X × Y)]

/-- The distortion of a probability plan between distance kernels is at most twice its
transportation cost in any metric coupling, for all exponents `1 ≤ p ≤ ∞`. -/
theorem gromovWassersteinDistortion_edist_le_two_mul_eLpNorm {f : X → Y → ℝ≥0∞}
    (hf : IsMetricCoupling f) (π : Measure (X × Y)) [IsProbabilityMeasure π] {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    gromovWassersteinDistortion p (fun z : X × X ↦ edist z.1 z.2)
      (fun z : Y × Y ↦ edist z.1 z.2) π ≤ 2 * eLpNorm (fun z : X × Y ↦ f z.1 z.2) p π := by
  let c : X × Y → ℝ≥0∞ := fun z ↦ f z.1 z.2
  have hc : AEStronglyMeasurable c π := hf.continuous.aestronglyMeasurable
  have hX : Measurable fun z : X × X ↦ edist z.1 z.2 := continuous_edist.measurable
  have hY : Measurable fun z : Y × Y ↦ edist z.1 z.2 := continuous_edist.measurable
  rw [gromovWassersteinDistortion_def]
  calc
    _ ≤ eLpNorm ((c ∘ Prod.fst) + (c ∘ Prod.snd)) p (π.prod π) := by
      apply eLpNorm_mono_eNorm _ (fun z ↦ ?_)
      · simp_rw [ENNReal.edist_eq_max]
        fun_prop
      · simpa only [eNorm_eq_self, Pi.add_apply, Function.comp_apply, c] using
          hf.edist_edist_le_add z.1.1 z.2.1 z.1.2 z.2.2
    _ ≤ eLpNorm (c ∘ Prod.fst) p (π.prod π) + eLpNorm (c ∘ Prod.snd) p (π.prod π) :=
      eLpNorm_add_le hp
    _ = _ := by
      rw [eLpNorm_comp_measurePreserving hc measurePreserving_fst,
        eLpNorm_comp_measurePreserving hc measurePreserving_snd, two_mul]

/-- Sturm's unhalved distortion distance for the extended distance kernels is bounded by twice
the transportation distance. A probability first marginal suffices. -/
theorem gromovWassersteinEDist_edist_le_two_mul_sturmEDist (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    gromovWassersteinEDist p μ (fun z : X × X ↦ edist z.1 z.2) ν (fun z : Y × Y ↦ edist z.1 z.2) ≤
      2 * sturmEDist p μ ν := by
  rw [← ENNReal.div_le_iff' two_ne_zero ENNReal.ofNat_ne_top]
  apply le_sturmEDist
  intro f hf π hπ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm]
  exact (gromovWassersteinEDist_le hπ _ _ _).trans
    (gromovWassersteinDistortion_edist_le_two_mul_eLpNorm hf π hp)

/-- For real-valued distance kernels on pseudometric spaces, the same comparison recovers
Sturm's original inequality, including the exponent infinity. -/
theorem gromovWassersteinEDist_dist_le_two_mul_sturmEDist {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [OpensMeasurableSpace (A × A)] [OpensMeasurableSpace (B × B)] [OpensMeasurableSpace (A × B)]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    gromovWassersteinEDist p μ (fun z : A × A ↦ dist z.1 z.2) ν (fun z : B × B ↦ dist z.1 z.2) ≤
      2 * sturmEDist p μ ν := by
  have he (x x' : A) (y y' : B) : edist (edist x x') (edist y y') =
      edist (dist x x') (dist y y') := by
    rw [← coe_nnreal_ennreal_nndist x x', ← coe_nnreal_ennreal_nndist y y', ENNReal.edist_coe]
    simpa only [coe_nndist] using (NNReal.isometry_coe (nndist x x') (nndist y y')).symm
  simpa only [gromovWassersteinEDist_def, gromovWassersteinDistortion_def, he] using
    gromovWassersteinEDist_edist_le_two_mul_sturmEDist μ ν hp

section Infinity

open Metric Set

variable {A B : Type*} [MetricSpace A] [MetricSpace B] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} {π : Measure (A × B)}

/-- A uniform essential bound on the pairwise distortion holds everywhere on the support of a
plan: each of the two continuous distance variables extends an almost-everywhere bound. -/
private theorem abs_dist_sub_dist_le_of_mem_support [SFinite π] {r : ℝ} (hr : 0 ≤ r)
    (hD : gromovWassersteinDistortion ∞ (fun z : A × A ↦ dist z.1 z.2)
      (fun z : B × B ↦ dist z.1 z.2) π ≤ ENNReal.ofReal r) (z z' : π.support) :
    |dist z.val.1 z'.val.1 - dist z.val.2 z'.val.2| ≤ r := by
  let d (u v : A × B) := |dist u.1 v.1 - dist u.2 v.2|
  have h : ∀ᵐ u ∂π, ∀ᵐ v ∂π, d u v ≤ r := by
    apply Measure.ae_ae_of_ae_prod (p := fun q ↦ d q.1 q.2 ≤ r)
    rw [gromovWassersteinDistortion_def] at hD
    filter_upwards [ae_le_eLpNormEssSup (μ := π.prod π)
      (f := fun q : (A × B) × (A × B) ↦ edist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2))] with q hq
    have H := hq.trans (eLpNormEssSup_le_eLpNorm_top.trans hD)
    simpa [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hr, d] using H
  have hc (v : A × B) : IsClosed {u | d u v ≤ r} :=
    isClosed_le (by dsimp [d]; fun_prop) continuous_const
  have hc' (u : A × B) : IsClosed {v | d u v ≤ r} :=
    isClosed_le (by dsimp [d]; fun_prop) continuous_const
  exact Measure.support_subset_of_isClosed (hc z'.val)
    (h.mono fun u hu ↦ Measure.support_subset_of_isClosed (hc' u) hu z'.property) z.property

variable [OpensMeasurableSpace A] [OpensMeasurableSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B]

/-- At a positive gluing radius, a probability coupling of distortion at most twice that radius
can be realized with all support pairs at the chosen cross distance. -/
private theorem sturmEDist_top_le_of_distortion_le [IsProbabilityMeasure π] (hπ : IsCoupling π μ ν)
    {r : ℝ} (hr : 0 < r) (hD : gromovWassersteinDistortion ∞ (fun z : A × A ↦ dist z.1 z.2)
      (fun z : B × B ↦ dist z.1 z.2) π ≤ ENNReal.ofReal (2 * r)) :
    sturmEDist ∞ μ ν ≤ ENNReal.ofReal r := by
  have : Nonempty π.support := (Measure.nonempty_support (NeZero.ne π)).to_subtype
  let L : π.support → A := fun u ↦ u.val.1
  let R : π.support → B := fun u ↦ u.val.2
  let _ := glueMetricApprox L R r hr (abs_dist_sub_dist_le_of_mem_support (by positivity) hD)
  have hl : Isometry (Sum.inl : A → A ⊕ B) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hr' : Isometry (Sum.inr : B → A ⊕ B) := Isometry.of_dist_eq fun _ _ ↦ rfl
  let f (a : A) (b : B) := edist (Sum.inl a : A ⊕ B) (.inr b)
  have hf : IsMetricCoupling f := IsMetricCoupling.of_isometry hl hr'
  refine (sturmEDist_le hf hπ ∞).trans ?_
  rw [eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [Measure.support_mem_ae (μ := π)] with u hu
  rw [eNorm_eq_self]
  change edist (Sum.inl u.1 : A ⊕ B) (.inr u.2) ≤ _
  rw [edist_dist]
  exact le_of_eq (congrArg ENNReal.ofReal (glueDist_glued_points L R r ⟨u, hu⟩))

/-- At exponent infinity the two distances differ by exactly the normalization factor two. -/
theorem gromovWassersteinEDist_dist_top_eq_two_mul_sturmEDist (μ : Measure A)
    [IsProbabilityMeasure μ] (ν : Measure B) :
    gromovWassersteinEDist ∞ μ (fun z : A × A ↦ dist z.1 z.2) ν (fun z : B × B ↦ dist z.1 z.2) =
      2 * sturmEDist ∞ μ ν := by
  refine le_antisymm (gromovWassersteinEDist_dist_le_two_mul_sturmEDist μ ν le_top) ?_
  apply le_gromovWassersteinEDist
  intro π hπ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  by_cases htop : δ = ∞
  · simp [htop]
  have hpos := ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt hδ)) htop
  have hD : gromovWassersteinDistortion ∞ (fun z : A × A ↦ dist z.1 z.2)
      (fun z : B × B ↦ dist z.1 z.2) π ≤ ENNReal.ofReal (2 * (δ.toReal / 2)) := by
    rw [show 2 * (δ.toReal / 2) = δ.toReal by ring, ENNReal.ofReal_toReal htop]
    exact hδ.le
  calc
    _ ≤ 2 * ENNReal.ofReal (δ.toReal / 2) :=
      mul_le_mul_right (sturmEDist_top_le_of_distortion_le hπ (half_pos hpos) hD) _
    _ = δ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          show 2 * (δ.toReal / 2) = δ.toReal by ring, ENNReal.ofReal_toReal htop]

end Infinity

end TauCeti
