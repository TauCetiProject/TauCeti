/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Gaussian
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
import TauCeti.Analysis.Real.Sqrt

/-!
# Gaussian bounds for reduced volume

The two kinetic comparisons for reduced distance give integral bounds for the reduced volume.
The upper bound is a Gaussian on the finite-distance component of the reference metric. A
uniform upper curvature bound and an upper kinetic comparison also give a lower bound in terms
of the earlier metric's volume of a reference ball. On a preconnected manifold, one-sided
curvature and metric bounds give an upper bound by the Gaussian mass of the terminal metric.
The lower Gaussian bound uses a complete terminal metric on a boundaryless manifold, with
joint continuity of the evolving metric and scalar curvature on the closed slab.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Metric Module Set
open scoped ContDiff Manifold ENNReal

namespace TauCeti.Manifold

section MeasurableComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

/-- A bound on reduced distance over a measurable set yields a lower bound on reduced volume
by that set's volume times the corresponding exponential weight. -/
theorem le_reducedVolume_of_reducedDistance_le_on {L : ℝ}
    {s : Set (WithMetric (g (T - τ)))} (hs : MeasurableSet s)
    (hL : ∀ x ∈ s, reducedDistance I g S T p x.ofWithMetric τ ≤ (L : EReal)) :
    ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (ENNReal.ofReal (Real.exp (-L)) * riemannianVolume I (WithMetric (g (T - τ))) s) ≤
      reducedVolume I g S T p τ := by
  classical
  apply (le_reducedVolume_of_reducedDistance_le
    (fun x ↦ if x ∈ s then (L : EReal) else ⊤) ?_).trans' ?_
  · intro x
    by_cases hx : x ∈ s
    · simpa only [ite_eq_left hx] using hL x hx
    · simp only [ite_eq_right hx, le_top]
  · apply mul_le_mul_right
    rw [← lintegral_indicator_const hs]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, ite_eq_left hx, ← EReal.coe_neg, EReal.exp_coe, le_rfl]
    · simp only [indicator_of_notMem hx, zero_le]

/-- A global lower bound on reduced distance controls reduced volume by an exponential
multiple of the total earlier volume. -/
theorem reducedVolume_le_of_const_le_reducedDistance {L : ℝ}
    (hL : ∀ x : M, (L : EReal) ≤ reducedDistance I g S T p x τ) :
    reducedVolume I g S T p τ ≤
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (ENNReal.ofReal (Real.exp (-L)) * riemannianVolume I (WithMetric (g (T - τ))) univ) := by
  simpa only [← EReal.coe_neg, EReal.exp_coe, lintegral_const] using
    reducedVolume_le_of_le_reducedDistance (fun _ ↦ (L : EReal)) (fun x ↦ hL x.ofWithMetric)

end MeasurableComparison

section Upper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

open Classical in
/-- A scalar-curvature lower bound and a lower kinetic bound control reduced volume by an
integral of a reference Gaussian. The integrand is zero at infinite reference distance. -/
theorem reducedVolume_le_gaussian_of_kinetic_comparison {K Q : ℝ} (hQ : 0 < Q)
    (hR : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, -K ≤ (g (T - s ^ 2)).scalarCurvature x)
    (hkin : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ ^ 2 ≤ Q * (g (T - s ^ 2)).inner x v v) :
    reducedVolume I g S T p τ ≤
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x : WithMetric (g (T - τ)),
          if edist p x.ofWithMetric = ⊤ then 0 else ENNReal.ofReal
            (Real.exp (K * τ / 3 - (edist p x.ofWithMetric).toReal ^ 2 / (4 * τ * Q)))
          ∂riemannianVolume I (WithMetric (g (T - τ))) := by
  by_cases hnonpos : τ ≤ 0
  · rw [reducedVolume_eq_zero_of_nonpos hnonpos]
    exact zero_le
  by_cases hbad : ¬ Icc (T - τ) T ⊆ S
  · rw [reducedVolume_eq_zero_of_not_subset hbad]
    exact zero_le
  have hτ : 0 < τ := lt_of_not_ge hnonpos
  have hslab : Icc (T - τ) T ⊆ S := not_not.mp hbad
  let L (x : WithMetric (g (T - τ))) : EReal := if edist p x.ofWithMetric = ⊤ then ⊤ else
    ((edist p x.ofWithMetric).toReal ^ 2 / (4 * τ * Q) - K * τ / 3 : ℝ)
  refine (reducedVolume_le_of_le_reducedDistance L ?_).trans ?_
  · intro x
    by_cases hx : edist p x.ofWithMetric = ⊤
    · simp only [L, ite_eq_left hx, reducedDistance_eq_top_of_edist_eq_top hx, le_rfl]
    · simpa only [L, ite_eq_right hx] using
        (le_reducedDistance_of_kinetic_comparison (p := p) (q := x.ofWithMetric)
          hτ hQ hslab hR hkin)
  · apply mul_le_mul_right
    apply lintegral_mono
    intro x
    by_cases hx : edist p x.ofWithMetric = ⊤
    · simp only [L, ite_eq_left hx, EReal.neg_top, EReal.exp_bot, le_rfl]
    · simp only [L, ite_eq_right hx, ← EReal.coe_neg, EReal.exp_coe, neg_sub, le_rfl]

end Upper

section Lower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

/-- On a reference ball, the scalar and upper kinetic bounds give a uniform lower
reduced-volume weight. The ball is measured at the earlier metric. -/
theorem eballVolume_le_reducedVolume_of_kinetic_comparison {K A r : ℝ} (hτ : 0 < τ)
    (hA : 0 ≤ A) (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hscalar : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, (g (T - s ^ 2)).scalarCurvature x ≤ K)
    (hkin : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v ≤ A * ‖v‖ ^ 2) :
    ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
      (ENNReal.ofReal (Real.exp (-(A * r ^ 2 / (4 * τ) + K * τ / 3))) *
        riemannianVolume I (WithMetric (g (T - τ)))
          (WithMetric.ofWithMetric ⁻¹' Metric.eball p (ENNReal.ofReal r))) ≤
      reducedVolume I g S T p τ := by
  by_cases hneg : r < 0
  · rw [ENNReal.ofReal_of_nonpos hneg.le, Metric.eball_zero, preimage_empty, measure_empty,
      mul_zero, mul_zero]
    exact zero_le
  apply le_reducedVolume_of_reducedDistance_le_on
    ((Metric.isOpen_eball.preimage WithMetric.continuous_ofWithMetric).measurableSet)
  intro x hx
  have hd : edist p x.ofWithMetric < ENNReal.ofReal r := by
    simpa only [mem_preimage, Metric.mem_eball, edist_comm] using hx
  have hfin := hd.trans ENNReal.ofReal_lt_top
  have hr := ENNReal.toReal_le_of_le_ofReal (le_of_not_gt hneg) hd.le
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  apply (reducedDistance_le_of_kinetic_comparison hτ hfin hg hscalar hslab hR hkin).trans
  exact EReal.coe_le_coe_iff.mpr (by gcongr)

end Lower

section TerminalMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T : ℝ} {p : M}

open WithMetric Bundle.ContMDiffRiemannianMetric

variable [PreconnectedSpace M]

private theorem terminal_mem_Ioo {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Ioo 0 (Real.sqrt τ)) :
    T - s ^ 2 ∈ Ioo (T - τ) T := by
  simpa only [Real.sq_sqrt hτ.le] using Real.mapsTo_sub_sq_Ioo (T := T) hs

private theorem reducedDistance_le_terminal [I.Boundaryless] [T3Space M] {τ c B : ℝ}
    (hcomplete : let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g T))) (hτ : 0 < τ)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hscalar : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, (g t).scalarCurvature x ≤ B)
    (hmetric : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v) (x : WithMetric (g T)) :
    let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    let d := dist x (toWithMetric (g T) p)
    reducedDistance I g S T p x.ofWithMetric τ ≤
      (((d / (Real.sqrt (4 * τ) * c⁻¹)) ^ 2 + B * τ / 3 : ℝ) : EReal) := by
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g T).inner, (g T).contMDiff, (g T).inner_eq⟩
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have : CompleteSpace M :=
    (riemannianIsometry (g T) : WithMetric (g T) ≃ᵢ M).completeSpace_iff.mp hcomplete
  let e := toWithMetric (g T)
  have hD := reducedDistance_le_of_kinetic_comparison (g := g) (A := c ^ 2)
    (p := p) (q := x.ofWithMetric) hτ (edist_lt_top _ _) hg hscalar Subset.rfl
    (fun _ hs ↦ hR _ (terminal_mem_Ioo hτ hs))
    (fun s hs y v ↦ by
      rw [(g T).norm_sq]
      exact hmetric _ (terminal_mem_Ioo hτ hs) y v)
  rw [reducedDistance_Icc_eq_of_subset hslab, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    ← (g T).toReal_riemannianEDist_toWithMetric_eq_dist,
    ← IsRiemannianManifold.dist_eq_toReal_riemannianEDist I, toWithMetric_ofWithMetric,
    dist_comm (e p) x] at hD
  refine hD.trans_eq ?_
  congr 1
  -- Keep the terminal base point and metric fixed when rewriting the radius.
  change c ^ 2 * dist x (e p) ^ 2 / (4 * τ) + B * τ / 3 =
    (dist x (e p) / (Real.sqrt (4 * τ) * c⁻¹)) ^ 2 + B * τ / 3
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow]
  field_simp

private theorem le_reducedDistance_terminal [T3Space M] {τ c B : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, -B ≤ (g t).scalarCurvature x)
    (hmetric : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v) (x : WithMetric (g T)) :
    let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    let d := dist x (toWithMetric (g T) p)
    (((d / (Real.sqrt (4 * τ) * c)) ^ 2 - B * τ / 3 : ℝ) : EReal) ≤
      reducedDistance I g S T p x.ofWithMetric τ := by
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g T).inner, (g T).contMDiff, (g T).inner_eq⟩
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := (TangentSpace I : M → Type _))
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let e := toWithMetric (g T)
  have hU := le_reducedDistance_of_kinetic_comparison (g := g)
    (p := p) (q := x.ofWithMetric) hτ (sq_pos_of_pos hc) hslab
    (fun _ hs ↦ hR _ (terminal_mem_Ioo hτ hs))
    (fun s hs y v ↦ by
      rw [(g T).norm_sq]
      exact hmetric _ (terminal_mem_Ioo hτ hs) y v)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    ← (g T).toReal_riemannianEDist_toWithMetric_eq_dist,
    ← IsRiemannianManifold.dist_eq_toReal_riemannianEDist I, toWithMetric_ofWithMetric,
    dist_comm (e p) x] at hU
  convert hU using 1
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]

private theorem ofReal_mul_gaussianMass [T3Space M] [LindelofSpace M] {τ : ℝ} (b a : ℝ) :
    let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    ENNReal.ofReal a * (g T).gaussianMass p τ b =
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x : WithMetric (g T), ENNReal.ofReal a * ENNReal.ofReal (Real.exp (-((dist x
          (toWithMetric (g T) p) / (Real.sqrt (4 * τ) * b)) ^ 2)))
        ∂riemannianVolume I (WithMetric (g T)) := by
  intro inst
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (g T).gaussianMass_def, mul_left_comm]

/-- Interior lower curvature and kinetic bounds give an upper Gaussian bound with a
separate factor `D` controlling volume distortion at the initial time. -/
public theorem reducedVolume_le_gaussianMass_of_relativeVolumeDensity_le [T3Space M]
    [LindelofSpace M] {τ c B D : ℝ} (hc : 0 < c)
    (hR : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, -B ≤ (g t).scalarCurvature x)
    (hmetric : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v)
    (hVol : ∀ x : M, relativeVolumeDensity (g T) (g (T - τ)) x ≤ D) :
    reducedVolume I g S T p τ ≤ ENNReal.ofReal (D * Real.exp (B * τ / 3)) *
      (g T).gaussianMass p τ c := by
  by_cases hnonpos : τ ≤ 0
  · rw [reducedVolume_eq_zero_of_nonpos hnonpos]
    exact zero_le
  by_cases hbad : ¬ Icc (T - τ) T ⊆ S
  · rw [reducedVolume_eq_zero_of_not_subset hbad]
    exact zero_le
  have hτ : 0 < τ := lt_of_not_ge hnonpos
  have hslab : Icc (T - τ) T ⊆ S := not_not.mp hbad
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  rw [reducedVolume_def, lintegral_riemannianVolume_eq_lintegral_relativeVolumeDensity_mul
    (g T) (g (T - τ)) (fun x ↦ EReal.exp (-reducedDistance I g S T p x τ))]
  rw [ofReal_mul_gaussianMass]
  refine mul_le_mul_right ?_ _
  apply lintegral_mono
  intro x
  dsimp only
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc]
  refine mul_le_mul (ENNReal.ofReal_le_ofReal (hVol _)) ?_ zero_le zero_le
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← sub_eq_add_neg, ← neg_sub, ← EReal.exp_coe, EReal.coe_neg]
  exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr
    (le_reducedDistance_terminal (p := p) hτ hc hslab hR hmetric x))

/-- An initial squared-norm upper bound supplies the volume distortion in the upper
Gaussian estimate. Curvature and kinetic bounds are needed only in the open slab. -/
public theorem reducedVolume_le_gaussianMass [T3Space M] [LindelofSpace M] {τ c B : ℝ}
    (hc : 0 < c)
    (hR : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, -B ≤ (g t).scalarCurvature x)
    (hmetric : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v)
    (hinit : ∀ (x : M) (v : TangentSpace I x),
      (g (T - τ)).inner x v v ≤ c ^ 2 * (g T).inner x v v) :
    reducedVolume I g S T p τ ≤ ENNReal.ofReal (c ^ finrank ℝ E * Real.exp (B * τ / 3)) *
      (g T).gaussianMass p τ c :=
  reducedVolume_le_gaussianMass_of_relativeVolumeDensity_le hc hR hmetric
    (fun x ↦ relativeVolumeDensity_le_pow_of_inner_le (g T) (g (T - τ)) hc.le (hinit x))

/-- With joint metric and scalar-curvature continuity on the closed slab and terminal
completeness, interior upper curvature and kinetic bounds give a lower Gaussian bound
with initial density bounded below by `D`. -/
public theorem gaussianMass_le_reducedVolume_of_le_relativeVolumeDensity
    [I.Boundaryless] [T3Space M] [LindelofSpace M] {τ c B D : ℝ}
    (hcomplete : let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g T))) (hτ : 0 < τ)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hscalar : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, (g t).scalarCurvature x ≤ B)
    (hmetric : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v)
    (hVolLow : ∀ x : M, D ≤ relativeVolumeDensity (g T) (g (T - τ)) x) :
    ENNReal.ofReal (D * Real.exp (-(B * τ / 3))) *
      (g T).gaussianMass p τ c⁻¹ ≤ reducedVolume I g S T p τ := by
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  rw [reducedVolume_def, lintegral_riemannianVolume_eq_lintegral_relativeVolumeDensity_mul
    (g T) (g (T - τ)) (fun x ↦ EReal.exp (-reducedDistance I g S T p x τ))]
  rw [ofReal_mul_gaussianMass]
  refine mul_le_mul_right ?_ _
  apply lintegral_mono
  intro x
  dsimp only
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc]
  refine mul_le_mul (ENNReal.ofReal_le_ofReal (hVolLow _)) ?_ zero_le zero_le
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    add_comm (-(B * τ / 3)), ← neg_add, ← EReal.exp_coe, EReal.coe_neg]
  exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr
    (reducedDistance_le_terminal (p := p) hcomplete hτ hg hscalar hslab hR hmetric x))

/-- An initial squared-norm lower bound supplies the volume distortion in the lower Gaussian
estimate for a complete terminal metric and jointly continuous metric and scalar curvature
on the closed slab. -/
public theorem gaussianMass_le_reducedVolume [I.Boundaryless] [T3Space M] [LindelofSpace M]
    {τ c B : ℝ}
    (hcomplete : let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g T))) (hτ : 0 < τ) (hc : 0 < c)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hscalar : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, (g t).scalarCurvature x ≤ B)
    (hmetric : ∀ t ∈ Ioo (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v)
    (hinit : ∀ (x : M) (v : TangentSpace I x),
      (g T).inner x v v ≤ c ^ 2 * (g (T - τ)).inner x v v) :
    ENNReal.ofReal (c⁻¹ ^ finrank ℝ E * Real.exp (-(B * τ / 3))) *
      (g T).gaussianMass p τ c⁻¹ ≤ reducedVolume I g S T p τ := by
  refine gaussianMass_le_reducedVolume_of_le_relativeVolumeDensity hcomplete hτ hg hscalar hslab
    hR hmetric ?_
  intro x
  rw [inv_pow, ← inv_relativeVolumeDensity (g (T - τ)) (g T) x]
  exact inv_le_inv₀ (pow_pos hc _) (relativeVolumeDensity_pos _ _ _) |>.mpr
    (relativeVolumeDensity_le_pow_of_inner_le (g (T - τ)) (g T) hc.le (hinit x))

end TerminalMetric

end TauCeti.Manifold
