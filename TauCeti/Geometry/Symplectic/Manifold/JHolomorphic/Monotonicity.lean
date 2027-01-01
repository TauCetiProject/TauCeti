/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Symplectic.JHolomorphic.Monotonicity
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Geometry.Symplectic.Manifold.Taming
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# The monotonicity lemma for pseudoholomorphic curves

Let `J` be a smooth almost complex structure on a finite-dimensional manifold `M` without boundary,
with a continuous Riemannian metric which need not be compatible with `J`, and let `K ⊆ M` be
compact. A `J`-holomorphic curve through a point of `K` has area at least `c r²` in the ball of
radius `r` around that point, for constants `c > 0` and `r₀ > 0` depending only on `M`, its metric,
`J` and `K`, and every `r ≤ r₀`, provided that it is proper over the ball and not constant near the
given point. This is the monotonicity lemma. It excludes long thin tentacles of small area, and is
used in this way in the compactness theory of pseudoholomorphic curves.

The curve is a `C¹` map `u` on an open set `U ⊆ ℂ`, pseudoholomorphic over the ball, and properness
is the compactness of the sets `{z ∈ U | dist (u z) (u z₀) ≤ t}`, `t < r`. A map from the Riemann
sphere is of this form, in the affine coordinate, when it sends `∞` outside the ball. The area is
measured in two ways:

* by the Riemannian density `‖∂ₛu‖²`
  (`TauCeti.exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_mfderiv_one_sq`);
* by the pullback density `σ(∂ₛu, ∂ₜu)` of a two-form `σ` taming `J` near `K`, the symplectic area
  when `σ` is symplectic
  (`TauCeti.SmoothTwoForm.exists_pos_forall_ofReal_mul_sq_le_setLIntegral_eval₂`).

Near a point of `M`, the estimate is the monotonicity lemma in a vector space,
`TauCeti.exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_fderiv_one_sq`, read in a chart: the
inverse chart is Lipschitz for the Riemannian distance, and the differential of the chart is
bounded. Finitely many charts cover `K`. A form taming `J` near `K` is uniformly positive on complex
lines over a compact neighbourhood of `K`, which gives the second statement.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Chapter 4 (the monotonicity lemma).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff NNReal TauCeti.ComplexManifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [PseudoMetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The monotonicity estimate `area ≥ ε r²`, `r ≤ ε`, for the pseudoholomorphic curves through the
point `x`. A single constant serves as the density and as the bound on the radii, so that the
estimate becomes weaker as `ε` decreases. -/
private def HasAreaGrowthAt (J : SmoothAlmostComplexStructure I M) (ε : ℝ) (x : M) : Prop :=
  ∀ ⦃U : Set ℂ⦄ ⦃u : ℂ → M⦄ ⦃z₀ : ℂ⦄ ⦃r : ℝ⦄, IsOpen U → ContMDiffOn 𝓘(ℝ, ℂ) I 1 u U → z₀ ∈ U →
    u z₀ = x → r ∈ Ioc 0 ε →
    (∀ z ∈ U, dist (u z) x < r →
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J u z) →
    (∀ t < r, IsCompact {z ∈ U | dist (u z) x ≤ t}) → (¬ ∀ᶠ z in 𝓝 z₀, u z = x) →
    ENNReal.ofReal (ε * r ^ 2) ≤
      ∫⁻ z in {z ∈ U | dist (u z) x < r}, ‖mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)‖ₑ ^ 2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem HasAreaGrowthAt.mono {J : SmoothAlmostComplexStructure I M} {ε ε' : ℝ} {x : M}
    (h : HasAreaGrowthAt J ε x) (hε : ε' ≤ ε) : HasAreaGrowthAt J ε' x :=
  fun _ _ _ _ hU hu hz₀ hx hr hhol hK hne ↦
    (ENNReal.ofReal_le_ofReal (by gcongr)).trans
      (h hU hu hz₀ hx ⟨hr.1, hr.2.trans hε⟩ hhol hK hne)

/-- On a small ball around `x₀` the chart at `x₀` is defined and takes values in a given closed
ball, its differential is bounded, and its inverse is Lipschitz. -/
private theorem exists_ball_extChartAt_bounds (x₀ : M) {δ : ℝ} (hδ : 0 < δ)
    (hδW : closedBall (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target) :
    ∃ Λ ≥ 1, ∃ D > 0, ∃ η > 0,
      (∀ y ∈ ball x₀ η, y ∈ (extChartAt I x₀).source ∧
        extChartAt I x₀ y ∈ closedBall (extChartAt I x₀ x₀) δ ∧
        ‖mvfderiv I (extChartAt I x₀) y‖ ≤ D) ∧
      ∀ y ∈ ball x₀ η, ∀ y' ∈ ball x₀ η,
        dist y y' ≤ Λ * ‖extChartAt I x₀ y - extChartAt I x₀ y'‖ := by
  set φ := extChartAt I x₀
  have hx₀ : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  obtain ⟨D, hD, hDb⟩ :=
    (isCompact_closedBall (φ x₀) δ).exists_pos_forall_norm_mvfderiv_extChartAt_le x₀ hδW
  obtain ⟨C, T, hT, hC⟩ := Manifold.locallyLipschitzOn_extChartAt_symm (I := I) x₀ hx₀
  rw [(isOpen_extChartAt_target x₀).nhdsWithin_eq hx₀] at hT
  have hN : ∀ᶠ y in 𝓝 x₀, y ∈ φ.source ∧ φ y ∈ T ∩ closedBall (φ x₀) δ :=
    (show ∀ᶠ y in 𝓝 x₀, y ∈ φ.source from extChartAt_source_mem_nhds x₀).and
      ((continuousAt_extChartAt x₀).eventually (inter_mem hT (closedBall_mem_nhds _ hδ)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  refine ⟨C + 1, by simp, D, hD, η, hη, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · obtain ⟨hys, -, hyδ⟩ := hball y hy
    exact ⟨hys, hyδ, hDb y ⟨hys, hyδ⟩⟩
  · have h := hC.dist_le_mul _ (hball y hy).2.1 _ (hball y' hy').2.1
    rw [φ.left_inv (hball y hy).1, φ.left_inv (hball y' hy').1, dist_eq_norm] at h
    exact h.trans (by gcongr; linarith)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The energy density of `u` read in a chart whose differential is bounded by `D` at `u z`. -/
private theorem enorm_fderiv_extChartAt_comp_sq_le {u : ℂ → M} {x₀ : M} {D : ℝ} {z : ℂ}
    (hD : 0 ≤ D) (hu : ContinuousAt u z) (hz : u z ∈ (extChartAt I x₀).source)
    (hDz : ‖mvfderiv I (extChartAt I x₀) (u z)‖ ≤ D) :
    ‖fderiv ℝ (extChartAt I x₀ ∘ u) z 1‖ₑ ^ 2 ≤
      ENNReal.ofReal (D ^ 2) * ‖mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow hD, ← mul_pow, hu.fderiv_extChartAt_comp_apply hz]
  gcongr
  refine ((mvfderiv I (extChartAt I x₀) (u z)).le_opENorm _).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hDz

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The monotonicity estimate for a curve lying in one chart, given the estimate `hmono` for its
coordinate expression. Here `Λ` is a Lipschitz constant of the inverse chart along the curve and
`D` bounds the differential of the chart. -/
private theorem ofReal_le_of_forall_mem_chart {x₀ : M} {c Λ D r : ℝ}
    {V : Set ℂ} {u : ℂ → M} {z₀ : ℂ} (hΛ : 0 < Λ) (hD : 0 < D) (hV : IsOpen V)
    (hu : ContinuousOn u V)
    (hch : ∀ z ∈ V, u z ∈ (extChartAt I x₀).source ∧ ‖mvfderiv I (extChartAt I x₀) (u z)‖ ≤ D)
    (hdist : ∀ z ∈ V, dist (u z) (u z₀) ≤
      Λ * ‖(extChartAt I x₀ ∘ u) z - (extChartAt I x₀ ∘ u) z₀‖)
    (hK : ∀ t < r, IsCompact {z ∈ V | dist (u z) (u z₀) ≤ t})
    (hmono : (∀ t < r / Λ, IsCompact
        {z ∈ V | ‖(extChartAt I x₀ ∘ u) z - (extChartAt I x₀ ∘ u) z₀‖ ≤ t}) →
      ENNReal.ofReal (c * (r / Λ) ^ 2) ≤
        ∫⁻ z in {z ∈ V | ‖(extChartAt I x₀ ∘ u) z - (extChartAt I x₀ ∘ u) z₀‖ < r / Λ},
          ‖fderiv ℝ (extChartAt I x₀ ∘ u) z 1‖ₑ ^ 2) :
    ENNReal.ofReal (c / (Λ ^ 2 * D ^ 2) * r ^ 2) ≤
      ∫⁻ z in V, ‖mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)‖ₑ ^ 2 := by
  have hv : ContinuousOn (extChartAt I x₀ ∘ u) V :=
    (continuousOn_extChartAt x₀).comp hu fun z hz ↦ (hch z hz).1
  have hcpt : ∀ t < r / Λ, IsCompact
      {z ∈ V | ‖(extChartAt I x₀ ∘ u) z - (extChartAt I x₀ ∘ u) z₀‖ ≤ t} := fun t ht ↦
    (hK (Λ * t) (by rwa [lt_div_iff₀' hΛ] at ht)).sep_le_of_forall_mem (sep_subset _ _)
      ((hv.sub continuousOn_const).norm.mono (sep_subset _ _)) fun z hz hzt ↦
        ⟨hz, (hdist z hz).trans (by gcongr)⟩
  have hD2 : ENNReal.ofReal (D ^ 2) ≠ 0 := by simp [hD.ne']
  rw [← ENNReal.mul_le_mul_iff_right hD2 ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (D ^ 2 * (c / (Λ ^ 2 * D ^ 2) * r ^ 2))
      = ENNReal.ofReal (c * (r / Λ) ^ 2) := by congr 1; field_simp
    _ ≤ _ := hmono hcpt
    _ ≤ ∫⁻ z in V, ‖fderiv ℝ (extChartAt I x₀ ∘ u) z 1‖ₑ ^ 2 :=
      lintegral_mono_set (sep_subset _ _)
    _ ≤ _ := setLIntegral_mono' hV.measurableSet fun z hz ↦
      enorm_fderiv_extChartAt_comp_sq_le hD.le (hu.continuousAt (hV.mem_nhds hz)) (hch z hz).1
        (hch z hz).2

/-- Near each point the monotonicity estimate holds with a uniform constant: this is the estimate in
a vector space, read in a chart. -/
private theorem exists_eventually_hasAreaGrowthAt (J : SmoothAlmostComplexStructure I M) (x₀ : M) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, HasAreaGrowthAt J ε x := by
  have hW : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  obtain ⟨δ, hδ, hδW⟩ := nhds_basis_closedBall.mem_iff.1
    (hW.mem_nhds (mem_extChartAt_target (I := I) x₀))
  obtain ⟨c, hc, ρ, hρ, hmono⟩ :=
    exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_fderiv_one_sq hW
      (((J.contDiffOn_inChart x₀).of_le (by simp)).locallyLipschitzOn_of_isOpen hW)
      (fun x hx ↦ J.inChart_comp_inChart x₀ hx) (isCompact_closedBall _ _) hδW
  obtain ⟨Λ, hΛ, D, hD, η, hη, hball, hdist⟩ := exists_ball_extChartAt_bounds (I := I) x₀ hδ hδW
  refine ⟨min (c / (Λ ^ 2 * D ^ 2)) (min ρ (η / 2)), by positivity, ?_⟩
  filter_upwards [ball_mem_nhds x₀ (half_pos hη)] with x hx U u z₀ r hU hu hz₀ hux hr hhol hK hne
  subst hux
  have hrρ : r ≤ ρ := hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrη : r ≤ η / 2 := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Restrict to the preimage `V` of the ball, where `u` can be read in the chart.
  set V := {z ∈ U | dist (u z) (u z₀) < r}
  have hV : IsOpen V := (continuous_dist.comp_continuousOn
    (hu.continuousOn.prodMk continuousOn_const)).isOpen_inter_preimage hU isOpen_Iio
  have hz₀V : z₀ ∈ V := ⟨hz₀, by simpa using hr.1⟩
  have hVη : ∀ z ∈ V, u z ∈ ball x₀ η := fun z hz ↦
    ball_subset_ball' (by linarith [mem_ball.1 hx]) (mem_ball.2 hz.2 : u z ∈ ball (u z₀) r)
  -- A `C¹` pseudoholomorphic map is smooth.
  have hholV : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J u V :=
    isPseudoholomorphicOn_iff.2 fun z hz ↦ (hhol z hz.1 hz.2).isPseudoholomorphicWithinAt
  have huV : ContMDiffOn 𝓘(ℝ, ℂ) I 2 u V :=
    (hholV.contMDiffOn hV (hu.mono (sep_subset _ _))).of_le (by simp)
  have huat : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z := fun z hz ↦ huV.contMDiffAt (hV.mem_nhds hz)
  have hs : ∀ z ∈ V, u z ∈ (extChartAt I x₀).source := fun z hz ↦ (hball _ (hVη z hz)).1
  refine (ENNReal.ofReal_le_ofReal (by gcongr; exact min_le_left _ _)).trans
    (ofReal_le_of_forall_mem_chart (x₀ := x₀) (c := c) (zero_lt_one.trans_le hΛ) hD hV
      huV.continuousOn (fun z hz ↦ ⟨hs z hz, (hball _ (hVη z hz)).2.2⟩)
      (fun z hz ↦ hdist _ (hVη z hz) _ (hVη z₀ hz₀V)) (fun t ht ↦ ?_)
      fun hcpt ↦ hmono hV (fun z hz ↦ ?_) hz₀V (hball _ (hVη z₀ hz₀V)).2.1
        ⟨div_pos hr.1 (zero_lt_one.trans_le hΛ), (div_le_self hr.1.le hΛ).trans hrρ⟩
        (fun z hz _ ↦ ?_) hcpt fun h ↦ hne ?_)
  · convert hK t ht using 1
    exact Set.ext fun z ↦ ⟨fun hz ↦ ⟨hz.1.1, hz.2⟩, fun hz ↦ ⟨⟨hz.1, hz.2.trans_lt ht⟩, hz.2⟩⟩
  · exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
      (extChartAt_source I x₀ ▸ hs z hz)).comp z (huat z hz))).contDiffWithinAt
  · exact J.fderiv_extChartAt_comp_apply_eq_inChart x₀ (huat z hz).continuousAt (hs z hz)
      (by simpa using (hhol z hz.1 hz.2).mfderiv_apply_commute (1 : ℂ))
  · filter_upwards [h, hV.mem_nhds hz₀V] with z hz hzV
    exact (extChartAt I x₀).injOn (hs z hzV) (hs z₀ hz₀V) hz

/-- **The monotonicity lemma for pseudoholomorphic curves.** Let `J` be a smooth almost complex
structure on `M` and `K ⊆ M` compact. There are `c > 0` and `r₀ > 0` with the following property.
Let `u` be a `C¹` map from an open set `U ⊆ ℂ` to `M`, `z₀ ∈ U` a point with `u z₀ ∈ K` near which
`u` is not constant, and `0 < r ≤ r₀`. If `u` is `J`-holomorphic over the open ball of radius `r`
around `u z₀`, and the sets `{z ∈ U | dist (u z) (u z₀) ≤ t}`, `t < r`, are compact, then the
integral of `‖∂ₛu‖²` over the preimage of the ball is at least `c r²`. The metric need not be
compatible with `J`. -/
theorem exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_mfderiv_one_sq
    (J : SmoothAlmostComplexStructure I M) {K : Set M} (hK : IsCompact K) :
    ∃ c > 0, ∃ r₀ > 0, ∀ ⦃U : Set ℂ⦄ ⦃u : ℂ → M⦄ ⦃z₀ : ℂ⦄ ⦃r : ℝ⦄, IsOpen U →
      ContMDiffOn 𝓘(ℝ, ℂ) I 1 u U → z₀ ∈ U → u z₀ ∈ K → r ∈ Ioc 0 r₀ →
      (∀ z ∈ U, dist (u z) (u z₀) < r →
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J u z) →
      (∀ t < r, IsCompact {z ∈ U | dist (u z) (u z₀) ≤ t}) → (¬ ∀ᶠ z in 𝓝 z₀, u z = u z₀) →
      ENNReal.ofReal (c * r ^ 2) ≤
        ∫⁻ z in {z ∈ U | dist (u z) (u z₀) < r}, ‖mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)‖ₑ ^ 2 := by
  obtain ⟨ε, hε, h⟩ : ∃ ε > 0, ∀ x ∈ K, HasAreaGrowthAt J ε x := by
    refine hK.induction_on (p := fun S ↦ ∃ ε > 0, ∀ x ∈ S, HasAreaGrowthAt J ε x)
      ⟨1, one_pos, by simp⟩ (fun S S' hS ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun x hx ↦ h x (hS hx)⟩) ?_ ?_
    · rintro S S' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
      refine ⟨min ε ε', by positivity, ?_⟩
      rintro x (hx | hx)
      · exact (h x hx).mono (min_le_left _ _)
      · exact (h' x hx).mono (min_le_right _ _)
    · intro x _
      obtain ⟨ε, hε, h⟩ := exists_eventually_hasAreaGrowthAt J x
      exact ⟨_, nhdsWithin_le_nhds h, ε, hε, fun _ hy ↦ hy⟩
  exact ⟨ε, hε, ε, hε, fun U u z₀ r hU hu hz₀ hz₀K hr ↦ h _ hz₀K hU hu hz₀ rfl hr⟩

/-- **The monotonicity lemma for the area of a taming form.** Let `J` be a smooth almost complex
structure on `M`, let `K ⊆ M` be compact, and let the two-form `σ` tame `J` at the points of a
neighbourhood `N` of `K`; for a form taming `J` everywhere, take `N = M`. There are `c > 0` and
`r₀ > 0` such that the area `∫ σ(∂ₛu, ∂ₜu)` of a `J`-holomorphic curve `u` over the preimage of the
ball of radius `r ≤ r₀` around a point `u z₀ ∈ K` is at least `c r²`, under the hypotheses on `u` of
`TauCeti.exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_mfderiv_one_sq`: `u` is proper over
the ball and not constant near `z₀`. -/
theorem SmoothTwoForm.exists_pos_forall_ofReal_mul_sq_le_setLIntegral_eval₂
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {K N : Set M}
    (hK : IsCompact K) (hN : N ∈ 𝓝ˢ K)
    (hσ : ∀ x ∈ N, ∀ v : TangentSpace I x, v ≠ 0 → 0 < σ.eval₂ x v (J x v)) :
    ∃ c > 0, ∃ r₀ > 0, ∀ ⦃U : Set ℂ⦄ ⦃u : ℂ → M⦄ ⦃z₀ : ℂ⦄ ⦃r : ℝ⦄, IsOpen U →
      ContMDiffOn 𝓘(ℝ, ℂ) I 1 u U → z₀ ∈ U → u z₀ ∈ K → r ∈ Ioc 0 r₀ →
      (∀ z ∈ U, dist (u z) (u z₀) < r →
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J u z) →
      (∀ t < r, IsCompact {z ∈ U | dist (u z) (u z₀) ≤ t}) → (¬ ∀ᶠ z in 𝓝 z₀, u z = u z₀) →
      ENNReal.ofReal (c * r ^ 2) ≤
        ∫⁻ z in {z ∈ U | dist (u z) (u z₀) < r}, ENNReal.ofReal
          (σ.eval₂ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨c, hc, r₀, hr₀, h⟩ :=
    exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_mfderiv_one_sq J hK
  -- `σ` tames `J` uniformly on a compact neighbourhood of `K`.
  obtain ⟨K', hK', hKK', hK'N⟩ :=
    exists_compact_between hK isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hN)
  obtain ⟨δ, hδ, hδK'⟩ := hK.exists_thickening_subset_open isOpen_interior hKK'
  obtain ⟨c₀, hc₀, hc₀b⟩ := exists_pos_forall_mul_norm_sq_le_eval₂ (b := id) (J := fun _ ↦ J)
    J.toEndomorphism.contMDiff.continuous.continuousOn hK'
    fun x hx ↦ hσ x (interior_subset (hK'N hx))
  refine ⟨c₀ * c, by positivity, min r₀ δ, by positivity, ?_⟩
  intro U u z₀ r hU hu hz₀ hz₀K hr hhol hKc hne
  have hVm : MeasurableSet {z ∈ U | dist (u z) (u z₀) < r} :=
    (continuous_dist.comp_continuousOn
      (hu.continuousOn.prodMk continuousOn_const)).measurableSet_sep_lt hU.measurableSet r
  calc ENNReal.ofReal (c₀ * c * r ^ 2) = ENNReal.ofReal c₀ * ENNReal.ofReal (c * r ^ 2) := by
        rw [← ENNReal.ofReal_mul hc₀.le, mul_assoc]
    _ ≤ ENNReal.ofReal c₀ * ∫⁻ z in {z ∈ U | dist (u z) (u z₀) < r},
        ‖mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)‖ₑ ^ 2 := by
        gcongr
        exact h hU hu hz₀ hz₀K ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ hhol hKc hne
    _ = ∫⁻ z in {z ∈ U | dist (u z) (u z₀) < r},
        ENNReal.ofReal c₀ * ‖mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)‖ₑ ^ 2 :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := setLIntegral_mono' hVm fun z hz ↦ by
        have hmem : u z ∈ K' := interior_subset <| hδK' <| mem_thickening_iff.2
          ⟨u z₀, hz₀K, hz.2.trans_le (hr.2.trans (min_le_right _ _))⟩
        have hI : mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
            J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) := by
          simpa using (hhol z hz.1 hz.2).mfderiv_apply_commute (1 : ℂ)
        rw [hI, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hc₀.le]
        exact ENNReal.ofReal_le_ofReal (hc₀b _ hmem _)

end TauCeti
