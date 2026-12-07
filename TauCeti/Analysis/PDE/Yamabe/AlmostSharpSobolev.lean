/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Embedding
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.PDE.Yamabe.SharpSobolev
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The sharp Sobolev inequality on a closed manifold, up to `ε`

Let `M` be a compact Riemannian manifold without boundary of dimension `n > 2`, with its
Riemannian volume `dV`, and let `aₙ = 4 (n - 1) / (n - 2)` (`TauCeti.Yamabe.conformalCoefficient`),
`pₙ = 2 n / (n - 2)` (`TauCeti.Yamabe.criticalExponent`) and `Y(Sⁿ) = n (n - 1) |Sⁿ| ^ (2 / n)`
(`TauCeti.Yamabe.sphereYamabeConstant`). The sharp Euclidean Sobolev inequality
`Y(Sⁿ) ‖v‖²_{pₙ} ≤ aₙ ∫ |dv|²` transfers to `M` with an arbitrarily small loss in the leading
constant: for every `K > aₙ / Y(Sⁿ)` there is a constant `C` with

`(∫ |u| ^ pₙ dV) ^ (2 / pₙ) ≤ K ∫ |∇u|² dV + C ∫ u² dV`

for every `C¹` function `u`
(`TauCeti.Yamabe.exists_integral_abs_rpow_rpow_le_mul_integral_mgradient_sq_add_mul_of_lt`), and
for every `u ∈ H¹(M)`. No leading constant below `aₙ / Y(Sⁿ)` is possible, since cut-off bubbles
concentrating at a point have quotient tending to `Y(Sⁿ)` while `∫ u²` tends to zero (this
optimality is not formalized here). The inequality is the compactness input of the variational
solution of the Yamabe problem below the threshold `Y(Sⁿ)`.

The proof localizes. Near a point `p`, read in a chart that is orthonormal for the metric at `p`,
the chart density and the metric differ from their values at `p` by factors `1 ± δ` on a small
coordinate ball. So a function supported in the chart preimage of that ball satisfies the sharp
inequality up to the factor `(1 + δ) ³ / (1 - δ)`
(`TauCeti.Yamabe.exists_isOpen_sphereYamabeConstant_mul_integral_abs_rpow_rpow_le`). Finitely
many such neighbourhoods cover `M`; take smooth functions `gᵢ` subordinate to them with
`∑ᵢ gᵢ² = 1`. Minkowski's inequality in `L^{pₙ/2}` gives `‖u‖²_{pₙ} ≤ ∑ᵢ ‖gᵢ u‖²_{pₙ}`, and
`|∇(gᵢ u)|² ≤ (1 + δ) gᵢ² |∇u|² + (1 + δ⁻¹) u² |∇gᵢ|²` sums to
`(1 + δ) |∇u|² + (1 + δ⁻¹) G u²` with `G` a bound for `∑ᵢ |∇gᵢ|²`.

## Main results

* `TauCeti.Yamabe.exists_isOpen_sphereYamabeConstant_mul_integral_abs_rpow_rpow_le`: the local
  sharp Sobolev inequality, up to a factor `1 + η`, for functions supported near a point.
* `TauCeti.Yamabe.exists_integral_abs_rpow_rpow_le_mul_integral_mgradient_sq_add_mul_of_lt`: the
  Sobolev inequality on a closed manifold with leading constant any `K > aₙ / Y(Sⁿ)`, for `C¹`
  functions.
* `TauCeti.Yamabe.exists_integral_abs_toLp_rpow_rpow_le_mul_dirichletForm_add_mul_of_lt`: the same
  inequality on `H¹(M)`, with the Dirichlet form and the `L²` norm, by density of smooth functions.

## References

* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976),
  573–598.
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), Theorem 2.3.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes 5 (1999), Chapter 4.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology

noncomputable section

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Local

variable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

omit [MeasurableSpace M] [BorelSpace M] in
/-- Around the chart image of `p` there is a coordinate ball in the chart target on which the
chart density is within a factor `1 ± δ` of its value at `p`, and the coordinate differential of
every function, measured with the metric at `p`, is at most `1 + δ` times the length of its
gradient. -/
private lemma exists_ball_chart_close [I.Boundaryless] (p : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ball (extChartAt I p p) R ⊆ (extChartAt I p).target ∧
      ∀ y ∈ ball (extChartAt I p p) R,
        chartVolumeDensity (I := I) p ((extChartAt I p).symm y) ∈
          Icc ((1 - δ) * chartVolumeDensity (I := I) p p)
            ((1 + δ) * chartVolumeDensity (I := I) p p) ∧
        ∀ f : M → ℝ, ‖(fderiv ℝ (f ∘ (extChartAt I p).symm) y ∘L
            (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
              TangentSpace I p →L[ℝ] ℝ)‖ ≤
          (1 + δ) * ‖mgradient I f ((extChartAt I p).symm y)‖ := by
  set φ := extChartAt I p
  set ρ := chartVolumeDensity (I := I) p
  have hρp : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hρc : ContinuousAt (fun y ↦ ρ (φ.symm y)) (φ p) :=
    (continuousOn_chartVolumeDensity_extChartAt_symm (I := I) p).continuousAt
      (extChartAt_target_mem_nhds p)
  have hρφ : ρ (φ.symm (φ p)) = ρ p := by rw [extChartAt_to_inv]
  have hρev : ∀ᶠ y in 𝓝 (φ p), ρ (φ.symm y) ∈ Icc ((1 - δ) * ρ p) ((1 + δ) * ρ p) :=
    hρc.eventually (Icc_mem_nhds (by beta_reduce; rw [hρφ]; nlinarith)
      (by beta_reduce; rw [hρφ]; nlinarith))
  have hsymm : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have h := continuousAt_extChartAt_symm (I := I) p
    rwa [ContinuousAt, extChartAt_to_inv] at h
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (inter_mem (extChartAt_target_mem_nhds (I := I) p) hρev)
    (hsymm.eventually (eventually_norm_fderiv_comp_extChartAt_symm_comp_le_mul_norm_mgradient
      (I := I) p (show 1 < 1 + δ by linarith))))
  refine ⟨R, hR, fun y hy ↦ (hball hy).1.1, fun y hy ↦ ⟨(hball hy).1.2, fun f ↦ ?_⟩⟩
  have h := (hball hy).2 f
  rwa [φ.right_inv (hball hy).1.1] at h

/-- **Comparing integrals with a Euclidean transplant from above.** Let `L` carry the coordinate
measure at `p` to `(ρ p)⁻¹` times the volume of a Euclidean space, where `ρ` is the chart density.
If a continuous compactly supported `w` lives in the chart preimage of a coordinate ball where
`ρ ≤ (1 + δ) ρ p`, and `v (L (y - φ p)) = w (φ⁻¹ y)` on that ball, then
`∫ |w| ^ q dV ≤ (1 + δ) ∫ |v| ^ q`. -/
private lemma integral_abs_rpow_le_mul_integral_abs_rpow [LindelofSpace M] (p : M) {R δ q : ℝ}
    (hδ : 0 ≤ 1 + δ) (hq : 0 < q)
    (hRt : ball (extChartAt I p p) R ⊆ (extChartAt I p).target)
    (hρ : ∀ y ∈ ball (extChartAt I p p) R, chartVolumeDensity (I := I) p
      ((extChartAt I p).symm y) ≤ (1 + δ) * chartVolumeDensity (I := I) p p)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (hmap : Measure.map L (finBasis ℝ E).addHaar =
      (chartVolumeDensity (I := I) p p)⁻¹.toNNReal • volume)
    {w : M → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hwV : tsupport w ⊆ (extChartAt I p).source ∩ extChartAt I p ⁻¹' ball (extChartAt I p p) R)
    {v : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v)
    (hvw : ∀ y ∈ ball (extChartAt I p p) R,
      v (L (y - extChartAt I p p)) = w ((extChartAt I p).symm y)) :
    ∫ x, |w x| ^ q ∂riemannianVolume I M ≤ (1 + δ) * ∫ z, |v z| ^ q := by
  set ρ := chartVolumeDensity (I := I) p
  have hρp : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hq0 : (fun r : ℝ ↦ |r| ^ q) 0 = 0 := by simp [Real.zero_rpow hq.ne']
  have hcont : Continuous fun r : ℝ ↦ |r| ^ q := continuous_abs.rpow_const fun _ ↦ Or.inr hq.le
  -- The transplant `y ↦ v (L (y - φ p))` is continuous with compact support.
  set h : E ≃ₜ EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    (Homeomorph.addRight (-extChartAt I p p)).trans L.toHomeomorph
  have hh (y : E) : h y = L (y - extChartAt I p p) := by simp [h, sub_eq_add_neg]
  have hk : Integrable (fun y ↦ |v (L (y - extChartAt I p p))| ^ q) (finBasis ℝ E).addHaar := by
    have h1 := (hcont.comp (hv.comp h.continuous)).integrable_of_hasCompactSupport
      (μ := (finBasis ℝ E).addHaar)
      ((hvc.comp_homeomorph h).comp_left (g := fun r : ℝ ↦ |r| ^ q) hq0)
    simpa [Function.comp_def, hh] using h1
  have hcv := integral_comp_rescale_eq (μ := (finBasis ℝ E).addHaar) (t := 1) L hmap
    (extChartAt I p p) (Ψ := fun y ↦ (1 : ℝ)⁻¹ • L (y - extChartAt I p p)) rfl
    (fun z ↦ |v z| ^ q)
  simp only [inv_one, one_smul, abs_one, one_pow, mul_one, smul_eq_mul,
    Real.coe_toNNReal _ (inv_pos.2 hρp).le] at hcv
  have hle := integral_riemannianVolume_le_mul_integral_of_support_subset p isOpen_ball hRt
    (f := fun x ↦ |w x| ^ q) (fun x ↦ by positivity)
    ((hcont.comp hw).integrable_of_hasCompactSupport (hwc.comp_left hq0))
    (fun x hx ↦ hwV (subset_tsupport _ fun h0 ↦ hx (by simp [h0, Real.zero_rpow hq.ne'])))
    (fun y ↦ by positivity) hk (c := (1 + δ) * ρ p) (by positivity) fun y hy ↦ by
      rw [hvw y hy]
      exact mul_le_mul_of_nonneg_right (hρ y hy) (by positivity)
  refine hle.trans (le_of_eq ?_)
  rw [hcv]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- If `L` carries the tangent chart at `p` to an isometry `O`, then precomposing a functional on
the model space with `L⁻¹` or with the tangent chart at `p` gives the same operator norm, the
latter measured with the metric at `p`. -/
private lemma norm_comp_symm_eq_norm_comp_continuousLinearMapAt (p : M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (O : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (hLO : ∀ ξ : TangentSpace I p,
      L ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p ξ) = O ξ)
    (ℓ : E →L[ℝ] ℝ) :
    ‖ℓ ∘L (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)‖ =
      ‖(ℓ ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
        TangentSpace I p →L[ℝ] ℝ)‖ := by
  have hLe : (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) =
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
        TangentSpace I p →L[ℝ] E) ∘L
        (O.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I p) := by
    ext z
    apply L.injective
    have h := hLO (O.symm z)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    simpa using h.symm
  rw [hLe, ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- **Comparing Dirichlet energies with a Euclidean transplant from below.** In the setting of
`integral_abs_rpow_le_mul_integral_abs_rpow`, let `L` be orthonormal for the metric at `p`, and
suppose that on the coordinate ball the chart density is at least `(1 - δ) ρ p` and coordinate
differentials, measured with the metric at `p`, are at most `1 + δ` times gradients. If `W` is
supported in the ball and agrees there with the coordinate expression of a `C¹` compactly supported
`w`, then its Euclidean transplant `v z = W (φ p + L⁻¹ z)` has
`(1 - δ) ∫ |dv|² ≤ (1 + δ)² ∫ |∇w|² dV`. -/
private lemma mul_integral_norm_fderiv_sq_le [LindelofSpace M] (p : M) {R δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ < 1)
    (hRt : ball (extChartAt I p p) R ⊆ (extChartAt I p).target)
    (hρ : ∀ y ∈ ball (extChartAt I p p) R, (1 - δ) * chartVolumeDensity (I := I) p p ≤
      chartVolumeDensity (I := I) p ((extChartAt I p).symm y))
    (hg : ∀ y ∈ ball (extChartAt I p p) R, ∀ f : M → ℝ,
      ‖(fderiv ℝ (f ∘ (extChartAt I p).symm) y ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
          TangentSpace I p →L[ℝ] ℝ)‖ ≤ (1 + δ) * ‖mgradient I f ((extChartAt I p).symm y)‖)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (O : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (hLO : ∀ ξ : TangentSpace I p,
      L ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p ξ) = O ξ)
    (hmap : Measure.map L (finBasis ℝ E).addHaar =
      (chartVolumeDensity (I := I) p p)⁻¹.toNNReal • volume)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hwc : HasCompactSupport w)
    {W : E → ℝ} (hWt : tsupport W ⊆ ball (extChartAt I p p) R)
    (hWw : ∀ y ∈ ball (extChartAt I p p) R, W y = w ((extChartAt I p).symm y)) :
    (1 - δ) * ∫ z, ‖fderiv ℝ (fun z ↦ W (extChartAt I p p + L.symm z)) z‖ ^ 2 ≤
      (1 + δ) ^ 2 * ∫ x, ‖mgradient I w x‖ ^ 2 ∂riemannianVolume I M := by
  set φ := extChartAt I p
  set ρ := chartVolumeDensity (I := I) p
  set e := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
  set v : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun z ↦ W (φ p + L.symm z)
  have hρp : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  set k : E → ℝ := fun y ↦
    ‖fderiv ℝ W y ∘L (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)‖ ^ 2
  -- The energy density of `v`, read back in the chart, is `k`.
  have hvk (y : E) : ‖fderiv ℝ v (L (y - φ p))‖ ^ 2 = k y := by
    have h : fderiv ℝ v (L (y - φ p)) = fderiv ℝ W (φ p + L.symm (L (y - φ p))) ∘L
        (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) := by
      rw [show v = (fun x ↦ W (φ p + x)) ∘ L.symm from rfl, L.symm.comp_right_fderiv,
        fderiv_comp_add_left]
    simp only [k, h, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hcv := integral_comp_rescale_eq (μ := (finBasis ℝ E).addHaar) (t := 1) L hmap
    (φ p) (Ψ := fun y ↦ (1 : ℝ)⁻¹ • L (y - φ p)) rfl (fun z ↦ ‖fderiv ℝ v z‖ ^ 2)
  simp only [inv_one, one_smul, abs_one, one_pow, mul_one, smul_eq_mul, hvk,
    Real.coe_toNNReal _ (inv_pos.2 hρp).le] at hcv
  have hkg (y : E) (hy : y ∈ ball (φ p) R) :
      k y ≤ ((1 + δ) * ‖mgradient I w (φ.symm y)‖) ^ 2 := by
    have hWeq : W =ᶠ[𝓝 y] w ∘ φ.symm :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hWw
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hWeq.fderiv_eq, norm_comp_symm_eq_norm_comp_continuousLinearMapAt p L O hLO]
    exact hg y hy w
  -- Integrate `c k ≤ ρ |∇w|²` over the coordinate ball, with `c = (1 - δ) ρ p / (1 + δ)²`.
  have hgrad0 (x : M) (hx : x ∉ tsupport w) : mgradient I w x = 0 :=
    mgradient_eq_zero_iff.2 ((notMem_tsupport_iff_eventuallyEq.1 hx).mvfderiv_eq.trans
      mvfderiv_zero)
  have hle := mul_integral_le_integral_riemannianVolume_of_support_subset p hRt
    (f := fun x ↦ ‖mgradient I w x‖ ^ 2) (fun x ↦ sq_nonneg _)
    ((continuous_norm_sq_mgradient hw).integrable_of_hasCompactSupport
      (hwc.mono' fun x hx ↦ by_contra fun h ↦ hx (by simp [hgrad0 x h])))
    (k := k) (fun y hy ↦ hWt (support_fderiv_subset ℝ fun h ↦ hy (by simp [k, h])))
    (c := (1 - δ) * ρ p / (1 + δ) ^ 2) fun y hy ↦ by
      calc (1 - δ) * ρ p / (1 + δ) ^ 2 * k y
          ≤ (1 - δ) * ρ p / (1 + δ) ^ 2 * ((1 + δ) * ‖mgradient I w (φ.symm y)‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (hkg y hy)
              (div_nonneg (mul_nonneg (by linarith) hρp.le) (sq_nonneg _))
        _ = (1 - δ) * ρ p * ‖mgradient I w (φ.symm y)‖ ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hρ y hy) (sq_nonneg _)
  calc (1 - δ) * ∫ z, ‖fderiv ℝ v z‖ ^ 2
      = (1 + δ) ^ 2 * ((1 - δ) * ρ p / (1 + δ) ^ 2 * ∫ y, k y ∂(finBasis ℝ E).addHaar) := by
        rw [hcv]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- A distortion `δ ∈ (0, 1)` with `(1 + δ) ³ / (1 - δ) < 1 + η`, for any `η > 0`. -/
private lemma exists_pow_three_div_lt {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, (1 + δ) ^ 3 / (1 - δ) < 1 + η := by
  have hc : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ 3 / (1 - δ)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h := hc.eventually (gt_mem_nhds (show (1 + (0 : ℝ)) ^ 3 / (1 - 0) < 1 + η by
    norm_num; linarith))
  exact (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (h.filter_mono nhdsWithin_le_nhds)).exists

omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Cutting a function off in a chart.** If the coordinate ball of radius `R` around the chart
image of `p` lies in the chart target, a `C¹` function `w` supported in the chart preimage of the
ball of radius `R / 4` has a compactly supported `C¹` coordinate expression `W` on the model
space: `W` is supported in the ball of radius `R` and equals `w ∘ φ⁻¹` on the chart target. -/
private lemma exists_contDiff_eq_comp_extChartAt_symm [I.Boundaryless] (p : M) {R : ℝ}
    (hR : 0 < R) (hRt : ball (extChartAt I p p) R ⊆ (extChartAt I p).target) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ) 1 w)
    (hwV : tsupport w ⊆
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ball (extChartAt I p p) (R / 4)) :
    ∃ W : E → ℝ, ContDiff ℝ 1 W ∧ HasCompactSupport W ∧ tsupport W ⊆ ball (extChartAt I p p) R ∧
      ∀ y ∈ (extChartAt I p).target, W y = w ((extChartAt I p).symm y) := by
  set φ := extChartAt I p
  -- The bump `b` is one on the ball of radius `R / 4` and supported in the ball of radius `R / 2`.
  let b : ContDiffBump (φ p) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hbt : closedBall (φ p) b.rOut ⊆ φ.target :=
    (closedBall_subset_ball (show R / 2 < R by linarith)).trans hRt
  set W : E → ℝ := fun y ↦ b y * w (φ.symm y)
  have hw0 (y : E) (hyt : y ∈ φ.target) (hy : y ∉ ball (φ p) (R / 4)) : w (φ.symm y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (by simpa [φ.right_inv hyt] using (hwV h).2)
  have hWw (y : E) (hy : y ∈ φ.target) : W y = w (φ.symm y) := by
    by_cases hyb : y ∈ ball (φ p) (R / 4)
    · simp [W, b.one_of_mem_closedBall (ball_subset_closedBall hyb)]
    · simp [W, hw0 y hy hyb]
  have hW0 (y : E) (hy : y ∉ ball (φ p) (R / 4)) : W y = 0 := by
    by_cases hyt : y ∈ φ.target
    · rw [hWw y hyt, hw0 y hyt hy]
    · simp [W, b.zero_of_le_dist (not_le.1 fun h ↦ hyt (hbt (mem_closedBall.2 h))).le]
  exact ⟨W, b.contDiff_mul_comp_extChartAt_symm hbt hw, b.hasCompactSupport.mul_right,
    (closure_mono fun y hy ↦ by_contra fun h ↦ Function.mem_support.1 hy (hW0 y h)).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (show R / 4 < R by linarith))),
    hWw⟩

/-- The arithmetic of the local inequality: if `A ≤ (1 + δ) B`, `Y B ^ (2 / P) ≤ a D` and
`(1 - δ) D ≤ (1 + δ)² G`, with `P > 2`, `0 < δ < 1` and `(1 + δ) ³ / (1 - δ) < 1 + η`, then
`Y A ^ (2 / P) ≤ (1 + η) a G`. -/
private lemma mul_rpow_le_of_distortion {Y a P δ η A B D G : ℝ} (hY : 0 < Y) (ha : 0 ≤ a)
    (hP : 2 < P) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδη : (1 + δ) ^ 3 / (1 - δ) < 1 + η) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hAB : A ≤ (1 + δ) * B) (hBD : Y * B ^ (2 / P) ≤ a * D)
    (hDG : (1 - δ) * D ≤ (1 + δ) ^ 2 * G) :
    Y * A ^ (2 / P) ≤ (1 + η) * a * G := by
  have hD : D ≤ (1 + δ) ^ 2 / (1 - δ) * G := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hδP : (1 + δ) ^ (2 / P) ≤ 1 + δ :=
    Real.rpow_le_self_of_one_le (by linarith) ((div_le_one (by linarith)).2 hP.le)
  calc Y * A ^ (2 / P)
      ≤ Y * ((1 + δ) * B) ^ (2 / P) := by gcongr
    _ = (1 + δ) ^ (2 / P) * (Y * B ^ (2 / P)) := by
        rw [Real.mul_rpow (by linarith) hB]
        ring
    _ ≤ (1 + δ) * (a * D) := mul_le_mul hδP hBD (by positivity) (by linarith)
    _ ≤ (1 + δ) * (a * ((1 + δ) ^ 2 / (1 - δ) * G)) := by gcongr
    _ = (1 + δ) ^ 3 / (1 - δ) * a * G := by ring
    _ ≤ (1 + η) * a * G := by gcongr

/-- **The local sharp Sobolev inequality.** On a manifold without boundary of dimension `n > 2`
with a continuous Riemannian metric, every point `p` has an open neighbourhood `V`, depending on
`η > 0`, such that every compactly supported `C¹` function `w` supported in `V` satisfies the sharp
Euclidean Sobolev inequality up to the factor `1 + η`:
`Y(Sⁿ) (∫ |w| ^ pₙ dV) ^ (2 / pₙ) ≤ (1 + η) aₙ ∫ |∇w|² dV`. -/
theorem exists_isOpen_sphereYamabeConstant_mul_integral_abs_rpow_rpow_le [I.Boundaryless]
    [LindelofSpace M] (hn : 2 < finrank ℝ E) (p : M) {η : ℝ} (hη : 0 < η) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) 1 w → HasCompactSupport w →
      tsupport w ⊆ V →
        sphereYamabeConstant (finrank ℝ E) *
            (∫ x, |w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
              (2 / criticalExponent (finrank ℝ E)) ≤
          (1 + η) * conformalCoefficient (finrank ℝ E) *
            ∫ x, ‖mgradient I w x‖ ^ 2 ∂riemannianVolume I M := by
  set n := finrank ℝ E
  set P := criticalExponent n
  set φ := extChartAt I p
  have hP : 0 < P := criticalExponent_pos hn
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδη⟩ := exists_pow_three_div_lt hη
  obtain ⟨L, ⟨O, hLO⟩, hmap⟩ := exists_equiv_map_addHaar_eq_smul_volume (I := I) p
  obtain ⟨R, hR, hRt, hball⟩ := exists_ball_chart_close (I := I) p hδ0
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) (R / 4), isOpen_extChartAt_preimage' p isOpen_ball,
    ⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩, fun w hw hwc hwV ↦ ?_⟩
  -- The coordinate expression `W` of `w`, and its Euclidean transplant `v`.
  obtain ⟨W, hW, hWc, hWt, hWw⟩ := exists_contDiff_eq_comp_extChartAt_symm p hR hRt hw hwV
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ W (φ p + L.symm z)
  have hv : ContDiff ℝ 1 v := hW.comp (contDiff_const.add L.symm.contDiff)
  have hvc : HasCompactSupport v := by
    simpa [Function.comp_def] using
      hWc.comp_homeomorph (L.symm.toHomeomorph.trans (Homeomorph.addLeft (φ p)))
  have hmass := integral_abs_rpow_le_mul_integral_abs_rpow p (by linarith) hP hRt
    (fun y hy ↦ (hball y hy).1.2) L hmap hw.continuous hwc
    (hwV.trans (inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by linarith)))))
    hv.continuous hvc fun y hy ↦ by
      rw [← hWw y (hRt hy)]
      simp only [v, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg W (add_sub_cancel _ _)
  have henergy := mul_integral_norm_fderiv_sq_le p hδ0.le hδ1 hRt (fun y hy ↦ (hball y hy).1.1)
    (fun y hy ↦ (hball y hy).2) L O hLO hmap hw hwc hWt (fun y hy ↦ hWw y (hRt hy))
  have hsharp := sphereYamabeConstant_mul_rpow_le_conformalCoefficient_mul_integral
    (E := EuclideanSpace ℝ (Fin n)) (by rwa [finrank_euclideanSpace_fin]) hv hvc
  rw [finrank_euclideanSpace_fin] at hsharp
  exact mul_rpow_le_of_distortion (sphereYamabeConstant_pos (by omega))
    (conformalCoefficient_pos hn).le (two_lt_criticalExponent hn) hδ0 hδ1 hδη
    (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _) hmass hsharp henergy

/-- **Minkowski's inequality along a partition of unity by squares.** If `∑ᵢ gᵢ² = 1` and
`P ≥ 2`, then `‖u‖²_P ≤ ∑ᵢ ‖gᵢ u‖²_P`, by the triangle inequality for `u² = ∑ᵢ (gᵢ u)²` in
`L^{P/2}`. -/
private lemma integral_abs_rpow_rpow_le_sum [CompactSpace M] {ι : Type*} [Fintype ι] {P : ℝ}
    (hP : 2 ≤ P) {g : ι → M → ℝ} (hg : ∀ i, Continuous (g i)) (hsum : ∀ x, ∑ i, g i x ^ 2 = 1)
    {u : M → ℝ} (hu : Continuous u) :
    (∫ x, |u x| ^ P ∂riemannianVolume I M) ^ (2 / P) ≤
      ∑ i, (∫ x, |g i x * u x| ^ P ∂riemannianVolume I M) ^ (2 / P) := by
  set q : ℝ≥0∞ := ENNReal.ofReal (P / 2)
  have hqr : q.toReal = P / 2 := ENNReal.toReal_ofReal (by linarith)
  have hq0 : q ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 (by linarith)
  have hpow (r : ℝ) : ‖r ^ 2‖ ^ (P / 2) = |r| ^ P := by
    rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg r)]
    congr 1
    push_cast
    ring
  have hnorm (f : M → ℝ) (hf : Continuous f) :
      eLpNorm (fun x ↦ f x ^ 2) q (riemannianVolume I M) =
        ENNReal.ofReal ((∫ x, |f x| ^ P ∂riemannianVolume I M) ^ (2 / P)) := by
    rw [Continuous.eLpNorm_eq_integral_rpow_norm (f := fun x ↦ f x ^ 2) (hf.pow 2) hq0
      ENNReal.ofReal_ne_top]
    simp only [hqr, hpow, inv_div]
  have hsplit : (fun x ↦ u x ^ 2) = ∑ i, fun x ↦ (g i x * u x) ^ 2 := by
    ext x
    simp [Finset.sum_apply, mul_pow, ← Finset.sum_mul, hsum x]
  have h := (eLpNorm_sum_le (s := Finset.univ) (μ := riemannianVolume I M)
    (f := fun i x ↦ (g i x * u x) ^ 2) hq1).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ hnorm _ ((hg i).mul hu))
  rw [← hsplit, hnorm u hu, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ by positivity)).1 h

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- **Localizing the Dirichlet energy along a partition of unity by squares.** If `∑ᵢ gᵢ² = 1`,
then for every `δ > 0`,
`∑ᵢ |∇(gᵢ u)|² ≤ (1 + δ) |∇u|² + (1 + δ⁻¹) u² ∑ᵢ |∇gᵢ|²`. -/
private lemma sum_norm_mgradient_mul_sq_le {ι : Type*} [Fintype ι] {g : ι → M → ℝ}
    (hg : ∀ i, MDifferentiable I 𝓘(ℝ) (g i)) (hsum : ∀ x, ∑ i, g i x ^ 2 = 1) {u : M → ℝ}
    (hu : MDifferentiable I 𝓘(ℝ) u) {δ : ℝ} (hδ : 0 < δ) (x : M) :
    ∑ i, ‖mgradient I (g i * u) x‖ ^ 2 ≤
      (1 + δ) * ‖mgradient I u x‖ ^ 2 +
        (1 + δ⁻¹) * u x ^ 2 * ∑ i, ‖mgradient I (g i) x‖ ^ 2 := by
  -- Young's inequality `2 s t ≤ δ s² + δ⁻¹ t²` for the cross term.
  have hyoung (a b : TangentSpace I x) :
      ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 := by
    nlinarith [two_mul_le_add_mul_sq (a := ‖a‖) (b := ‖b‖) hδ, norm_add_le a b, norm_nonneg a,
      norm_nonneg b, norm_nonneg (a + b)]
  calc ∑ i, ‖mgradient I (g i * u) x‖ ^ 2
      ≤ ∑ i, ((1 + δ) * (g i x ^ 2 * ‖mgradient I u x‖ ^ 2) +
          (1 + δ⁻¹) * (u x ^ 2 * ‖mgradient I (g i) x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mgradient_mul_apply (hg i x) (hu x)]
        refine (hyoung _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
          sq_abs]
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
          hsum x, ← Finset.mul_sum]
        ring

/-- **Localizing the Dirichlet energy along a partition of unity by squares, integrated.** On a
compact manifold, if `∑ᵢ gᵢ² = 1` and `∑ᵢ |∇gᵢ|² ≤ G`, then for every `δ > 0` and `C¹` function
`u`, `∑ᵢ ∫ |∇(gᵢ u)|² dV ≤ (1 + δ) ∫ |∇u|² dV + (1 + δ⁻¹) G ∫ u² dV`. -/
private lemma sum_integral_norm_mgradient_mul_sq_le [CompactSpace M] {ι : Type*} [Fintype ι]
    {g : ι → M → ℝ} (hg : ∀ i, ContMDiff I 𝓘(ℝ) 1 (g i)) (hsum : ∀ x, ∑ i, g i x ^ 2 = 1)
    {G : ℝ} (hG : ∀ x, ∑ i, ‖mgradient I (g i) x‖ ^ 2 ≤ G) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i, ∫ x, ‖mgradient I (g i * u) x‖ ^ 2 ∂riemannianVolume I M ≤
      (1 + δ) * ∫ x, ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M +
        (1 + δ⁻¹) * G * ∫ x, u x ^ 2 ∂riemannianVolume I M := by
  have hint (f : M → ℝ) (hf : Continuous f) : Integrable f (riemannianVolume I M) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  have hgu (i : ι) : ContMDiff I 𝓘(ℝ) 1 (g i * u) := (hg i).mul hu
  have h₁ : Continuous fun x ↦ (1 + δ) * ‖mgradient I u x‖ ^ 2 :=
    continuous_const.mul (continuous_norm_sq_mgradient hu)
  have h₂ : Continuous fun x ↦ (1 + δ⁻¹) * G * u x ^ 2 :=
    continuous_const.mul (hu.continuous.pow 2)
  rw [← integral_finsetSum _ fun i _ ↦ hint _ (continuous_norm_sq_mgradient (hgu i)),
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hint _ h₁) (hint _ h₂)]
  refine integral_mono (hint _ (continuous_finsetSum _ fun i _ ↦
    continuous_norm_sq_mgradient (hgu i))) (hint _ (h₁.add h₂)) fun x ↦ ?_
  refine (sum_norm_mgradient_mul_sq_le (fun i ↦ (hg i).mdifferentiable one_ne_zero) hsum
    (hu.mdifferentiable one_ne_zero) hδ x).trans ?_
  have : (1 + δ⁻¹) * u x ^ 2 * ∑ i, ‖mgradient I (g i) x‖ ^ 2 ≤ (1 + δ⁻¹) * G * u x ^ 2 := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG x) (by positivity))
      (sq_nonneg _)
  linarith

end Local

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The sharp Sobolev inequality on a closed manifold, up to `ε`.** On a compact Riemannian
manifold without boundary of dimension `n > 2`, with a continuous metric, let `K` exceed
`aₙ / Y(Sⁿ)`. There is a constant `C` such that
`(∫ |u| ^ pₙ dV) ^ (2 / pₙ) ≤ K ∫ |∇u|² dV + C ∫ u² dV` for every `C¹` function `u`. -/
theorem exists_integral_abs_rpow_rpow_le_mul_integral_mgradient_sq_add_mul_of_lt
    [I.Boundaryless] [T2Space M] [CompactSpace M] (hn : 2 < finrank ℝ E)
    {K : ℝ}
    (hK : conformalCoefficient (finrank ℝ E) / sphereYamabeConstant (finrank ℝ E) < K) :
    ∃ C : ℝ, ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 1 u →
      (∫ x, |u x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
          (2 / criticalExponent (finrank ℝ E)) ≤
        K * ∫ x, ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M +
          C * ∫ x, u x ^ 2 ∂riemannianVolume I M := by
  set n := finrank ℝ E
  set P := criticalExponent n
  set a := conformalCoefficient n
  set Y := sphereYamabeConstant n
  set dV := riemannianVolume I M
  have hY : 0 < Y := sphereYamabeConstant_pos (by omega)
  have ha : 0 < a := conformalCoefficient_pos hn
  -- A local distortion `η` with `(1 + η)² aₙ / Y(Sⁿ) < K`.
  obtain ⟨η, hη0, hηK⟩ : ∃ η > 0, (1 + η) ^ 2 * (a / Y) < K := by
    have hc : ContinuousAt (fun η : ℝ ↦ (1 + η) ^ 2 * (a / Y)) 0 := by fun_prop
    have h := hc.eventually (gt_mem_nhds (show (1 + (0 : ℝ)) ^ 2 * (a / Y) < K by simpa))
    exact (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (h.filter_mono nhdsWithin_le_nhds)).exists
  -- Cover `M` by finitely many neighbourhoods carrying the local inequality, and take smooth
  -- functions `gᵢ` subordinate to them with `∑ᵢ gᵢ² = 1`.
  choose V hVo hpV hV using fun p : M ↦
    exists_isOpen_sphereYamabeConstant_mul_integral_abs_rpow_rpow_le (I := I) hn p hη0
  obtain ⟨ι, _, c, g, hgV, hg1⟩ := isCompact_univ.exists_sum_sq_eq_one I (U := V)
    fun x _ ↦ (hVo x).mem_nhds (hpV x)
  have hsum (x : M) := hg1 x (mem_univ x)
  have hg (i : ι) : ContMDiff I 𝓘(ℝ) 1 (g i) := (g i).contMDiff.of_le (by simp)
  -- A bound `G` for `∑ᵢ |∇gᵢ|²`.
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_norm_sq_mgradient (hg i)).continuousOn
  refine ⟨(1 + η) * (a / Y) * ((1 + η⁻¹) * G), fun u hu ↦ ?_⟩
  -- The local inequality for each `gᵢ u`, divided by `Y(Sⁿ)`.
  have hloc (i : ι) : (∫ x, |g i x * u x| ^ P ∂dV) ^ (2 / P) ≤
      (1 + η) * (a / Y) * ∫ x, ‖mgradient I (⇑(g i) * u) x‖ ^ 2 ∂dV := by
    have h := hV (c i) (⇑(g i) * u) ((hg i).mul hu)
      (HasCompactSupport.mul_right (f := ⇑(g i)) (hgV i).1)
      (tsupport_mul_subset_left.trans (hgV i).2)
    simp only [Pi.mul_apply] at h
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hY]
    linarith
  have hgrad := sum_integral_norm_mgradient_mul_sq_le (fun i ↦ hg i) hsum
    (fun x ↦ (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hG x (mem_univ x))) hu hη0
  calc (∫ x, |u x| ^ P ∂dV) ^ (2 / P)
      ≤ ∑ i, (∫ x, |g i x * u x| ^ P ∂dV) ^ (2 / P) :=
        integral_abs_rpow_rpow_le_sum (two_lt_criticalExponent hn).le (fun i ↦ (hg i).continuous)
          hsum hu.continuous
    _ ≤ (1 + η) * (a / Y) * ∑ i, ∫ x, ‖mgradient I (⇑(g i) * u) x‖ ^ 2 ∂dV :=
        (Finset.sum_le_sum fun i _ ↦ hloc i).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + η) * (a / Y) *
          ((1 + η) * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV + (1 + η⁻¹) * G * ∫ x, u x ^ 2 ∂dV) := by
        gcongr
    _ = (1 + η) ^ 2 * (a / Y) * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV +
          (1 + η) * (a / Y) * ((1 + η⁻¹) * G) * ∫ x, u x ^ 2 ∂dV := by ring
    _ ≤ K * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV +
          (1 + η) * (a / Y) * ((1 + η⁻¹) * G) * ∫ x, u x ^ 2 ∂dV := by
        gcongr

/-- **The sharp Sobolev inequality on `H¹` of a closed manifold, up to `ε`.** On a compact
Riemannian manifold without boundary of dimension `n > 2`, with a continuous metric, let `K` exceed
`aₙ / Y(Sⁿ)`. There is a constant `C` such that every `w ∈ H¹(M)` satisfies
`(∫ |w| ^ pₙ dV) ^ (2 / pₙ) ≤ K D(w, w) + C ‖w‖²_{L²}`, where `D` is the Dirichlet form. -/
theorem exists_integral_abs_toLp_rpow_rpow_le_mul_dirichletForm_add_mul_of_lt
    [I.Boundaryless] [T2Space M] [CompactSpace M] (hn : 2 < finrank ℝ E)
    {K : ℝ}
    (hK : conformalCoefficient (finrank ℝ E) / sphereYamabeConstant (finrank ℝ E) < K) :
    ∃ C : ℝ, ∀ w : SobolevH1 I M,
      (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
          (2 / criticalExponent (finrank ℝ E)) ≤
        K * SobolevH1.dirichletForm w w + C * ‖SobolevH1.toLp w‖ ^ 2 := by
  set P := criticalExponent (finrank ℝ E)
  obtain ⟨C, hC⟩ :=
    exists_integral_abs_rpow_rpow_le_mul_integral_mgradient_sq_add_mul_of_lt (I := I) (M := M) hn hK
  refine ⟨C, fun w ↦ SobolevH1.induction_on w (isClosed_le ?_ ?_) fun u ↦ ?_⟩
  · exact ((SobolevH1.continuous_integral_abs_toLp_rpow hn
      (one_le_two.trans (two_lt_criticalExponent hn).le) (criticalExponent_def _).le).rpow_const
        fun _ ↦ Or.inr (div_nonneg zero_le_two (criticalExponent_pos hn).le))
  · exact (continuous_const.mul (SobolevH1.dirichletForm.continuous₂.comp
      (continuous_id.prodMk continuous_id))).add
        (continuous_const.mul (SobolevH1.toLp.continuous.norm.pow 2))
  -- On a smooth function, the three terms are the integrals of the smooth inequality.
  have hP : ∫ x, |SobolevH1.toLp (SobolevH1.ofSmooth u) x| ^ P ∂riemannianVolume I M =
      ∫ x, |u x| ^ P ∂riemannianVolume I M :=
    integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq u).mono fun x hx ↦ congrArg (|·| ^ P) hx)
  simp only [hP, SobolevH1.dirichletForm_ofSmooth, real_inner_self_eq_norm_sq,
    SobolevH1.norm_toLp_ofSmooth_sq]
  exact hC u (u.contMDiff.of_le (by simp))

end TauCeti.Yamabe
