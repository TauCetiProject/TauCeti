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
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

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

/-- A distortion `δ ∈ (0, 1)` with `(1 + δ) ³ / (1 - δ) < 1 + η`, for any `η > 0`. -/
private lemma exists_pow_three_div_lt {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, (1 + δ) ^ 3 / (1 - δ) < 1 + η := by
  have hc : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ 3 / (1 - δ)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h0 : (1 + (0 : ℝ)) ^ 3 / (1 - 0) < 1 + η := by norm_num; linarith
  have h := hc.eventually (gt_mem_nhds h0)
  exact (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (h.filter_mono nhdsWithin_le_nhds)).exists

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
  -- A coordinate ball on which the chart density is within a factor `1 ± δ` of its value at `p`
  -- and coordinate differentials, measured with the metric at `p`, are at most `1 + δ` times
  -- gradients.
  obtain ⟨R, hR, hRt, hball⟩ := exists_ball_subset_target_chartVolumeDensity_mem_Icc (I := I) p
    hδ0 (eventually_norm_fderiv_comp_extChartAt_symm_comp_le_mul_norm_mgradient (I := I) p
      (lt_add_of_pos_right 1 hδ0))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) (R / 4), isOpen_extChartAt_preimage' p isOpen_ball,
    ⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩, fun w hw hwc hwV ↦ ?_⟩
  -- The coordinate expression `W` of `w`, and its Euclidean transplant `v`.
  obtain ⟨W, hW, hWc, hWt, hWw⟩ := exists_contDiff_eq_comp_extChartAt_symm p (by positivity)
    (by linarith) hRt hw hwV
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ W (φ p + L.symm z)
  have hv : ContDiff ℝ 1 v := hW.comp (contDiff_const.add L.symm.contDiff)
  have hvc : HasCompactSupport v := by
    simpa [Function.comp_def] using
      hWc.comp_homeomorph (L.symm.toHomeomorph.trans (Homeomorph.addLeft (φ p)))
  have hmass := integral_abs_rpow_le_mul_integral_abs_rpow_of_eq_comp_extChartAt_symm p
    (by linarith) hP hRt (fun y hy ↦ (hball y hy).2.2) L hmap hw.continuous hwc
    (hwV.trans (inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by linarith)))))
    hv.continuous hvc fun y hy ↦ by
      rw [← hWw y (hRt hy)]
      simp only [v, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg W (add_sub_cancel _ _)
  have hgrad (y : E) (hy : y ∈ ball (φ p) R) (f : M → ℝ) :
      ‖(fderiv ℝ (f ∘ φ.symm) y ∘L
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
        TangentSpace I p →L[ℝ] ℝ)‖ ≤ (1 + δ) * ‖mgradient I f (φ.symm y)‖ := by
    have h := (hball y hy).1 f
    rwa [φ.right_inv (hRt hy)] at h
  have henergy := mul_integral_norm_fderiv_sq_le_mul_integral_norm_mgradient_sq p hδ0.le hδ1 hRt
    (fun y hy ↦ (hball y hy).2.1) hgrad L O hLO hmap hw hwc hWt (fun y hy ↦ hWw y (hRt hy))
  have hsharp := sphereYamabeConstant_mul_rpow_le_conformalCoefficient_mul_integral
    (E := EuclideanSpace ℝ (Fin n)) (by rwa [finrank_euclideanSpace_fin]) hv hvc
  rw [finrank_euclideanSpace_fin] at hsharp
  exact mul_rpow_le_of_distortion (sphereYamabeConstant_pos (by omega))
    (conformalCoefficient_pos hn).le (two_lt_criticalExponent hn) hδ0 hδ1 hδη
    (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _) hmass hsharp henergy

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
    have h0 : (1 + (0 : ℝ)) ^ 2 * (a / Y) < K := by simpa
    have h := hc.eventually (gt_mem_nhds h0)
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
        integral_abs_rpow_rpow_le_sum_of_sum_sq_eq_one (two_lt_criticalExponent hn).le
          (fun i ↦ (hg i).continuous) hsum hu.continuous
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
