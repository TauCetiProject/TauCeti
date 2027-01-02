/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Exponential.Jacobian
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real.WeightedProduct
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Bound
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Exponential.Local
import TauCeti.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.LeftRight

/-!
# Local lower bounds for reduced volume

On a permitted positive square-time slab, the regularized action of an admissible curve
divided by `2 * s` bounds reduced distance from above. For an injective family of endpoints,
the integral of the weighted Jacobian times `(4π)^(-dim/2)` bounds reduced volume from below.
The power of square-root time in the Jacobian cancels the time factor in
the volume normalization. The curves need not be minimizers. For local Euler solutions, the
inverse of the normalized displacement provides a common velocity domain for this inequality.
On compact subsets the integral tends to the corresponding Gaussian mass. Exhausting the
open velocity domain gives a lower bound for the short-time lower limit of reduced volume
by the Gaussian mass of the entire domain.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold ENNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T s : ℝ} {x : M} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integral of the weighted Jacobian of an admissible path family, multiplied by
`(4π)^(-dim/2)`, bounds reduced volume from below on an injective endpoint domain. The source
measure is normalized in the same basis as the Jacobian. The result applies to local reduced
Euler curves and to other competitors. -/
theorem _root_.Module.Basis.setLIntegral_weightedReducedActionJacobian_le_reducedVolume
    (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) {K : Set E}
    (hK : NullMeasurableSet K b.addHaar) (hs : 0 < s)
    (hslab : Icc (T - s ^ 2) T ⊆ S) (hinj : InjOn (fun Z ↦ Γ Z s) K)
    (hd : ∀ Z ∈ K, MDifferentiableAt 𝓘(ℝ, E) I (fun Y ↦ Γ Y s) Z)
    (hpaths : ∀ Z ∈ K, IsReducedActionPath I g T s x (Γ Z s) (Γ Z)) :
    ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
      (∫⁻ Z in K, ENNReal.ofReal (weightedReducedActionJacobian g T b Γ Z s) ∂b.addHaar) ≤
      reducedVolume I g S T x (s ^ 2) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let m := g (T - s ^ 2)
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨m.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    instIsContinuousRiemannianBundle m.toContinuousRiemannianMetric
  let f (y : M) := EReal.exp (-reducedDistance I g S T x y (s ^ 2))
  have hvol := (WithMetric.measurePreserving_ofWithMetric m).lintegral_comp_emb
    (WithMetric.measurableEmbedding_ofWithMetric m) f
  rw [reducedVolume_def, hvol, Real.mul_sq_rpow_div_two (by positivity), abs_of_pos hs,
    Real.rpow_neg hs.le, Real.rpow_natCast, ← div_eq_mul_inv,
    Module.finrank_eq_card_basis b]
  refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral ((fun Z ↦ Γ Z s) '' K) f) _)
  rw [b.setLIntegral_riemannianVolume_image_of_injOn₀ rfl hK hinj hd f,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ hK] with Z hZ
  have hdist := EReal.exp_monotone (EReal.neg_le_neg_iff.mpr
    ((hpaths Z hZ).reducedDistance_sq_le hs hslab))
  rw [← EReal.coe_neg, EReal.exp_coe] at hdist
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hdist _) _)
  have hJ := riemannianJacobian_nonneg (I := I) b (fun Y ↦ Γ Y s) Z
  have hC : 0 ≤ (4 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  simp only [weightedReducedActionJacobian_def, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (div_nonneg hC (pow_nonneg hs.le _)), ← ENNReal.ofReal_mul hJ]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

omit [LindelofSpace M] in
private theorem tendsto_weightedReducedActionJacobian_integral
    (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) {F : E → ℝ → ℝ} {K W : Set E} {a c : ℝ}
    (hK : IsCompact K) (hKW : K ⊆ W) (hac : 0 ∈ Ioo a c)
    (hF : ContinuousOn (fun p : E × ℝ ↦ F p.1 p.2) (W ×ˢ Ioo a c))
    (heq : ∀ Z ∈ W, ∀ s ∈ Ioo a c, 0 < s → weightedReducedActionJacobian g T b Γ Z s = F Z s) :
    Tendsto (fun s ↦ ∫⁻ Z in K, ENNReal.ofReal (weightedReducedActionJacobian g T b Γ Z s)
      ∂b.addHaar) (𝓝[>] 0) (𝓝 (∫⁻ Z in K, ENNReal.ofReal (F Z 0) ∂b.addHaar)) := by
  obtain ⟨d, hd, hdc⟩ := exists_between hac.2
  have hsub : Icc 0 d ⊆ Ioo a c := Icc_subset_Ioo hac.1 hdc
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF.mono (prod_mono hKW hsub))
  have htime : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc 0 d := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
      with s hs hs' using ⟨hs.le, hs'.le⟩
  have hlim : Tendsto (fun s ↦ ∫⁻ Z in K, ENNReal.ofReal (F Z s) ∂b.addHaar) (𝓝[>] 0)
      (𝓝 (∫⁻ Z in K, ENNReal.ofReal (F Z 0) ∂b.addHaar)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal C)
      ?_ ?_ ?_ ?_
    · filter_upwards [htime] with s hs
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        ((hF.uncurry_right s (hsub hs)).mono hKW)).aemeasurable hK.measurableSet
    · filter_upwards [htime] with s hs
      filter_upwards [ae_restrict_mem hK.measurableSet] with Z hZ
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Real.norm_eq_abs _ ▸
        hC (Z, s) ⟨hZ, hs⟩))
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
    · filter_upwards [ae_restrict_mem hK.measurableSet] with Z hZ
      have hc : ContinuousAt (F Z) 0 :=
        (hF.uncurry_left Z (hKW hZ)).continuousAt (Ioo_mem_nhds hac.1 hac.2)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, htime] with s hs hs'
  exact setLIntegral_congr_fun hK.measurableSet fun Z hZ ↦
    congrArg ENNReal.ofReal (heq Z (hKW hZ) s (hsub hs') hs).symm

/-- Near any initial velocity, the competitor density of one reduced Euler family tends to
the Gaussian density pointwise and its integrals converge on compact sets. At sufficiently
small positive square times `s`, `(4π)^(-dim/2)` times its integral bounds reduced volume from
below for all subsets of the injectivity neighborhood and all time sets containing `[T - s², T]`. -/
theorem exists_reducedEulerFamily_le_reducedVolume
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (Z₀ : E) (b : Module.Basis ι ℝ E)
    (U : Set (ℝ × E)) (hU : U ∈ 𝓝 (0, extChartAt I x x))
    (hchart : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x))
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U) :
    ∃ (Γ : E → ℝ → M) (β : E → ℝ → E × E) (V : Set E) (a c : ℝ),
      IsOpen V ∧ Z₀ ∈ V ∧ 0 ∈ Ioo a c ∧
      (∀ Z ∈ V, Γ Z 0 = x ∧ curveVelocity I (Γ Z) 0 = (2 : ℝ) • Z ∧
        β Z 0 = (extChartAt I x x, (2 : ℝ) • Z)) ∧
      (∀ Z ∈ V, ∀ s ∈ Ioo a c, Γ Z s = (extChartAt I x).symm (β Z s).1 ∧
        (β Z s).1 ∈ (extChartAt I x).target ∧ (s, (β Z s).1) ∈ U ∧
        HasDerivAt (β Z) (reducedPhase (squareTimeChartMetric g T x)
          (squareTimeChartScalar g T x) (s, β Z s)) s) ∧
      (∀ Z ∈ V, Tendsto (weightedReducedActionJacobian g T b Γ Z) (𝓝[>] 0)
        (𝓝 (Real.exp (-((g T).inner x Z Z)) * ((2 : ℝ) ^ Fintype.card ι *
          Real.sqrt (Matrix.of fun i j ↦ (g T).inner x (b i) (b j)).det)))) ∧
      (∀ K ⊆ V, IsCompact K → Tendsto
        (fun s ↦ ∫⁻ Z in K, ENNReal.ofReal (weightedReducedActionJacobian g T b Γ Z s) ∂b.addHaar)
        (𝓝[>] 0) (𝓝 (∫⁻ Z in K, ENNReal.ofReal (Real.exp (-((g T).inner x Z Z)) *
          ((2 : ℝ) ^ Fintype.card ι *
            Real.sqrt (Matrix.of fun i j ↦ (g T).inner x (b i) (b j)).det))
          ∂b.addHaar))) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo a c ∧ InjOn (fun Z ↦ Γ Z s) V ∧
        (∀ Z ∈ V, IsReducedActionPath I g T s x (Γ Z s) (Γ Z)) ∧
        ∀ (K : Set E), K ⊆ V → ∀ S : Set ℝ, Icc (T - s ^ 2) T ⊆ S →
          ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
            (∫⁻ Z in K, ENNReal.ofReal (weightedReducedActionJacobian g T b Γ Z s) ∂b.addHaar) ≤
            reducedVolume I g S T x (s ^ 2) := by
  obtain ⟨Γ, β, F, W, a, c, hW, hZ₀, hac, hΓ, hβ, hstart, hphase, hpaths, hF, hzero, heq, hlim⟩ :=
    exists_reducedEulerFamily_weightedJacobian g T x Z₀ b U hU hchart hG hR
  obtain ⟨V, hV, hZ, hVW, hinj⟩ := exists_injOn_reducedEulerEndpoint (I := I) (Γ := Γ)
    (by exact le_top) hW hZ₀ hac hβ.snd
    (fun Z hZ ↦ (hstart Z hZ).2.2) fun Z hZ r hr ↦ by
      obtain ⟨he, ht, _, hd⟩ := hphase Z hZ r hr
      refine ⟨by rw [he, (extChartAt I x).right_inv ht], ?_⟩
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', reducedPhase_fst] using
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r hd
  refine ⟨Γ, β, V, a, c, hV, hZ, hac, fun Z hz ↦ hstart Z (hVW hz),
    fun Z hz ↦ hphase Z (hVW hz), fun Z hz ↦ (hlim Z (hVW hz)).1, ?_, ?_⟩
  · intro K hKV hK
    have hKW := hKV.trans hVW
    have h := tendsto_weightedReducedActionJacobian_integral b Γ hK hKW hac hF heq
    rw [setLIntegral_congr_fun (μ := b.addHaar) hK.measurableSet
      (fun Z hz ↦ congrArg ENNReal.ofReal (hzero Z (hKW hz)))] at h
    exact h
  filter_upwards [self_mem_nhdsWithin, hinj.filter_mono (nhdsGT_le_nhdsNE 0)] with s hs h
  have hp := fun Z hZ ↦ hpaths Z (hVW hZ) s h.1 hs.le
  refine ⟨h.1, h.2, hp, fun K hKV S hS ↦ (mul_le_mul_right (lintegral_mono_set hKV) _).trans
    (b.setLIntegral_weightedReducedActionJacobian_le_reducedVolume
      Γ hV.measurableSet.nullMeasurableSet hs hS h.2 ?_ hp)⟩
  intro Z hZ
  exact ((hΓ.contMDiffAt ((hW.prod isOpen_Ioo).mem_nhds ⟨hVW hZ, h.1⟩)).comp Z
    (contDiff_prodMk_left s).contMDiff.contMDiffAt).mdifferentiableAt (by simp)

/-- The normalized Gaussian mass of any subset of the local Euler neighborhood bounds the
short-time lower limit of reduced volume from below. The time set must contain a backward
interval ending at `T`. -/
theorem exists_gaussianMass_le_liminf_reducedVolume
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (Z₀ : E) (b : Module.Basis ι ℝ E)
    (U : Set (ℝ × E)) (hU : U ∈ 𝓝 (0, extChartAt I x x))
    (hchart : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x))
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U) :
    ∃ V : Set E, IsOpen V ∧ Z₀ ∈ V ∧ ∀ K ⊆ V,
      ∀ (S : Set ℝ) {a : ℝ}, a < T → Icc a T ⊆ S →
        ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (∫⁻ Z in K, ENNReal.ofReal (Real.exp (-((g T).inner x Z Z)) *
            ((2 : ℝ) ^ Fintype.card ι *
              Real.sqrt (Matrix.of fun i j ↦ (g T).inner x (b i) (b j)).det))
            ∂b.addHaar) ≤ liminf (fun s ↦ reducedVolume I g S T x (s ^ 2)) (𝓝[>] 0) := by
  obtain ⟨Γ, _, V, _, _, hV, hZ, _, _, _, _, hlim, hbound⟩ :=
    exists_reducedEulerFamily_le_reducedVolume g T x Z₀ b U hU hchart hG hR
  refine ⟨V, hV, hZ, fun K hKV S a ha hS ↦ ?_⟩
  refine (mul_le_mul_right (lintegral_mono_set hKV) _).trans ?_
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  obtain ⟨A, hA, hAV, hmono, hsup⟩ :=
    hV.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  have hcover : ⋃ n, A n = V := by
    refine Subset.antisymm (iUnion_subset hAV) ?_
    intro Z hZ
    obtain ⟨n, hn⟩ := hsup {Z} isCompact_singleton (singleton_subset_iff.mpr hZ)
    exact mem_iUnion.mpr ⟨n, hn (mem_singleton _)⟩
  rw [← hcover, setLIntegral_iUnion_of_directed _ hmono.directed_le, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((4 * Real.pi) ^
    (-(Module.finrank ℝ E : ℝ) / 2))) (hlim _ (hAV n) (hA n)) (Or.inr ENNReal.ofReal_ne_top)
  rw [← h.liminf_eq]
  refine liminf_le_liminf ?_
  have htime : ∀ᶠ s in 𝓝[>] (0 : ℝ), a < T - s ^ 2 := by
    have hc : ContinuousAt (fun s : ℝ ↦ T - s ^ 2) 0 := by fun_prop
    exact (hc.eventually (lt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hbound, htime] with s hs ht
  exact hs.2.2.2 _ (hAV n) S
    ((Icc_subset_Icc ht.le le_rfl).trans hS)

end TauCeti.Manifold
