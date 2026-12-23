/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Calculus.Rademacher
public import TauCeti.MeasureTheory.Function.Coarea.Integral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Lp.ProdLp.Lipschitz
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Critical-rank fibre nullity and the coarea formula for Lipschitz maps

Let `E` and `F` be finite-dimensional real inner product spaces of dimensions `n` and `m`, and let
`J f x = (fderiv ℝ f x)†.normDet` be the coarea Jacobian of `f : E → F`. Together with the regular
coarea formulas in `TauCeti.MeasureTheory.Function.Coarea.Basic` and
`TauCeti.MeasureTheory.Function.Coarea.Integral`, this file removes the full-rank differentiability
hypothesis for Lipschitz and locally Lipschitz maps:

* **Critical-rank points have almost everywhere null fibres.** If `f` is differentiable at every
  point of `s` and `J f = 0` on `s` (equivalently, `fderiv ℝ f x` is not surjective), then for
  almost every `y : F` the fibre `s ∩ f ⁻¹' {y}` is null for `μHE[n - m]`. Neither measurability of
  `s`, nor a Lipschitz bound, nor `m ≤ n` is needed.
* **Unweighted, weighted `ℝ≥0∞`, and Radon-Nikodym pushforward coarea formulas.** If `f` is locally
  Lipschitz on an open neighbourhood of a Lebesgue-measurable set `s` (in particular, if `f` is
  locally Lipschitz or Lipschitz on `E`), then
  `∫⁻ y, μHE[n - m] (s ∩ f ⁻¹' {y}) = ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x)†.normDet`, the
  weighted `ℝ≥0∞` coarea identity holds whenever `x ↦ ENNReal.ofReal (J f x) * w x` is
  `volume.restrict s`-almost-everywhere measurable, and (adapting
  `MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar` in
  `Mathlib.MeasureTheory.Function.Jacobian`) pushing forward
  `(volume.restrict s).withDensity (ENNReal.ofReal (J f ·) * w ·)` along `f` produces `volume`
  weighted by the fibre Hausdorff integrals of `w`.
* **Finiteness and real-valued integration.** When `x ↦ (fderiv ℝ f x)†.normDet` is integrable on
  `s`, almost every fibre `s ∩ f ⁻¹' {y}` has finite `μHE[n - m]`-measure, the real-valued fibre
  measure `y ↦ μHE[n - m].real (s ∩ f ⁻¹' {y})` is integrable, and its Bochner integral equals
  `∫ x in s, (fderiv ℝ f x)†.normDet`.

## The argument

When `n < m`, `f` sends `s` to a Lebesgue-null set by
`DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank`, so almost every fibre of `s` is
empty. When `m ≤ n`, `s` is covered by Borel pieces on which `f` is Lipschitz with bounded
derivative, and inner regularity plus Eilenberg's inequality reduces to compact sets `K`. Over a
compact `K`, consider `p ε (x, z) = f x + ε • z` on `S = K × B(0, 1)` inside the Euclidean product
`E ×₂ F`. For `ε ≠ 0`, `p ε` has surjective derivative on `S`, so the regular coarea formula equates
`∫⁻ y, μHE[n] (S ∩ p ε ⁻¹' {y})` with `∫⁻ w in S, J (p ε) w`. Slicing each `p ε`-fibre by the
`1`-Lipschitz projection `(x, z) ↦ z`, Eilenberg's inequality, Tonelli's theorem, and translation
invariance on `F` bound `volume (B(0, 1)) * ∫⁻ u, μH[n - m] (K ∩ f ⁻¹' {u})` above by a constant
multiple of `∫⁻ w in S, J (p ε) w`. As `ε → 0`, the derivative of `p ε` tends to `(v, u) ↦ D f x v`,
which is not surjective on `K`, so dominated convergence sends the upper bound to zero.

For a map locally Lipschitz on an open set `U`, Rademacher's theorem
(`LocallyLipschitzOn.ae_differentiableAt_of_mem`) makes the nondifferentiability locus in `U`
Lebesgue-null, hence fibrewise null almost everywhere by a countable Eilenberg cover, while the
critical-rank theorem handles the differentiable points with nonsurjective derivative. The remaining
points form the Borel regular locus where `Coarea.Basic` and `Coarea.Integral` apply.

## Main declarations

* `TauCeti.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_normDet_adjoint_fderiv_eq_zero`,
  `TauCeti.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_not_surjective_fderiv`:
  critical-rank points have almost everywhere null fibres.
* `ae_restrict_inter_setOf_regular_preimage_eq` (in `LocallyLipschitzOn`, `LocallyLipschitz`, and
  `LipschitzWith`): on almost every fibre, restricting `μHE[n - m]` to the fibre agrees with
  restricting to its regular part.
* `ae_euclideanHausdorffMeasure_inter_setOf_normDet_adjoint_fderiv_eq_zero_inter_preimage_eq_zero`
  (in `LocallyLipschitzOn`) and
  `ae_euclideanHausdorffMeasure_setOf_normDet_adjoint_fderiv_eq_zero_inter_preimage_eq_zero` (in
  `LocallyLipschitz` and `LipschitzWith`): the coarea Sard lemma.
* `lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv`,
  `lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber`, and
  `map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_inter_preimage`
  (in `LocallyLipschitzOn`, `LocallyLipschitz`, and `LipschitzWith`): unweighted, weighted `ℝ≥0∞`,
  and Radon-Nikodym pushforward coarea formulas.
* `LipschitzOnWith.normDet_adjoint_fderiv_le`, `LipschitzWith.normDet_adjoint_fderiv_le`,
  `LipschitzOnWith.integrableOn_normDet_adjoint_fderiv`,
  `LipschitzWith.integrableOn_normDet_adjoint_fderiv`,
  `LocallyLipschitzOn.integrableOn_normDet_adjoint_fderiv_of_isCompact`: Hadamard bounds and
  integrability of the coarea Jacobian on finite-measure or compact sets.
* `ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn`,
  `integrable_euclideanHausdorffMeasure_real_inter_preimage`, and
  `integral_euclideanHausdorffMeasure_real_inter_preimage_eq_integral_normDet_adjoint_fderiv` (in
  `LocallyLipschitzOn`, `LocallyLipschitz`, and `LipschitzWith`): fibre finiteness and the
  real-valued coarea formula.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §3.4.2–3.4.3 (the coarea formula for Lipschitz maps, proved via the perturbation `f x + ε z`).
* H. Federer, *Geometric Measure Theory*, Theorem 3.2.11–3.2.12 (the coarea formula).
-/

public section

open Filter Function MeasureTheory Measure Metric Module Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- The perturbation slab `K × ball 0 1` inside `WithLp 2 (E × F)`. -/
private def coareaPerturbSlab (F : Type*) [PseudoMetricSpace F] [Zero F] {E : Type*} (K : Set E) :
    Set (WithLp 2 (E × F)) :=
  {w | w.fst ∈ K ∧ w.snd ∈ ball (0 : F) 1}

/-- When `K` is compact, the perturbation slab `K × ball 0 1` is Borel measurable. -/
private theorem measurableSet_coareaPerturbSlab {E F : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace F] [Zero F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {K : Set E} (hK : IsCompact K) :
    MeasurableSet (coareaPerturbSlab F K) :=
  (hK.isClosed.measurableSet.preimage
    (measurable_fst.comp (WithLp.measurable_ofLp 2 (E × F)))).inter
    (isOpen_ball.measurableSet.preimage
      (measurable_snd.comp (WithLp.measurable_ofLp 2 (E × F))))

/-- When `K` is compact, the perturbation slab `K × ball 0 1` has finite Lebesgue measure. -/
private theorem volume_coareaPerturbSlab_ne_top (F : Type*) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {K : Set E} (hK : IsCompact K) :
    volume (coareaPerturbSlab F K) ≠ ∞ :=
  (((WithLp.prod_lipschitzWith_toLp 2 E F).isBounded_image
    (hK.isBounded.prod (isBounded_ball (x := (0 : F)) (r := 1)))).subset
    fun w hw ↦ ⟨WithLp.ofLp w, hw, rfl⟩).measure_lt_top.ne

/-- Intersecting a `(w ↦ f w.fst + ε • w.snd)`-fibre of `coareaPerturbSlab F K` with the slice
`WithLp.snd ⁻¹' {z}` (`z ∈ ball 0 1`) gives the slice embedding of `K ∩ f ⁻¹' {y - ε • z}`. -/
private theorem coareaPerturbSlab_inter_preimage_inter_snd_preimage {E F : Type*}
    [NormedAddCommGroup F] [SMul ℝ F] (f : E → F) (K : Set E) (ε : ℝ) (y : F) {z : F}
    (hz : z ∈ ball (0 : F) 1) :
    (coareaPerturbSlab F K ∩ (fun w ↦ f w.fst + ε • w.snd) ⁻¹' {y}) ∩ WithLp.snd ⁻¹' {z} =
      (fun x : E ↦ WithLp.toLp 2 (x, z)) '' (K ∩ f ⁻¹' {y - ε • z}) := by
  ext w
  simp only [coareaPerturbSlab, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
    mem_image]
  constructor
  · rintro ⟨⟨⟨hwK, -⟩, hpw⟩, rfl⟩
    exact ⟨w.fst, ⟨hwK, eq_sub_of_add_eq hpw⟩, (WithLp.ext_iff 2).2 (Prod.ext rfl rfl)⟩
  · rintro ⟨x, ⟨hxK, hfx⟩, rfl⟩
    simp [hxK, hz, hfx]

/-- The linear model `(v, u) ↦ A v + ε • u` on `WithLp 2 (E × F)` of the derivative of
`(x, z) ↦ f x + ε • z`. -/
private noncomputable def coareaPerturbDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ)
    (A : E →L[ℝ] F) : WithLp 2 (E × F) →L[ℝ] F :=
  A ∘L WithLp.fstL 2 ℝ E F + ε • WithLp.sndL 2 ℝ E F

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {f : E → F} {s : Set E}

omit [FiniteDimensional ℝ E] in
/-- Slicing a `(w ↦ f w.fst + ε • w.snd)`-fibre of `coareaPerturbSlab F K` along `WithLp.snd`
bounds `∫⁻ z in ball 0 1, μH[dim E - dim F] (K ∩ f ⁻¹' {y - ε • z})` via Eilenberg's inequality. -/
private theorem setLIntegral_ball_hausdorffMeasure_inter_preimage_le
    (f : E → F) (K : Set E) (hdim : finrank ℝ F ≤ finrank ℝ E) (ε : ℝ) (y : F) :
    ∫⁻ z in ball (0 : F) 1,
      μH[((finrank ℝ E - finrank ℝ F : ℕ) : ℝ)] (K ∩ f ⁻¹' {y - ε • z}) ≤
    volume (ball (0 : F) 1) *
      μH[(finrank ℝ E : ℝ)]
        (coareaPerturbSlab F K ∩ (fun w ↦ f w.fst + ε • w.snd) ⁻¹' {y}) := by
  set k := finrank ℝ E - finrank ℝ F
  have hsnd_lip : LipschitzWith 1 (WithLp.snd : WithLp 2 (E × F) → F) :=
    WithLp.prod_lipschitzWith_snd
  have hdim_add : (finrank ℝ F : ℝ) + (k : ℝ) = (finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hdim
  calc ∫⁻ z in ball (0 : F) 1, μH[(k : ℝ)] (K ∩ f ⁻¹' {y - ε • z})
      = ∫⁻ z in ball (0 : F) 1, μH[(k : ℝ)]
          ((coareaPerturbSlab F K ∩ (fun w ↦ f w.fst + ε • w.snd) ⁻¹' {y}) ∩
            WithLp.snd ⁻¹' {z}) :=
        setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
          rw [coareaPerturbSlab_inter_preimage_inter_snd_preimage f K ε y hz,
            (WithLp.isometry_toLp_prodMk_right 2 z).hausdorffMeasure_image (Or.inl k.cast_nonneg)]
    _ ≤ ∫⁻ z : F, μH[(k : ℝ)]
          ((coareaPerturbSlab F K ∩ (fun w ↦ f w.fst + ε • w.snd) ⁻¹' {y}) ∩
            WithLp.snd ⁻¹' {z}) :=
        setLIntegral_le_lintegral _ _
    _ ≤ volume (ball (0 : F) 1) * 1 ^ finrank ℝ F * μH[(finrank ℝ F : ℝ) + (k : ℝ)]
          (coareaPerturbSlab F K ∩ (fun w ↦ f w.fst + ε • w.snd) ⁻¹' {y}) :=
        hsnd_lip.lipschitzOnWith.lintegral_hausdorffMeasure_inter_preimage_le volume
    _ = volume (ball (0 : F) 1) * μH[(finrank ℝ E : ℝ)]
          (coareaPerturbSlab F K ∩ (fun w ↦ f w.fst + ε • w.snd) ⁻¹' {y}) := by
        simp [hdim_add]

/-- Slicing `coareaPerturbSlab F K` by `p ε (x, z) = f x + ε • z` (`ε ≠ 0`) and then by
`w ↦ w.snd` bounds `c * (volume (ball 0 1) * ∫⁻ u, μH[dim E - dim F] (K ∩ f ⁻¹' {u}))` above by
`volume (ball 0 1)` times
`∫⁻ w in coareaPerturbSlab F K, (coareaPerturbDeriv ε (fderiv ℝ f w.fst))†.normDet`. -/
private theorem mul_lintegral_hausdorffMeasure_le_setLIntegral_coareaPerturbDeriv
    {K : Set E} (hK : IsCompact K) (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ f x) {ε : ℝ} (hε : ε ≠ 0) :
    (addHaarScalarFactor
        (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E)))) μH[(finrank ℝ E : ℝ)] : ℝ≥0∞) *
      (volume (ball (0 : F) 1) *
        ∫⁻ u : F, μH[((finrank ℝ E - finrank ℝ F : ℕ) : ℝ)] (K ∩ f ⁻¹' {u})) ≤
      volume (ball (0 : F) 1) *
        ∫⁻ w in coareaPerturbSlab F K,
          ENNReal.ofReal (coareaPerturbDeriv ε (fderiv ℝ f w.fst)).adjoint.normDet := by
  have hSm : MeasurableSet (coareaPerturbSlab F K) := measurableSet_coareaPerturbSlab hK
  have hdimW : finrank ℝ (WithLp 2 (E × F)) - finrank ℝ F = finrank ℝ E := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E F).toLinearEquiv.finrank_eq, Module.finrank_prod,
      Nat.add_sub_cancel]
  let p (w : WithLp 2 (E × F)) : F := f w.fst + ε • w.snd
  have hp_deriv {w : WithLp 2 (E × F)} (hw : w ∈ coareaPerturbSlab F K) :
      HasFDerivAt p (coareaPerturbDeriv ε (fderiv ℝ f w.fst)) w :=
    ((hd w.fst hw.1).hasFDerivAt.comp w (WithLp.fstL 2 ℝ E F).hasFDerivAt).add
      ((WithLp.sndL 2 ℝ E F).hasFDerivAt.const_smul ε)
  have hD_surj (A : E →L[ℝ] F) : Surjective (coareaPerturbDeriv ε A) := fun v ↦
    ⟨WithLp.toLp 2 (0, ε⁻¹ • v), by simp [coareaPerturbDeriv, smul_inv_smul₀ hε]⟩
  -- Since `p` has surjective derivative on the slab, the regular coarea formula applies.
  have hco : ∫⁻ y : F, μHE[finrank ℝ E] (coareaPerturbSlab F K ∩ p ⁻¹' {y}) =
      ∫⁻ w in coareaPerturbSlab F K,
        ENNReal.ofReal (coareaPerturbDeriv ε (fderiv ℝ f w.fst)).adjoint.normDet := by
    rw [← hdimW,
      lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
        hSm.nullMeasurableSet (fun _ hw ↦ (hp_deriv hw).differentiableAt)
        (fun _ hw ↦ by rw [(hp_deriv hw).fderiv]; exact hD_surj _)]
    exact setLIntegral_congr_fun hSm fun _ hw ↦ by rw [(hp_deriv hw).fderiv]
  set k := finrank ℝ E - finrank ℝ F
  let ϕ : F → ℝ≥0∞ := fun u ↦ μH[(k : ℝ)] (K ∩ f ⁻¹' {u})
  have hϕm : Measurable ϕ :=
    hK.measurable_hausdorffMeasure_inter_preimage
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (k : ℝ)
  let c := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    μH[(finrank ℝ E : ℝ)]
  calc (c : ℝ≥0∞) * (volume (ball (0 : F) 1) * ∫⁻ u : F, ϕ u)
      = (c : ℝ≥0∞) * ∫⁻ y : F, ∫⁻ z in ball (0 : F) 1, ϕ (y - ε • z) := by
        rw [lintegral_setLIntegral_sub_right hϕm.aemeasurable
          (measurable_const_smul ε).aemeasurable]
    _ ≤ (c : ℝ≥0∞) * ∫⁻ y : F,
          volume (ball (0 : F) 1) * μH[(finrank ℝ E : ℝ)] (coareaPerturbSlab F K ∩ p ⁻¹' {y}) := by
        gcongr with y
        exact setLIntegral_ball_hausdorffMeasure_inter_preimage_le f K hdim ε y
    _ = volume (ball (0 : F) 1) *
          ∫⁻ y : F, μHE[finrank ℝ E] (coareaPerturbSlab F K ∩ p ⁻¹' {y}) := by
        rw [lintegral_const_mul' _ _ measure_ball_lt_top.ne,
          lintegral_euclideanHausdorffMeasure (finrank ℝ E), mul_left_comm]
    _ = volume (ball (0 : F) 1) * ∫⁻ w in coareaPerturbSlab F K,
          ENNReal.ofReal (coareaPerturbDeriv ε (fderiv ℝ f w.fst)).adjoint.normDet := by
        rw [hco]

/-- As `ε → 0`, dominated convergence sends
`∫⁻ w in coareaPerturbSlab F K, (coareaPerturbDeriv ε (fderiv ℝ f w.fst))†.normDet` to `0` whenever
`K` is compact, `‖fderiv ℝ f‖ ≤ R` on `K`, and `(fderiv ℝ f x)†.normDet = 0` on `K`. -/
private theorem tendsto_setLIntegral_coareaPerturbDeriv_nhds_zero
    {K : Set E} (hK : IsCompact K) (R : ℝ)
    (h0 : ∀ x ∈ K, (fderiv ℝ f x).adjoint.normDet = 0)
    (hR' : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ R) :
    Tendsto
      (fun ε : ℝ ↦
        ∫⁻ w in coareaPerturbSlab F K,
          ENNReal.ofReal (coareaPerturbDeriv ε (fderiv ℝ f w.fst)).adjoint.normDet)
      (𝓝 0) (𝓝 0) := by
  have hSm : MeasurableSet (coareaPerturbSlab F K) := measurableSet_coareaPerturbSlab hK
  have hcont : Continuous fun L : WithLp 2 (E × F) →L[ℝ] F ↦ L.adjoint.normDet :=
    ContinuousLinearMap.continuous_normDet_adjoint
  have hDcont : Continuous fun q : ℝ × (E →L[ℝ] F) ↦ coareaPerturbDeriv q.1 q.2 :=
    (continuous_snd.clm_comp continuous_const).add (continuous_fst.smul continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : E →L[ℝ] F) R)
    |>.exists_bound_of_continuousOn (hcont.comp hDcont).continuousOn
  have hlim : Tendsto
      (fun ε : ℝ ↦ ∫⁻ w in coareaPerturbSlab F K,
        ENNReal.ofReal (coareaPerturbDeriv ε (fderiv ℝ f w.fst)).adjoint.normDet) (𝓝 0)
      (𝓝 (∫⁻ w in coareaPerturbSlab F K,
        ENNReal.ofReal (coareaPerturbDeriv 0 (fderiv ℝ f w.fst)).adjoint.normDet)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal M)
      (Eventually.of_forall fun ε ↦ ?_) ?_ ?_ (Eventually.of_forall fun w ↦ ?_)
    · exact ENNReal.measurable_ofReal.comp ((hcont.comp ((continuous_id.clm_comp
        continuous_const).add continuous_const)).measurable.comp
        ((measurable_fderiv ℝ f).comp (WithLp.continuous_fst 2 E F).measurable))
    · filter_upwards [Icc_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0) zero_lt_one] with ε hε
      refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun w hw ↦ ?_)
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
        (hM (ε, fderiv ℝ f w.fst) ⟨hε, mem_closedBall_zero_iff.2 (hR' w.fst hw.1)⟩))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_coareaPerturbSlab_ne_top F hK)
    · exact (ENNReal.continuous_ofReal.comp (hcont.comp
        (hDcont.comp (continuous_id.prodMk continuous_const)))).tendsto 0
  have hzero : ∫⁻ w in coareaPerturbSlab F K,
      ENNReal.ofReal (coareaPerturbDeriv 0 (fderiv ℝ f w.fst)).adjoint.normDet = 0 := by
    refine (setLIntegral_congr_fun hSm fun w hw ↦ ?_).trans lintegral_zero
    have hns : ¬Surjective (coareaPerturbDeriv 0 (fderiv ℝ f w.fst)) := by
      intro hsurj
      refine (ContinuousLinearMap.normDet_adjoint_eq_zero_iff.1 (h0 w.fst hw.1)) fun v ↦ ?_
      obtain ⟨u, hu⟩ := hsurj v
      exact ⟨u.fst, by simpa [coareaPerturbDeriv] using hu⟩
    rw [ContinuousLinearMap.normDet_adjoint_eq_zero_iff.2 hns, ENNReal.ofReal_zero]
  rwa [hzero] at hlim

/-- Critical-rank fibre nullity on a compact set `K` where `fderiv ℝ f` is bounded and
`dim F ≤ dim E`, proved by combining the slicing lower bound on `coareaPerturbSlab F K` with
dominated convergence as `ε → 0`. -/
private theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_isCompact
    {K : Set E} (hK : IsCompact K) (R : ℝ) (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (h0 : ∀ x ∈ K, (fderiv ℝ f x).adjoint.normDet = 0)
    (hR' : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ R) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (K ∩ f ⁻¹' {y}) = 0 := by
  set k := finrank ℝ E - finrank ℝ F
  let B : Set F := ball 0 1
  let c := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    μH[(finrank ℝ E : ℝ)]
  let ϕ : F → ℝ≥0∞ := fun u ↦ μH[(k : ℝ)] (K ∩ f ⁻¹' {u})
  have hϕm : Measurable ϕ :=
    hK.measurable_hausdorffMeasure_inter_preimage
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (k : ℝ)
  have hB_fin : volume B < ∞ := measure_ball_lt_top
  have hlim : Tendsto
      (fun ε : ℝ ↦ volume B *
        ∫⁻ w in coareaPerturbSlab F K,
          ENNReal.ofReal (coareaPerturbDeriv ε (fderiv ℝ f w.fst)).adjoint.normDet)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      ((tendsto_setLIntegral_coareaPerturbDeriv_nhds_zero hK R h0 hR').mono_left
        nhdsWithin_le_nhds)
      (Or.inr hB_fin.ne)
  have hprod0 : (c : ℝ≥0∞) * (volume B * ∫⁻ u : F, ϕ u) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun _ hε ↦
      mul_lintegral_hausdorffMeasure_le_setLIntegral_coareaPerturbDeriv hK hdim hd hε))
  have hc0 : (c : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (finrank ℝ E))
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume (0 : F) one_pos).ne'
  have hint0 : ∫⁻ u : F, ϕ u = 0 := by
    rcases mul_eq_zero.1 hprod0 with hc | hBint
    · exact (hc0 hc).elim
    rcases mul_eq_zero.1 hBint with hB | hint
    · exact (hB0 hB).elim
    exact hint
  filter_upwards [(lintegral_eq_zero_iff hϕm).1 hint0] with y hy
  exact euclideanHausdorffMeasure_eq_zero_iff.2 hy

/-- **Critical-rank points have almost everywhere null fibres.** Let `E` and `F` be
finite-dimensional real inner product spaces. If `f : E → F` is differentiable at every point of `s`
and its coarea Jacobian `(fderiv ℝ f x)†.normDet` vanishes on `s`, then almost every fibre
`s ∩ f ⁻¹' {y}` is null for `μHE[dim E - dim F]`. Neither measurability of `s`, nor a Lipschitz
hypothesis, nor `dim F ≤ dim E` is required. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_normDet_adjoint_fderiv_eq_zero
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (h0 : ∀ x ∈ s, (fderiv ℝ f x).adjoint.normDet = 0) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) = 0 := by
  by_cases hEF : finrank ℝ E < finrank ℝ F
  · have himg : volume (f '' s) = 0 :=
      (DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank volume
        (fun x hx ↦ (hd x hx).differentiableWithinAt) hEF)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 himg] with y hy
    have hemp : s ∩ f ⁻¹' {y} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx.1, hx.2⟩
    simp [hemp]
  replace hEF : finrank ℝ F ≤ finrank ℝ E := not_lt.1 hEF
  -- Cover `s` by Borel pieces on which `fderiv ℝ f` is bounded and `f` is Lipschitz.
  let T : ℕ → Set E := fun r ↦
    ({x | DifferentiableAt ℝ f x} ∩ {x | (fderiv ℝ f x).adjoint.normDet = 0}) ∩
      {x | ‖fderiv ℝ f x‖ ≤ r}
  have hTm (r : ℕ) : MeasurableSet (T r) :=
    (((measurableSet_of_differentiableAt ℝ f).inter
      (measurableSet_eq_fun (measurable_normDet_adjoint_fderiv f) measurable_const)).inter
      (measurableSet_le (measurable_fderiv ℝ f).norm measurable_const))
  choose t A _ ht_meas ht_cover ht_approx _ using fun r ↦
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f (T r) (fderiv ℝ f)
      (fun x hx ↦ hx.1.1.hasFDerivAt.hasFDerivWithinAt) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
  let P (p : ℕ × ℕ) : Set E := T p.1 ∩ t p.1 p.2
  have hPnull (p : ℕ × ℕ) : ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (P p ∩ f ⁻¹' {y}) = 0 := by
    have hPlip : LocallyLipschitzOn (P p) f :=
      (lipschitzOnWith_iff_restrict.2 (ht_approx p.1 p.2).lipschitzWith).locallyLipschitzOn
    exact (hPlip.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_iff_forall_isCompact volume
      ((hTm p.1).inter (ht_meas p.1 p.2)).nullMeasurableSet le_add_tsub).2 fun K hKP hKc ↦
        ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_isCompact hKc p.1 hEF
          (fun x hx ↦ (hKP hx).1.1.1) (fun x hx ↦ (hKP hx).1.1.2) (fun x hx ↦ (hKP hx).1.2)
  have hsP : s ⊆ ⋃ p, P p := fun x hxs ↦ by
    obtain ⟨r, hr⟩ := exists_nat_ge ‖fderiv ℝ f x‖
    have hxT : x ∈ T r := ⟨⟨hd x hxs, h0 x hxs⟩, hr⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (ht_cover r hxT)
    exact mem_iUnion.2 ⟨(r, j), hxT, hj⟩
  filter_upwards [ae_all_iff.2 hPnull] with y hy
  exact measure_mono_null ((inter_subset_inter_left _ hsP).trans_eq (iUnion_inter _ _))
    (measure_iUnion_null hy)

/-- If `f` is differentiable at every point of `s` with nonsurjective derivative, then almost every
fibre `s ∩ f ⁻¹' {y}` is null for `μHE[dim E - dim F]`. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_not_surjective_fderiv
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hns : ∀ x ∈ s, ¬Surjective (fderiv ℝ f x)) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) = 0 :=
  ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_normDet_adjoint_fderiv_eq_zero hd
    fun x hx ↦ ContinuousLinearMap.normDet_adjoint_eq_zero_iff.2 (hns x hx)

end TauCeti

/-! ### Locally Lipschitz maps -/

namespace LocallyLipschitzOn

open TauCeti

section Coarea

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {U s : Set E} {f : E → F}

/-- On an open set `U` where `f` is locally Lipschitz, the points of `U` outside the regular coarea
locus have null `(dim E - dim F)`-dimensional fibre measure for almost every `y : F`. -/
theorem ae_euclideanHausdorffMeasure_sdiff_setOf_regular_inter_preimage_eq_zero
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ((U \ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}) ∩ f ⁻¹' {y}) = 0 := by
  let N := {x ∈ U | ¬DifferentiableAt ℝ f x}
  let C := {x ∈ U | DifferentiableAt ℝ f x ∧ ¬Surjective (fderiv ℝ f x)}
  have hvol : volume N = 0 :=
    measure_eq_zero_iff_ae_notMem.2 <|
      (hf.ae_differentiableAt_of_mem hU).mono fun _ hx hxN ↦ hxN.2 (hx hxN.1)
  have hN_vol : μHE[finrank ℝ F + (finrank ℝ E - finrank ℝ F)] N = 0 :=
    euclideanHausdorffMeasure_eq_zero_of_volume_eq_zero hvol le_add_tsub
  have hN_fib : ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (N ∩ f ⁻¹' {y}) = 0 :=
    (hf.mono fun _ (hx : _ ∈ N) ↦ hx.1).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
      volume hN_vol
  have hC_fib : ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (C ∩ f ⁻¹' {y}) = 0 :=
    ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_not_surjective_fderiv
      (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
  filter_upwards [hN_fib, hC_fib] with y hyN hyC
  refine measure_mono_null (t := (N ∩ f ⁻¹' {y}) ∪ (C ∩ f ⁻¹' {y}))
    (fun x ⟨⟨hxU, hxG⟩, hxy⟩ ↦ ?_) (measure_union_null hyN hyC)
  by_cases hd : DifferentiableAt ℝ f x
  · exact Or.inr ⟨⟨hxU, hd, fun hs ↦ hxG ⟨hd, hs⟩⟩, hxy⟩
  · exact Or.inl ⟨⟨hxU, hd⟩, hxy⟩

/-- **Coarea Sard lemma for locally Lipschitz maps on open sets.** On an open set `U` where `f` is
locally Lipschitz, the points of `U` where the coarea Jacobian `(fderiv ℝ f x)†.normDet` vanishes
(including points where `f` is not differentiable) meet almost every fibre in a
`μHE[dim E - dim F]`-null set. -/
theorem
    ae_euclideanHausdorffMeasure_inter_setOf_normDet_adjoint_fderiv_eq_zero_inter_preimage_eq_zero
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ((U ∩ {x | (fderiv ℝ f x).adjoint.normDet = 0}) ∩ f ⁻¹' {y}) = 0 := by
  filter_upwards
    [hf.ae_euclideanHausdorffMeasure_sdiff_setOf_regular_inter_preimage_eq_zero hU] with y hy
  refine measure_mono_null ?_ hy
  exact fun x ⟨⟨hxU, hx0⟩, hxy⟩ ↦
    ⟨⟨hxU, fun hreg ↦ (ContinuousLinearMap.normDet_adjoint_ne_zero_iff.2 hreg.2) hx0⟩, hxy⟩

/-- For `s ⊆ U` with `U` open and `f` locally Lipschitz on `U`, restricting
`μHE[dim E - dim F]` to the fibre `s ∩ f ⁻¹' {y}` agrees for almost every `y : F` with restricting
to its regular part `(s ∩ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}) ∩ f ⁻¹' {y}`. -/
theorem ae_restrict_inter_setOf_regular_preimage_eq
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F].restrict (s ∩ f ⁻¹' {y}) =
      μHE[finrank ℝ E - finrank ℝ F].restrict
        ((s ∩ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}) ∩ f ⁻¹' {y}) := by
  set G := {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}
  filter_upwards [hf.ae_euclideanHausdorffMeasure_sdiff_setOf_regular_inter_preimage_eq_zero hU]
    with y hy
  refine Measure.restrict_congr_set (ae_eq_set.2
    ⟨?_, measure_mono_null (fun x ⟨⟨⟨hxs, _⟩, hxy⟩, hx⟩ ↦ (hx ⟨hxs, hxy⟩).elim) measure_empty⟩)
  refine measure_mono_null (fun x ⟨⟨hxs, hxy⟩, hx⟩ ↦ ?_) hy
  exact ⟨⟨hsU hxs, fun hxG ↦ hx ⟨⟨hxs, hxG⟩, hxy⟩⟩, hxy⟩

/-- For `s ⊆ U` with `U` open and `f` locally Lipschitz on `U`, the fibre integral of `w` over
`s ∩ f ⁻¹' {y}` agrees for almost every `y : F` with that over its regular part. -/
private theorem ae_setLIntegral_fiber_eq_inter_setOf_regular
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (w : E → ℝ≥0∞) :
    (fun y : F ↦ ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F]) =ᵐ[volume]
      fun y : F ↦
        ∫⁻ x in (s ∩ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}) ∩ f ⁻¹' {y},
          w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  (hf.ae_restrict_inter_setOf_regular_preimage_eq hU hsU).mono fun _ hy ↦
    congrArg (fun μ ↦ ∫⁻ x, w x ∂μ) hy

omit [MeasurableSpace F] [BorelSpace F] in
/-- On the non-regular part `s \ G` of a subset `s ⊆ U` of an open set `U` where `f` is locally
Lipschitz, the coarea Jacobian `(fderiv ℝ f x)†.normDet` vanishes almost everywhere. -/
theorem ae_restrict_sdiff_setOf_regular_normDet_adjoint_fderiv_eq_zero
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∀ᵐ x ∂volume.restrict (s \ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}),
      (fderiv ℝ f x).adjoint.normDet = 0 := by
  set G := {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}
  have hGm : MeasurableSet G := measurableSet_setOf_differentiableAt_surjective_fderiv f
  have hUG : ∀ᵐ x ∂volume.restrict (U \ G), (fderiv ℝ f x).adjoint.normDet = 0 := by
    filter_upwards [ae_restrict_of_ae (hf.ae_differentiableAt_of_mem (μ := volume) hU),
      ae_restrict_mem (hU.measurableSet.diff hGm)] with x hx hxUG
    have hns : ¬Surjective (fderiv ℝ f x) := fun hsurj ↦ hxUG.2 ⟨hx hxUG.1, hsurj⟩
    exact ContinuousLinearMap.normDet_adjoint_eq_zero_iff.2 hns
  exact ae_mono (Measure.restrict_mono (sdiff_le_sdiff_right hsU) le_rfl) hUG

omit [MeasurableSpace F] [BorelSpace F] in
private theorem ae_restrict_sdiff_setOf_regular_ofReal_normDet_adjoint_fderiv_mul_eq_zero
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (w : E → ℝ≥0∞) :
    (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x) =ᵐ[
      volume.restrict (s \ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)})] 0 :=
  (hf.ae_restrict_sdiff_setOf_regular_normDet_adjoint_fderiv_eq_zero hU hsU).mono fun _ hx ↦ by
    simp [hx]

omit [MeasurableSpace F] [BorelSpace F] in
/-- On a Lebesgue-measurable set where `fderiv ℝ f` is surjective, almost-everywhere measurability
of `x ↦ ENNReal.ofReal (fderiv ℝ f x)†.normDet * w x` implies almost-everywhere measurability of
`w`. -/
private theorem aemeasurable_of_aemeasurable_normDet_adjoint_fderiv_mul
    (hs : NullMeasurableSet s volume) (hsurj : ∀ x ∈ s, Surjective (fderiv ℝ f x)) {w : E → ℝ≥0∞}
    (hw : AEMeasurable (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x)
      (volume.restrict s)) :
    AEMeasurable w (volume.restrict s) := by
  refine ((measurable_ofReal_normDet_adjoint_fderiv f).inv.aemeasurable.restrict.mul hw).congr ?_
  filter_upwards [ae_restrict_mem₀ hs] with x hx
  exact ENNReal.inv_mul_cancel_left
    (ENNReal.ofReal_pos.2 (ContinuousLinearMap.normDet_adjoint_pos_iff.2 (hsurj x hx))).ne'
    ENNReal.ofReal_ne_top

omit [MeasurableSpace F] [BorelSpace F] in
/-- On a Lebesgue-measurable set `s`, almost-everywhere measurability of
`x ↦ ENNReal.ofReal (fderiv ℝ f x)†.normDet * w x` implies almost-everywhere measurability of `w`
on the regular part of `s`. -/
private theorem aemeasurable_restrict_inter_setOf_regular_of_aemeasurable_mul
    (hs : NullMeasurableSet s volume) {w : E → ℝ≥0∞}
    (hw : AEMeasurable (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x)
      (volume.restrict s)) :
    AEMeasurable w (volume.restrict
      (s ∩ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)})) :=
  aemeasurable_of_aemeasurable_normDet_adjoint_fderiv_mul
    (hs.inter (measurableSet_setOf_differentiableAt_surjective_fderiv f).nullMeasurableSet)
    (fun _ hx ↦ hx.2.2) (hw.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))

/-- **Weighted `ℝ≥0∞` coarea formula for locally Lipschitz maps on open sets (product-measurability
form).** Only `volume.restrict s`-almost-everywhere measurability of the product
`x ↦ ENNReal.ofReal (fderiv ℝ f x)†.normDet * w x` is needed: `w` need not be measurable on the
critical set where `(fderiv ℝ f x)†.normDet = 0`. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber_of_aemeasurable_mul
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    {w : E → ℝ≥0∞}
    (hw : AEMeasurable (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x)
      (volume.restrict s)) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  have hGm := measurableSet_setOf_differentiableAt_surjective_fderiv f
  have hzero : ∫⁻ x in s \ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)},
      ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x = 0 :=
    (lintegral_congr_ae
      (hf.ae_restrict_sdiff_setOf_regular_ofReal_normDet_adjoint_fderiv_mul_eq_zero hU hsU w)).trans
      lintegral_zero
  rw [← lintegral_inter_add_sdiff _ s hGm, hzero, add_zero,
    lintegral_congr_ae (hf.ae_setLIntegral_fiber_eq_inter_setOf_regular hU hsU w)]
  exact MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    (hs.inter hGm.nullMeasurableSet) (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
    (aemeasurable_restrict_inter_setOf_regular_of_aemeasurable_mul hs hw)

/-- **Weighted `ℝ≥0∞` coarea formula for locally Lipschitz maps on open sets.** If `f` is locally
Lipschitz on an open set `U` containing a Lebesgue-measurable set `s` and `w : E → ℝ≥0∞` is
`volume.restrict s`-almost everywhere measurable, then the Jacobian-weighted integral of `w` over
`s` equals its iterated fibre integral with respect to normalized Hausdorff measure. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    {w : E → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s)) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  hf.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber_of_aemeasurable_mul
    hU hsU hs ((measurable_ofReal_normDet_adjoint_fderiv f).aemeasurable.restrict.mul hw)

/-- **The coarea formula for locally Lipschitz maps on open sets.** If `f : E → F` is locally
Lipschitz on an open set `U` containing a Lebesgue-measurable set `s`, then the integral over `F` of
the `(dim E - dim F)`-dimensional Euclidean Hausdorff measures of `s ∩ f ⁻¹' {y}` equals the
integral over `s` of the coarea Jacobian `(fderiv ℝ f x)†.normDet`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet := by
  simpa using (hf.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber hU hsU hs
    (aemeasurable_const (b := (1 : ℝ≥0∞)))).symm

/-- **Measure-disintegration form of the coarea formula (product-measurability form)** for a locally
Lipschitz map on an open set `U ⊇ s` (adapting
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar` in
`Mathlib.MeasureTheory.Function.Jacobian` via the regular-locus disintegration): pushing forward
`(volume.restrict s).withDensity (ENNReal.ofReal (J f ·) * w ·)` along `f` produces `volume`
weighted by `y ↦ ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[dim E - dim F]`, assuming only almost-everywhere
measurability of the product `x ↦ ENNReal.ofReal (J f x) * w x` on `s`. -/
theorem
    map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber_of_aemeasurable_mul
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    {w : E → ℝ≥0∞}
    (hw : AEMeasurable (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x)
      (volume.restrict s)) :
    Measure.map f ((volume.restrict s).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x) =
      volume.withDensity fun y ↦
        ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  have hGm := measurableSet_setOf_differentiableAt_surjective_fderiv f
  have hsdiff : (volume.restrict
      (s \ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)})).withDensity
      (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x) = 0 :=
    (withDensity_congr_ae
      (hf.ae_restrict_sdiff_setOf_regular_ofReal_normDet_adjoint_fderiv_mul_eq_zero hU hsU w)).trans
      withDensity_zero
  rw [← Measure.restrict_inter_add_sdiff s hGm, withDensity_add_measure, hsdiff, add_zero,
    withDensity_congr_ae (hf.ae_setLIntegral_fiber_eq_inter_setOf_regular hU hsU w)]
  exact MeasureTheory.map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber
    (hs.inter hGm.nullMeasurableSet) (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
    (aemeasurable_restrict_inter_setOf_regular_of_aemeasurable_mul hs hw)

/-- **Measure-disintegration form of the coarea formula** for a locally Lipschitz map on an open
set `U ⊇ s`: pushing forward `(volume.restrict s).withDensity (ENNReal.ofReal (J f ·) * w ·)` along
`f` produces `volume` weighted by `y ↦ ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[dim E - dim F]`. -/
theorem map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    {w : E → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s)) :
    Measure.map f ((volume.restrict s).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x) =
      volume.withDensity fun y ↦
        ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  open LocallyLipschitzOn in
  map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber_of_aemeasurable_mul
    hf hU hsU hs ((measurable_ofReal_normDet_adjoint_fderiv f).aemeasurable.restrict.mul hw)

/-- **Radon-Nikodym form of the coarea formula** for a locally Lipschitz map on an open set `U ⊇ s`:
the pushforward of `(volume.restrict s).withDensity (ENNReal.ofReal (J f ·))` under `f` has density
`y ↦ μHE[dim E - dim F] (s ∩ f ⁻¹' {y})` with respect to Lebesgue measure on `F`. -/
theorem
    map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_inter_preimage
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s) :
    Measure.map f ((volume.restrict s).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet) =
      volume.withDensity fun y ↦ μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) := by
  simpa using hf.map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber
    hU hsU hs (aemeasurable_const (b := (1 : ℝ≥0∞)))

/-- If `f` is locally Lipschitz on an open neighbourhood `U` of a Lebesgue-measurable set `s` and
the coarea Jacobian is integrable on `s`, then almost every fibre `s ∩ f ⁻¹' {y}` has finite
`μHE[dim E - dim F]`-measure. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) < ∞ := by
  have hm := (hf.mono hsU).aemeasurable_euclideanHausdorffMeasure_inter_preimage volume hs
    le_add_tsub
  refine ae_lt_top' hm ?_
  rw [hf.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
    hU hsU hs]
  exact hint.lintegral_lt_top.ne

/-- If `f` is locally Lipschitz on an open neighbourhood `U` of a Lebesgue-measurable set `s` and
the coarea Jacobian is integrable on `s`, then the real-valued fibre measure
`y ↦ μHE[dim E - dim F].real (s ∩ f ⁻¹' {y})` is integrable on `F`. -/
theorem integrable_euclideanHausdorffMeasure_real_inter_preimage
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    Integrable (fun y : F ↦ μHE[finrank ℝ E - finrank ℝ F].real (s ∩ f ⁻¹' {y})) := by
  have hm := (hf.mono hsU).aemeasurable_euclideanHausdorffMeasure_inter_preimage volume hs
    le_add_tsub
  have hne : ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) ≠ ∞ := by
    rw [hf.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
      hU hsU hs]
    exact hint.lintegral_lt_top.ne
  exact integrable_toReal_of_lintegral_ne_top hm hne

/-- **The real-valued coarea formula for locally Lipschitz maps on open sets.** When the coarea
Jacobian `(fderiv ℝ f x)†.normDet` is integrable on `s`, the Bochner integral of the real-valued
fibre measure equals the Bochner integral of the coarea Jacobian over `s`. -/
theorem integral_euclideanHausdorffMeasure_real_inter_preimage_eq_integral_normDet_adjoint_fderiv
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    ∫ y : F, μHE[finrank ℝ E - finrank ℝ F].real (s ∩ f ⁻¹' {y}) =
      ∫ x in s, (fderiv ℝ f x).adjoint.normDet := by
  have hm := (hf.mono hsU).aemeasurable_euclideanHausdorffMeasure_inter_preimage volume hs
    le_add_tsub
  have hfin := hf.ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn hU hsU hs hint
  simp only [measureReal_def]
  rw [integral_toReal hm hfin,
    hf.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
      hU hsU hs,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ LinearMap.normDet_nonneg _) hint.aestronglyMeasurable]

end Coarea

end LocallyLipschitzOn

/-! ### Integrability of the coarea Jacobian -/

namespace LipschitzOnWith

/-- If `f` is `K`-Lipschitz on a neighbourhood `U ∈ 𝓝 x`, then its coarea Jacobian at `x` is
bounded by `K ^ dim F`. The domain need only be complete, not finite-dimensional. -/
theorem normDet_adjoint_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {K : ℝ≥0} {f : E → F} {U : Set E} {x : E}
    (hf : LipschitzOnWith K f U) (hU : U ∈ 𝓝 x) :
    (fderiv ℝ f x).adjoint.normDet ≤ (K : ℝ) ^ finrank ℝ F :=
  (fderiv ℝ f x).normDet_adjoint_le_norm_pow.trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitzOn ℝ hU hf) _)

/-- If `f` is `K`-Lipschitz on an open set `U` containing a finite-measure set `s`, then the coarea
Jacobian `x ↦ (fderiv ℝ f x)†.normDet` is integrable on `s`. Neither measurability of `s` nor
`dim F ≤ dim E` is required. -/
theorem integrableOn_normDet_adjoint_fderiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {U s : Set E} {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f U) (hU : IsOpen U)
    (hsU : s ⊆ U) (hs : volume s ≠ ∞) :
    IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s := by
  by_cases hEF : finrank ℝ E < finrank ℝ F
  · have h0 : (fun x : E ↦ (fderiv ℝ f x).adjoint.normDet) = 0 := by
      ext x
      have hns : ¬Surjective (fderiv ℝ f x) :=
        fun h ↦ hEF.not_ge (LinearMap.finrank_le_finrank_of_surjective h)
      rw [Pi.zero_apply, ContinuousLinearMap.normDet_adjoint_eq_zero_iff.2 hns]
    rw [h0]
    exact integrableOn_zero
  replace hEF : finrank ℝ F ≤ finrank ℝ E := not_lt.1 hEF
  let t : Set E := toMeasurable volume s ∩ U
  have htm : MeasurableSet t := (measurableSet_toMeasurable volume s).inter hU.measurableSet
  have ht_fin : volume t < ∞ :=
    ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable s)).trans_lt hs.lt_top
  have hJm : Measurable fun x : E ↦ (fderiv ℝ f x).adjoint.normDet :=
    TauCeti.measurable_normDet_adjoint_fderiv f
  have ht_int : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) t := by
    refine (lintegral_ofReal_ne_top_iff_integrable hJm.aestronglyMeasurable.restrict
      (Eventually.of_forall fun _ ↦ LinearMap.normDet_nonneg _)).1 ?_
    rw [← hf.locallyLipschitzOn
      |>.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
        hU inter_subset_right htm.nullMeasurableSet]
    set k := finrank ℝ E - finrank ℝ F
    have htH : μH[finrank ℝ F + (k : ℝ)] t < ∞ := by
      have hdim : finrank ℝ F + (k : ℝ) = (finrank ℝ E : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hEF
      rw [hdim, ← euclideanHausdorffMeasure_lt_top_iff,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact ht_fin
    rw [TauCeti.lintegral_euclideanHausdorffMeasure]
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    refine ((hf.mono inter_subset_right).lintegral_hausdorffMeasure_inter_preimage_le volume
      |>.trans_lt ?_).ne
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top measure_ball_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top) htH
  exact ht_int.mono_set (subset_inter (subset_toMeasurable volume s) hsU)

/-- Weighted `ℝ≥0∞` coarea formula for a `K`-Lipschitz map on an open set `U ⊇ s`. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] {U s : Set E} {f : E → F} {K : ℝ≥0}
    (hf : LipschitzOnWith K f U) (hU : IsOpen U) (hsU : s ⊆ U) (hs : NullMeasurableSet s)
    {w : E → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s)) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  hf.locallyLipschitzOn.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hU hsU hs hw

end LipschitzOnWith

namespace LocallyLipschitzOn

/-- On a compact subset `s` of an open set `U` where `f` is locally Lipschitz, the coarea Jacobian
`x ↦ (fderiv ℝ f x)†.normDet` is integrable on `s`. -/
theorem integrableOn_normDet_adjoint_fderiv_of_isCompact {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {U s : Set E} {f : E → F} (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hsU : s ⊆ U)
    (hs : IsCompact s) :
    IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s := by
  have hloc : ∀ x ∈ s, ∃ r > 0, ∃ K, LipschitzOnWith K f (ball x r) := by
    intro x hx
    obtain ⟨K, t, ht, hKt⟩ := hf (hsU hx)
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds (hsU hx))] at ht
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨r, hr, K, hKt.mono hrt⟩
  choose! r hr K hK using hloc
  obtain ⟨I, hIs, hcov⟩ := hs.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x hx)
  refine (integrableOn_finset_iUnion.2 fun x hx ↦ ?_).mono_set hcov
  exact (hK x (hIs x hx)).integrableOn_normDet_adjoint_fderiv isOpen_ball Subset.rfl
    measure_ball_lt_top.ne

end LocallyLipschitzOn

/-! ### Globally locally Lipschitz maps -/

namespace LocallyLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {s : Set E} {f : E → F}

/-- For a locally Lipschitz map `f : E → F`, the complement of the regular coarea locus has null
`(dim E - dim F)`-dimensional fibre measure for almost every `y : F`. -/
theorem ae_euclideanHausdorffMeasure_compl_setOf_regular_inter_preimage_eq_zero
    (hf : LocallyLipschitz f) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ({x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}ᶜ ∩ f ⁻¹' {y}) = 0 := by
  let hfU := hf.locallyLipschitzOn (s := univ)
  simpa only [compl_eq_univ_sdiff] using
    hfU.ae_euclideanHausdorffMeasure_sdiff_setOf_regular_inter_preimage_eq_zero isOpen_univ

/-- **Coarea Sard lemma for locally Lipschitz maps.** The set where the coarea Jacobian
`(fderiv ℝ f x)†.normDet` vanishes (including points where `f` is not differentiable) meets almost
every fibre in a `μHE[dim E - dim F]`-null set. -/
theorem ae_euclideanHausdorffMeasure_setOf_normDet_adjoint_fderiv_eq_zero_inter_preimage_eq_zero
    (hf : LocallyLipschitz f) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ({x | (fderiv ℝ f x).adjoint.normDet = 0} ∩ f ⁻¹' {y}) = 0 := by
  open LocallyLipschitzOn in
  simpa only [univ_inter] using
    ae_euclideanHausdorffMeasure_inter_setOf_normDet_adjoint_fderiv_eq_zero_inter_preimage_eq_zero
      (hf.locallyLipschitzOn (s := univ)) isOpen_univ

/-- For a locally Lipschitz map `f : E → F` and any set `s`, restricting `μHE[dim E - dim F]` to
`s ∩ f ⁻¹' {y}` agrees for almost every `y : F` with restricting to its regular part. -/
theorem ae_restrict_inter_setOf_regular_preimage_eq (hf : LocallyLipschitz f) (s : Set E) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F].restrict (s ∩ f ⁻¹' {y}) =
      μHE[finrank ℝ E - finrank ℝ F].restrict
        ((s ∩ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}) ∩ f ⁻¹' {y}) :=
  (hf.locallyLipschitzOn (s := univ)).ae_restrict_inter_setOf_regular_preimage_eq isOpen_univ
    (subset_univ s)

/-- **The coarea formula for locally Lipschitz maps.** -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet := by
  let hfU := hf.locallyLipschitzOn (s := univ)
  exact hfU.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
    isOpen_univ (subset_univ s) hs

/-- **Weighted `ℝ≥0∞` coarea formula for locally Lipschitz maps (product-measurability form)** on a
Lebesgue-measurable set `s`. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber_of_aemeasurable_mul
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s) {w : E → ℝ≥0∞}
    (hw : AEMeasurable (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x)
      (volume.restrict s)) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  let u := hf.locallyLipschitzOn (s := univ)
  u.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber_of_aemeasurable_mul
    isOpen_univ (subset_univ s) hs hw

/-- **Weighted `ℝ≥0∞` coarea formula for locally Lipschitz maps** on a Lebesgue-measurable set
`s`. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict s)) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  (hf.locallyLipschitzOn (s := univ))
    |>.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      isOpen_univ (subset_univ s) hs hw

/-- **Global weighted `ℝ≥0∞` coarea formula for locally Lipschitz maps.** -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_preimage
    (hf : LocallyLipschitz f) {w : E → ℝ≥0∞} (hw : AEMeasurable w) :
    ∫⁻ x : E, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  simpa using hf.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    MeasurableSet.univ.nullMeasurableSet hw.restrict

/-- Measure-disintegration form of the coarea formula (product-measurability form) for a locally
Lipschitz map on a Lebesgue-measurable set `s`. -/
theorem
    map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber_of_aemeasurable_mul
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s) {w : E → ℝ≥0∞}
    (hw : AEMeasurable (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x)
      (volume.restrict s)) :
    Measure.map f ((volume.restrict s).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x) =
      volume.withDensity fun y ↦
        ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  let u := hf.locallyLipschitzOn (s := univ)
  u.map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber_of_aemeasurable_mul
    isOpen_univ (subset_univ s) hs hw

/-- Measure-disintegration form of the coarea formula for a locally Lipschitz map on a
Lebesgue-measurable set `s`. -/
theorem map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict s)) :
    Measure.map f ((volume.restrict s).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x) =
      volume.withDensity fun y ↦
        ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  (hf.locallyLipschitzOn (s := univ))
    |>.map_withDensity_normDet_adjoint_fderiv_mul_eq_withDensity_setLIntegral_fiber
      isOpen_univ (subset_univ s) hs hw

/-- Radon-Nikodym form of the coarea formula for a locally Lipschitz map on `s`. -/
theorem
    map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_inter_preimage
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s) :
    Measure.map f ((volume.restrict s).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet) =
      volume.withDensity fun y ↦ μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) :=
  let u := hf.locallyLipschitzOn (s := univ)
  u.map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_inter_preimage
    isOpen_univ (subset_univ s) hs

/-- Global Radon-Nikodym form of the coarea formula for a locally Lipschitz map: pushing forward
`volume.withDensity (ENNReal.ofReal (J f ·))` under `f` yields `volume` weighted by the fibre
Hausdorff measures `y ↦ μHE[dim E - dim F] (f ⁻¹' {y})`. -/
theorem map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_preimage
    (h : LocallyLipschitz f) :
    Measure.map f (volume.withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet) =
      volume.withDensity fun y ↦ μHE[finrank ℝ E - finrank ℝ F] (f ⁻¹' {y}) := by
  simpa using
    h.map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_inter_preimage
      MeasurableSet.univ.nullMeasurableSet

/-- For a locally Lipschitz map, the coarea Jacobian is integrable on every compact set. -/
theorem integrableOn_normDet_adjoint_fderiv_of_isCompact (hf : LocallyLipschitz f)
    (hs : IsCompact s) :
    IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s :=
  (hf.locallyLipschitzOn (s := univ)).integrableOn_normDet_adjoint_fderiv_of_isCompact isOpen_univ
    (subset_univ s) hs

/-- Almost-everywhere fibre finiteness for a locally Lipschitz map when the coarea Jacobian is
integrable on `s`. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) < ∞ := by
  let hfU := hf.locallyLipschitzOn (s := univ)
  exact hfU.ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn
    isOpen_univ (subset_univ s) hs hint

/-- Integrability of the real-valued fibre measure for a locally Lipschitz map when the coarea
Jacobian is integrable on `s`. -/
theorem integrable_euclideanHausdorffMeasure_real_inter_preimage
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    Integrable (fun y : F ↦ μHE[finrank ℝ E - finrank ℝ F].real (s ∩ f ⁻¹' {y})) :=
  (hf.locallyLipschitzOn (s := univ)).integrable_euclideanHausdorffMeasure_real_inter_preimage
    isOpen_univ (subset_univ s) hs hint

/-- **The real-valued coarea formula for locally Lipschitz maps.** -/
theorem integral_euclideanHausdorffMeasure_real_inter_preimage_eq_integral_normDet_adjoint_fderiv
    (hf : LocallyLipschitz f) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    ∫ y : F, μHE[finrank ℝ E - finrank ℝ F].real (s ∩ f ⁻¹' {y}) =
      ∫ x in s, (fderiv ℝ f x).adjoint.normDet :=
  (hf.locallyLipschitzOn (s := univ))
    |>.integral_euclideanHausdorffMeasure_real_inter_preimage_eq_integral_normDet_adjoint_fderiv
      isOpen_univ (subset_univ s) hs hint

/-- Almost every fibre of a locally Lipschitz map between Euclidean spaces has locally finite
Hausdorff measure of the complementary dimension. -/
theorem ae_isLocallyFiniteMeasure_restrict_preimage (hf : LocallyLipschitz f) :
    ∀ᵐ y : F, IsLocallyFiniteMeasure
      ((μHE[finrank ℝ E - finrank ℝ F] : Measure E).restrict (f ⁻¹' {y})) := by
  have h (n : ℕ) :
      ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (closedBall (0 : E) n ∩ f ⁻¹' {y}) < ∞ :=
    hf.ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn
      measurableSet_closedBall.nullMeasurableSet
      (hf.integrableOn_normDet_adjoint_fderiv_of_isCompact (isCompact_closedBall 0 n))
  filter_upwards [ae_all_iff.2 h] with y hy
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact ⟨closedBall 0 n, closedBall_mem_nhds_of_mem (by simpa using hn), by
    rw [Measure.restrict_apply measurableSet_closedBall]; exact hy n⟩

end LocallyLipschitz

/-! ### Lipschitz maps -/

namespace LipschitzWith

section Coarea

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {s : Set E} {f : E → F} {K : ℝ≥0}

/-- For a Lipschitz map `f : E → F`, the complement of its regular coarea locus has null
`(dim E - dim F)`-dimensional fibre measure for almost every `y : F`. -/
theorem ae_euclideanHausdorffMeasure_compl_setOf_regular_inter_preimage_eq_zero
    (hf : LipschitzWith K f) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ({x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}ᶜ ∩ f ⁻¹' {y}) = 0 :=
  hf.locallyLipschitz.ae_euclideanHausdorffMeasure_compl_setOf_regular_inter_preimage_eq_zero

/-- **Coarea Sard lemma for Lipschitz maps.** The set where the coarea Jacobian
`(fderiv ℝ f x)†.normDet` vanishes (including points where `f` is not differentiable) meets almost
every fibre in a `μHE[dim E - dim F]`-null set. -/
theorem ae_euclideanHausdorffMeasure_setOf_normDet_adjoint_fderiv_eq_zero_inter_preimage_eq_zero
    (hf : LipschitzWith K f) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ({x | (fderiv ℝ f x).adjoint.normDet = 0} ∩ f ⁻¹' {y}) = 0 :=
  hf.locallyLipschitz
    |>.ae_euclideanHausdorffMeasure_setOf_normDet_adjoint_fderiv_eq_zero_inter_preimage_eq_zero

/-- For a Lipschitz map `f : E → F` and any set `s`, restricting `μHE[dim E - dim F]` to the fibre
`s ∩ f ⁻¹' {y}` agrees for almost every `y : F` with restricting to its regular part. -/
theorem ae_restrict_inter_setOf_regular_preimage_eq (hf : LipschitzWith K f) (s : Set E) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F].restrict (s ∩ f ⁻¹' {y}) =
      μHE[finrank ℝ E - finrank ℝ F].restrict
        ((s ∩ {x | DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x)}) ∩ f ⁻¹' {y}) :=
  hf.locallyLipschitz.ae_restrict_inter_setOf_regular_preimage_eq s

/-- **The coarea formula for Lipschitz maps** on a Lebesgue-measurable set `s`:
`∫⁻ y, μHE[dim E - dim F] (s ∩ f ⁻¹' {y}) = ∫⁻ x in s, (fderiv ℝ f x)†.normDet`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
    (hf : LipschitzWith K f) (hs : NullMeasurableSet s) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet := by
  let hfL := hf.locallyLipschitz
  exact hfL.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
    hs

/-- **The global coarea formula for Lipschitz maps**:
`∫⁻ y, μHE[dim E - dim F] (f ⁻¹' {y}) = ∫⁻ x, (fderiv ℝ f x)†.normDet`. -/
theorem lintegral_euclideanHausdorffMeasure_preimage_eq_lintegral_normDet_adjoint_fderiv
    (hf : LipschitzWith K f) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (f ⁻¹' {y}) =
      ∫⁻ x : E, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet := by
  simpa using
    hf.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
      MeasurableSet.univ.nullMeasurableSet

/-- **Weighted `ℝ≥0∞` coarea formula for Lipschitz maps** on a Lebesgue-measurable set `s`. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    (hf : LipschitzWith K f) (hs : NullMeasurableSet s) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict s)) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  hf.locallyLipschitz.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber hs hw

/-- **Global weighted `ℝ≥0∞` coarea formula for Lipschitz maps.** -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_preimage
    (hf : LipschitzWith K f) {w : E → ℝ≥0∞} (hw : AEMeasurable w) :
    ∫⁻ x : E, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * w x =
      ∫⁻ y : F, ∫⁻ x in f ⁻¹' {y}, w x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  hf.locallyLipschitz.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_preimage hw

/-- Radon-Nikodym form of the coarea formula for a Lipschitz map on `s`. -/
theorem
    map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_inter_preimage
    (hf : LipschitzWith K f) (hs : NullMeasurableSet s) :
    Measure.map f ((volume.restrict s).withDensity
        fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet) =
      volume.withDensity fun y ↦ μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) :=
  let u := hf.locallyLipschitz
  u.map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_inter_preimage
    hs

/-- Global Radon-Nikodym form of the coarea formula for a Lipschitz map. -/
theorem map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_preimage
    (hf : LipschitzWith K f) :
    Measure.map f (volume.withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet) =
      volume.withDensity fun y ↦ μHE[finrank ℝ E - finrank ℝ F] (f ⁻¹' {y}) :=
  hf.locallyLipschitz
    |>.map_withDensity_normDet_adjoint_fderiv_eq_withDensity_euclideanHausdorffMeasure_preimage

end Coarea

/-- The coarea Jacobian `(fderiv ℝ f x)†.normDet` of a `K`-Lipschitz map `f : E → F` is everywhere
at most `K ^ dim F`. The domain need only be complete, not finite-dimensional. -/
theorem normDet_adjoint_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (x : E) :
    (fderiv ℝ f x).adjoint.normDet ≤ (K : ℝ) ^ finrank ℝ F :=
  hf.lipschitzOnWith.normDet_adjoint_fderiv_le Filter.univ_mem

section Finiteness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {s : Set E} {f : E → F} {K : ℝ≥0}

/-- For a Lipschitz map, the coarea Jacobian is integrable on every set of finite Lebesgue
measure. -/
theorem integrableOn_normDet_adjoint_fderiv (hf : LipschitzWith K f) (hs : volume s ≠ ∞) :
    IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s :=
  hf.lipschitzOnWith.integrableOn_normDet_adjoint_fderiv isOpen_univ (subset_univ s) hs

/-- Almost-everywhere fibre finiteness for a Lipschitz map when the coarea Jacobian is integrable on
`s`. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn
    (hf : LipschitzWith K f) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) < ∞ :=
  hf.locallyLipschitz.ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn hs hint

/-- Almost every fibre of a Lipschitz map between Euclidean spaces has locally finite Hausdorff
measure of the complementary dimension. -/
theorem ae_isLocallyFiniteMeasure_restrict_preimage (hf : LipschitzWith K f) :
    ∀ᵐ y : F, IsLocallyFiniteMeasure
      ((μHE[finrank ℝ E - finrank ℝ F] : Measure E).restrict (f ⁻¹' {y})) :=
  hf.locallyLipschitz.ae_isLocallyFiniteMeasure_restrict_preimage

/-- Integrability of the real-valued fibre measure for a Lipschitz map when the coarea Jacobian is
integrable on `s`. -/
theorem integrable_euclideanHausdorffMeasure_real_inter_preimage
    (hf : LipschitzWith K f) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    Integrable (fun y : F ↦ μHE[finrank ℝ E - finrank ℝ F].real (s ∩ f ⁻¹' {y})) :=
  hf.locallyLipschitz.integrable_euclideanHausdorffMeasure_real_inter_preimage hs hint

/-- **The real-valued coarea formula for Lipschitz maps.** When the coarea Jacobian is integrable on
`s`, the integral of the real-valued fibre measure equals the integral of `(fderiv ℝ f x)†.normDet`
over `s`. -/
theorem integral_euclideanHausdorffMeasure_real_inter_preimage_eq_integral_normDet_adjoint_fderiv
    (hf : LipschitzWith K f) (hs : NullMeasurableSet s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet) s) :
    ∫ y : F, μHE[finrank ℝ E - finrank ℝ F].real (s ∩ f ⁻¹' {y}) =
      ∫ x in s, (fderiv ℝ f x).adjoint.normDet :=
  hf.locallyLipschitz
    |>.integral_euclideanHausdorffMeasure_real_inter_preimage_eq_integral_normDet_adjoint_fderiv
      hs hint

/-- **The global real-valued coarea formula for Lipschitz maps.** -/
theorem integral_euclideanHausdorffMeasure_real_preimage_eq_integral_normDet_adjoint_fderiv
    (hf : LipschitzWith K f) (hint : Integrable fun x : E ↦ (fderiv ℝ f x).adjoint.normDet) :
    ∫ y : F, μHE[finrank ℝ E - finrank ℝ F].real (f ⁻¹' {y}) =
      ∫ x : E, (fderiv ℝ f x).adjoint.normDet := by
  simpa using
    hf.integral_euclideanHausdorffMeasure_real_inter_preimage_eq_integral_normDet_adjoint_fderiv
      MeasurableSet.univ.nullMeasurableSet hint.integrableOn

end Finiteness

end LipschitzWith

end
