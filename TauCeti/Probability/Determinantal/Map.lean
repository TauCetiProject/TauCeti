/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Map
public import TauCeti.Probability.Determinantal.ChangeOfKernel
public import TauCeti.Probability.Determinantal.Ensemble
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Images, translates and rescalings of determinantal point processes

Moving every point of a determinantal point process by a homeomorphism `e : S ≃ₜ T` gives a
determinantal point process: its kernel is `K (e.symm x) (e.symm y)` with respect to the image
`μ.map e` of the reference measure. A count of the image in a window `B` is a count of the
original process in `e ⁻¹' B`, and the kernel matrices of the transported kernel at the image of
a tuple are those of `K` at the tuple, so the defining factorial-moment identities transport
along the measure-preserving map `(xᵢ) ↦ (e xᵢ)`.

Multiplying the reference measure by a finite constant `r` multiplies the kernel by `r`, by the
change of reference measure of `TauCeti.Probability.Determinantal.ChangeOfKernel`. Together these
give the affine rescalings used for local limits of random matrix eigenvalues
(Anderson–Guionnet–Zeitouni, §3.1): on a finite-dimensional real vector space `E` of dimension `d`
with an additive Haar reference measure, the rescaled process `N'(B) = N {x | c • (x - a) ∈ B}`,
`c ≠ 0`, is determinantal with kernel `|c|⁻ᵈ K (a + c⁻¹ • x) (a + c⁻¹ • y)`. As
`det (r • M) = rᵏ det M` for a `k × k` matrix `M`, its `k`-point correlation functions are
`|c|^(-d k) ρₖ(a + c⁻¹ • y₁, …, a + c⁻¹ • yₖ)`. Translating a process on a group with a
translation-invariant reference measure translates the kernel. For a process on `ℝ` of unit
intensity, `K x x = 1`, the dilation `x ↦ 2 x` halves the intensity: `𝔼 N'(B) = vol(B) / 2`.

The same transformations act on the finite determinantal ensembles of labelled particles: moving
the particles by a measurable equivalence `e` composes the generating functions with `e.symm`,
and scaling the reference measure by `r` scales them by `√r`.

## Main results

* `TauCeti.IsDeterminantal.map_homeomorph`, `TauCeti.isDeterminantal_map_homeomorph_iff`: the
  image of a determinantal point process under a homeomorphism.
* `TauCeti.isDeterminantal_smul_measure_iff`: scaling the reference measure by `r` scales the
  kernel by `r`.
* `TauCeti.IsDeterminantal.vadd`: the translate of a determinantal point process with a
  translation-invariant reference measure.
* `TauCeti.IsDeterminantal.map_smulOfNeZero`: the dilation `x ↦ c • x` for an additive Haar
  reference measure on a finite-dimensional real vector space.
* `TauCeti.IsDeterminantal.map_smul_sub`: the affine rescaling `x ↦ c • (x - a)`.
* `TauCeti.IsDeterminantal.lintegral_count_map_smulOfNeZero_two`: on `ℝ`, the dilation by `2` of
  a process of unit intensity has intensity `1 / 2`.
* `TauCeti.map_determinantalEnsemble`, `TauCeti.determinantalEnsemble_smul_measure`,
  `TauCeti.map_smul_sub_determinantalEnsemble`: images, reference-measure scalings and affine
  rescalings of finite determinantal ensembles.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Definition 4.2.3 and §3.1.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS, 2009, §4.2, observation (4).
-/

public section

noncomputable section

open MeasureTheory Matrix Set Function Module
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω S T 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S}

/-- `MeasurableEquiv.piCongrRight e` applies `e i` in each coordinate `i`. -/
private theorem coe_measurableEquiv_piCongrRight {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] (e : ∀ i, α i ≃ᵐ β i) :
    ⇑(MeasurableEquiv.piCongrRight e) = fun x i ↦ e i (x i) :=
  rfl

/-- The inverse of `MeasurableEquiv.piCongrRight e` applies `(e i).symm` in each coordinate `i`. -/
private theorem coe_measurableEquiv_piCongrRight_symm {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] (e : ∀ i, α i ≃ᵐ β i) :
    ⇑(MeasurableEquiv.piCongrRight e).symm = fun x i ↦ (e i).symm (x i) :=
  rfl

section Homeomorph

omit [RCLike 𝕜] in
/-- The kernel matrices of the transported kernel `K (e.symm x) (e.symm y)` at the image
`(e xᵢ)` of a tuple are the kernel matrices of `K` at the tuple. -/
private theorem submatrix_piCongrRight_toMeasurableEquiv {ι : Type*} (e : S ≃ₜ T) (x : ι → S) :
    (Matrix.of fun y z ↦ K (e.symm y) (e.symm z)).submatrix
        (MeasurableEquiv.piCongrRight (fun _ ↦ e.toMeasurableEquiv) x)
        (MeasurableEquiv.piCongrRight (fun _ ↦ e.toMeasurableEquiv) x) =
      (Matrix.of K).submatrix x x := by
  ext i j
  simp [coe_measurableEquiv_piCongrRight]

/-- **Images of determinantal point processes.** Moving every point of a determinantal point
process with kernel `K` with respect to `μ` by a homeomorphism `e` gives a determinantal point
process with kernel `K (e.symm x) (e.symm y)` with respect to the image measure `μ.map e`. -/
theorem IsDeterminantal.map_homeomorph [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (e : S ≃ₜ T) :
    IsDeterminantal P (fun ω ↦ (N ω).map e) (fun x y ↦ K (e.symm x) (e.symm y)) (μ.map e) := by
  have : SigmaFinite (μ.map e) := e.toMeasurableEquiv.sigmaFinite_map
  -- Moving each point of an `n`-tuple by `e` sends `μⁿ` to `(μ.map e)ⁿ`.
  have hT (n : ℕ) : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ e.toMeasurableEquiv)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ.map e) :=
    measurePreserving_pi _ _ fun _ ↦ e.measurable.measurePreserving μ
  refine ⟨(PointMeasure.measurable_map e).comp h.measurable,
    h.measurable_kernel.comp (e.symm.measurable.prodMap e.symm.measurable), fun n ↦ ?_,
    fun B c hB hBc hd ↦ ?_⟩
  · rw [← (hT n).map_eq, (MeasurableEquiv.piCongrRight _).measurableEmbedding.ae_map_iff]
    filter_upwards [h.ae_det_nonneg n] with x hx
    rwa [submatrix_piCongrRight_toMeasurableEquiv]
  · have hpre : (MeasurableEquiv.piCongrRight fun _ ↦ e.toMeasurableEquiv) ⁻¹'
        univ.pi (fun i ↦ B (c i)) = univ.pi fun i ↦ e ⁻¹' B (c i) := by
      ext x
      simp [coe_measurableEquiv_piCongrRight]
    simp only [PointMeasure.factorialCountMoment_map]
    rw [h.lintegral_factorialCountMoment (fun j ↦ e ⁻¹' B j) c (fun j ↦ e.measurable (hB j))
        (fun j ↦ e.preimage_closure (B j) ▸ e.isCompact_preimage.2 (hBc j))
        fun i j hij ↦ (hd hij).preimage e,
      ← (hT _).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.piCongrRight _).measurableEmbedding, hpre]
    simp_rw [submatrix_piCongrRight_toMeasurableEquiv]

/-- **Images of determinantal point processes, both directions.** The image under a homeomorphism
`e` of a point process is determinantal with kernel `K (e.symm x) (e.symm y)` with respect to
`μ.map e` exactly when the process is determinantal with kernel `K` with respect to `μ`. -/
theorem isDeterminantal_map_homeomorph_iff [SigmaFinite μ] (e : S ≃ₜ T) :
    IsDeterminantal P (fun ω ↦ (N ω).map e) (fun x y ↦ K (e.symm x) (e.symm y)) (μ.map e) ↔
      IsDeterminantal P N K μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_homeomorph e⟩
  have : SigmaFinite (μ.map e) := e.toMeasurableEquiv.sigmaFinite_map
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  simpa only [PointMeasure.map_symm_map, Homeomorph.symm_symm, Homeomorph.symm_apply_apply,
    hμ] using h.map_homeomorph e.symm

end Homeomorph

omit [BorelSpace S] in
/-- **Scaling the reference measure.** For a finite `r`, a point process is determinantal with
kernel `K` with respect to `r • μ` exactly when it is determinantal with kernel `r K` with respect
to `μ`. -/
theorem isDeterminantal_smul_measure_iff [SigmaFinite μ] {r : ℝ≥0∞} (hr : r ≠ ∞)
    (hK : Measurable (uncurry K)) :
    IsDeterminantal P N K (r • μ) ↔ IsDeterminantal P N (fun x y ↦ (r.toReal : 𝕜) * K x y) μ := by
  lift r to ℝ≥0 using hr
  have hsq (x y : S) : ((NNReal.sqrt r : ℝ) : 𝕜) * K x y * ((NNReal.sqrt r : ℝ) : 𝕜) =
      (((r : ℝ≥0∞).toReal : ℝ) : 𝕜) * K x y := by
    rw [mul_comm, ← mul_assoc, ← RCLike.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt,
      ENNReal.coe_toReal]
  rw [← withDensity_const, isDeterminantal_withDensity_iff (f := fun _ ↦ r) measurable_const hK]
  simp_rw [hsq]

section Translation

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [AddGroup G]
  [IsTopologicalAddGroup G] {N : Ω → PointMeasure G} {K : G → G → 𝕜} {μ : Measure G}

/-- **Translates of determinantal point processes.** For a translation-invariant reference
measure, translating a determinantal point process with kernel `K` by `a`, which moves a point at
`a` to the origin, gives a determinantal point process with kernel `K (x + a) (y + a)`. -/
theorem IsDeterminantal.vadd [SigmaFinite μ] [μ.IsAddRightInvariant]
    (h : IsDeterminantal P N K μ) (a : G) :
    IsDeterminantal P (fun ω ↦ a +ᵥ N ω) (fun x y ↦ K (x + a) (y + a)) μ := by
  have hμ : μ.map (Homeomorph.subRight a) = μ := by
    rw [Homeomorph.coe_subRight]
    exact map_sub_right_eq_self μ a
  have hs (x : G) : (Homeomorph.subRight a).symm x = x + a :=
    (Homeomorph.symm_apply_eq _).2 (by simp)
  simpa only [PointMeasure.vadd_eq_map, hs, hμ] using h.map_homeomorph (Homeomorph.subRight a)

end Translation

section Rescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {N : Ω → PointMeasure E} {K : E → E → 𝕜} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Dilations of determinantal point processes.** For an additive Haar reference measure on a
real vector space of dimension `d`, dilating a determinantal point process with kernel `K` by
`c ≠ 0` gives a determinantal point process with kernel `|c|⁻ᵈ K (c⁻¹ • x) (c⁻¹ • y)`. -/
theorem IsDeterminantal.map_smulOfNeZero (h : IsDeterminantal P N K μ) {c : ℝ} (hc : c ≠ 0) :
    IsDeterminantal P (fun ω ↦ (N ω).map (Homeomorph.smulOfNeZero c hc))
      (fun x y ↦ (((|c| ^ finrank ℝ E)⁻¹ : ℝ) : 𝕜) * K (c⁻¹ • x) (c⁻¹ • y)) μ := by
  have h' := h.map_homeomorph (Homeomorph.smulOfNeZero c hc)
  rw [Homeomorph.smulOfNeZero_apply, Measure.map_addHaar_smul μ hc,
    isDeterminantal_smul_measure_iff ENNReal.ofReal_ne_top h'.measurable_kernel,
    ENNReal.toReal_ofReal (by positivity), abs_inv, abs_pow] at h'
  simpa only [Homeomorph.smulOfNeZero_symm_apply] using h'

/-- **Affine rescalings of determinantal point processes.** For an additive Haar reference
measure on a real vector space of dimension `d`, `c ≠ 0` and `a`, the rescaled process
`N'(B) = N {x | c • (x - a) ∈ B}` of a determinantal point process with kernel `K` is
determinantal with kernel `|c|⁻ᵈ K (a + c⁻¹ • x) (a + c⁻¹ • y)`. -/
theorem IsDeterminantal.map_smul_sub (h : IsDeterminantal P N K μ) {c : ℝ} (hc : c ≠ 0) (a : E) :
    IsDeterminantal P
      (fun ω ↦ (N ω).map ((Homeomorph.subRight a).trans (Homeomorph.smulOfNeZero c hc)))
      (fun x y ↦ (((|c| ^ finrank ℝ E)⁻¹ : ℝ) : 𝕜) * K (a + c⁻¹ • x) (a + c⁻¹ • y)) μ := by
  simpa only [← PointMeasure.map_map, ← PointMeasure.vadd_eq_map, add_comm a] using
    (h.vadd a).map_smulOfNeZero hc

/-- **Halving the intensity.** On `ℝ` with Lebesgue reference measure, dilating a determinantal
point process of unit intensity, `K x x = 1`, by `2` halves its intensity: the expected number of
points of the dilated process in a bounded window `B` is `vol(B) / 2`. -/
theorem IsDeterminantal.lintegral_count_map_smulOfNeZero_two {N : Ω → PointMeasure ℝ}
    {K : ℝ → ℝ → 𝕜} (h : IsDeterminantal P N K volume) (hK : ∀ x, K x x = 1) {B : Set ℝ}
    (hB : MeasurableSet B) (hBc : IsCompact (closure B)) :
    ∫⁻ ω, (((N ω).map (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)).count B : ℝ≥0∞) ∂P =
      volume B / 2 := by
  rw [(h.map_smulOfNeZero two_ne_zero).lintegral_count hB hBc]
  simp only [hK, mul_one, finrank_self, pow_one, abs_two, RCLike.ofReal_re]
  rw [setLIntegral_const, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.div_eq_inv_mul]

end Rescaling

/-! ### Finite determinantal ensembles -/

section Ensemble

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [MeasurableSpace F]

/-- **Images of finite determinantal ensembles.** Moving each particle of the labelled ensemble of
`φ` with respect to `μ` by a measurable equivalence `e` gives the labelled ensemble of the
functions `φᵢ ∘ e.symm` with respect to the image measure `μ.map e`. -/
theorem map_determinantalEnsemble (μ : Measure E) [SigmaFinite μ] (e : E ≃ᵐ F)
    (φ : ι → E → 𝕜) :
    (determinantalEnsemble μ φ).map (fun x i ↦ e (x i)) =
      determinantalEnsemble (μ.map e) fun i ↦ φ i ∘ e.symm := by
  have : SigmaFinite (μ.map e) := e.sigmaFinite_map
  -- Moving each particle by `e` sends `μⁿ` to `(μ.map e)ⁿ`.
  have hT : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : ι ↦ e)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ.map e) :=
    measurePreserving_pi _ _ fun _ ↦ e.measurable.measurePreserving μ
  rw [← coe_measurableEquiv_piCongrRight fun _ : ι ↦ e, determinantalEnsemble_def,
    MeasurableEquiv.map_withDensity, hT.map_eq, determinantalEnsemble_def]
  congr 1
  funext y
  simp [determinantalDensity_def, coe_measurableEquiv_piCongrRight_symm]

/-- **Scaling the reference measure of a finite determinantal ensemble.** For a finite `r`, the
labelled ensemble of `φ` with respect to `r • μ` is the labelled ensemble of the functions
`√r φᵢ` with respect to `μ`. -/
theorem determinantalEnsemble_smul_measure (μ : Measure E) [SigmaFinite μ] {r : ℝ≥0∞}
    (hr : r ≠ ∞) (φ : ι → E → 𝕜) :
    determinantalEnsemble (r • μ) φ =
      determinantalEnsemble μ fun i y ↦ ((√r.toReal : ℝ) : 𝕜) * φ i y := by
  lift r to ℝ≥0 using hr
  have : SigmaFinite ((r : ℝ≥0∞) • μ) := SMul.sigmaFinite (μ := μ) r
  have hpi : Measure.pi (fun _ : ι ↦ (r : ℝ≥0∞) • μ) =
      ((r : ℝ≥0∞) ^ Fintype.card ι) • Measure.pi fun _ ↦ μ := by
    refine Measure.pi_eq (μ := fun _ : ι ↦ (r : ℝ≥0∞) • μ) fun s _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  -- Multiplying the `n` functions by `√r` multiplies the squared determinant by `rⁿ`.
  have hd (x : ι → E) : ENNReal.ofReal (determinantalDensity
      (fun i y ↦ ((√(r : ℝ≥0∞).toReal : ℝ) : 𝕜) * φ i y) x) =
      ((r : ℝ≥0∞) ^ Fintype.card ι) * ENNReal.ofReal (determinantalDensity φ x) := by
    have hc : (Matrix.of fun i j ↦ ((√(r : ℝ≥0∞).toReal : ℝ) : 𝕜) * φ i (x j)) =
        ((√(r : ℝ≥0∞).toReal : ℝ) : 𝕜) • Matrix.of fun i j ↦ φ i (x j) := by
      ext i j
      simp
    -- The scalar factor: `‖(√r)ⁿ‖² = rⁿ`.
    have hs : ‖((√(r : ℝ≥0∞).toReal : ℝ) : 𝕜) ^ Fintype.card ι‖ ^ 2 =
        (r : ℝ) ^ Fintype.card ι := by
      simp [pow_right_comm _ _ 2]
    simp only [determinantalDensity_def, hc, det_smul, norm_mul, mul_pow, hs, mul_div_assoc]
    simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow]
  rw [determinantalEnsemble_def, hpi, withDensity_smul_measure, determinantalEnsemble_def,
    ← withDensity_smul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  congr 1
  funext x
  rw [hd, Pi.smul_apply, smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Affine rescalings of finite determinantal ensembles.** For an additive Haar reference
measure on a real vector space of dimension `d`, `c ≠ 0` and `a`, the particles `c • (xᵢ - a)` of
the labelled ensemble of `φ` form the labelled ensemble of the functions
`|c|^(-d/2) φᵢ (a + c⁻¹ • y)`, whose kernel is `|c|⁻ᵈ K (a + c⁻¹ • x) (a + c⁻¹ • y)`. -/
theorem map_smul_sub_determinantalEnsemble {c : ℝ} (hc : c ≠ 0) (a : E) (φ : ι → E → 𝕜) :
    (determinantalEnsemble μ φ).map (fun x i ↦ c • (x i - a)) =
      determinantalEnsemble μ fun i y ↦
        ((√((|c| ^ finrank ℝ E)⁻¹) : ℝ) : 𝕜) * φ i (a + c⁻¹ • y) := by
  let e := ((Homeomorph.subRight a).trans (Homeomorph.smulOfNeZero c hc)).toMeasurableEquiv
  have he : (fun x : ι → E ↦ fun i ↦ c • (x i - a)) = fun x i ↦ e (x i) := by
    ext x i
    simp [e]
  have hμ : μ.map e = ENNReal.ofReal (|c ^ finrank ℝ E|⁻¹) • μ := by
    have he' : (e : E → E) = (c • ·) ∘ (· - a) := by
      ext x
      simp [e]
    rw [he', ← Measure.map_map (measurable_const_smul c) (measurable_sub_const a),
      map_sub_right_eq_self μ a, Measure.map_addHaar_smul μ hc, abs_inv]
  have hsymm (y : E) : e.symm y = a + c⁻¹ • y := by
    simp [e, add_comm]
  rw [he, map_determinantalEnsemble, hμ, determinantalEnsemble_smul_measure _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), abs_pow]
  simp only [Function.comp_apply, hsymm]

end Ensemble

end TauCeti
