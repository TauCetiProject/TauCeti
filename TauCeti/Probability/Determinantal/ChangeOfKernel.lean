/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.PointProcess
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Determinantal.KernelMatrix

/-!
# Changes of kernel and reference measure for determinantal point processes

The kernel and the reference measure of a determinantal point process are not determined by the
process. The defining identity of `TauCeti.IsDeterminantal` involves the kernel `K` only through
the kernel determinants `det [K (xᵢ, xⱼ)]` at almost every tuple, so a measurable kernel with
almost everywhere the same determinants defines the same processes
(`TauCeti.IsDeterminantal.of_ae_det_eq`). This file records three such changes.

* **Gauge.** For a measurable nowhere-vanishing `h`, the kernels `h x * K x y * (h y)⁻¹` and `K`
  have the same kernel determinants at every tuple.
* **Indistinguishable kernels.** Measurable kernels that agree `μ`-almost everywhere on the
  diagonal and `μ ⊗ μ`-almost everywhere have the same kernel matrices at almost every tuple: two
  distinct coordinates of a tuple are `μ ⊗ μ`-distributed up to a factor, and a diagonal entry is
  a value at a single point. The diagonal hypothesis cannot be dropped: for Lebesgue measure the
  kernels `1{x = y}` and `0` agree `μ ⊗ μ`-almost everywhere, and the first is the kernel of the
  Poisson process, the second of the empty process.
* **Reference measure.** A density `f` of the reference measure moves into the kernel: the
  process is determinantal with kernel `K` for `f μ` exactly when it is with kernel
  `√(f x) * K x y * √(f y)` for `μ`, since `(f μ)ⁿ` has the density `∏ᵢ f (xᵢ)` with respect to
  `μⁿ` and the weighted kernel has the determinants `∏ᵢ f (xᵢ) * det [K (xᵢ, xⱼ)]`.

## Main results

* `TauCeti.IsDeterminantal.of_ae_det_eq`: transfer to a kernel with almost everywhere the same
  determinants.
* `TauCeti.isDeterminantal_gauge_iff`: gauge invariance.
* `TauCeti.ae_submatrix_eq_of_ae_eq`, `TauCeti.isDeterminantal_congr`: indistinguishable
  kernels.
* `TauCeti.ae_det_nonneg_withDensity_iff`, `TauCeti.setLIntegral_ofReal_re_det_withDensity`,
  `TauCeti.isDeterminantal_withDensity_iff`: change of reference measure.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS, 2009, §4.2, observation (4),
  pp. 48–49.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2020, Remark 5.1.2, p. 228, Remark 5.1.7 and Definition 5.1.8, p. 230,
  Proposition 5.1.11, p. 231.
-/

public section

noncomputable section

open MeasureTheory Matrix Set Function
open scoped ENNReal NNReal ComplexOrder

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K K' : S → S → 𝕜} {μ : Measure S}

/-- A determinantal point process with kernel `K` is determinantal with every measurable kernel
`K'` whose kernel determinants agree with those of `K` at almost every tuple. -/
theorem IsDeterminantal.of_ae_det_eq (h : IsDeterminantal P N K μ)
    (hK' : Measurable (uncurry K'))
    (hdet : ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      ((Matrix.of K').submatrix x x).det = ((Matrix.of K).submatrix x x).det) :
    IsDeterminantal P N K' μ where
  measurable := h.measurable
  measurable_kernel := hK'
  ae_det_nonneg n := by
    filter_upwards [h.ae_det_nonneg n, hdet n] with x hx hd
    rwa [hd]
  lintegral_factorialCountMoment B c hB hBc hd := by
    rw [h.lintegral_factorialCountMoment B c hB hBc hd]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hdet _] with x hx
    rw [hx]

/-- **Gauge invariance** (Baccelli–Błaszczyszyn–Karray, Remark 5.1.7). For a measurable
nowhere-vanishing `h`, the kernels `h x * K x y * (h y)⁻¹` and `K` define the same determinantal
point processes. -/
theorem isDeterminantal_gauge_iff {h : S → 𝕜} (hm : Measurable h) (hh : ∀ x, h x ≠ 0) :
    IsDeterminantal P N (fun x y ↦ h x * K x y * (h y)⁻¹) μ ↔ IsDeterminantal P N K μ := by
  refine ⟨fun H ↦ H.of_ae_det_eq ?_ fun n ↦ ae_of_all _ fun x ↦ (det_submatrix_gauge K hh x).symm,
    fun H ↦ H.of_ae_det_eq (((hm.comp measurable_fst).mul H.measurable_kernel).mul
      (hm.comp measurable_snd).inv) fun n ↦ ae_of_all _ (det_submatrix_gauge K hh)⟩
  have hK : uncurry K = fun p ↦
      (h p.1)⁻¹ * uncurry (fun x y ↦ h x * K x y * (h y)⁻¹) p * h p.2 := by
    ext ⟨x, y⟩
    simp only [uncurry_apply_pair]
    field_simp [hh x, hh y]
  rw [hK]
  exact ((hm.comp measurable_fst).inv.mul H.measurable_kernel).mul (hm.comp measurable_snd)

omit [RCLike 𝕜] [TopologicalSpace S] in
/-- Kernels that agree almost everywhere on the diagonal and `μ ⊗ μ`-almost everywhere have the
same kernel matrices at almost every tuple. -/
theorem ae_submatrix_eq_of_ae_eq [SigmaFinite μ] (hdiag : ∀ᵐ x ∂μ, K x x = K' x x)
    (hoff : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K' p.1 p.2) {ι : Type*} [Fintype ι] :
    ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ μ),
      (Matrix.of K).submatrix x x = (Matrix.of K').submatrix x x := by
  have hentry (i j : ι) : ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ μ), K (x i) (x j) = K' (x i) (x j) := by
    rcases eq_or_ne i j with rfl | hij
    · exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : ι ↦ μ) i).ae hdiag
    · exact (Measure.quasiMeasurePreserving_eval_pair (fun _ : ι ↦ μ) hij).ae hoff
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hentry i)] with x hx
  ext i j
  exact hx i j

/-- **Indistinguishable kernels define the same processes** (Baccelli–Błaszczyszyn–Karray,
Definition 5.1.8 and Proposition 5.1.11). Measurable kernels that agree `μ`-almost everywhere on
the diagonal and `μ ⊗ μ`-almost everywhere are kernels of the same determinantal point
processes. -/
theorem isDeterminantal_congr [SigmaFinite μ] (hK : Measurable (uncurry K))
    (hK' : Measurable (uncurry K')) (hdiag : ∀ᵐ x ∂μ, K x x = K' x x)
    (hoff : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K' p.1 p.2) :
    IsDeterminantal P N K μ ↔ IsDeterminantal P N K' μ :=
  ⟨fun H ↦ H.of_ae_det_eq hK' fun _ ↦
      (ae_submatrix_eq_of_ae_eq hdiag hoff).mono fun x hx ↦ by rw [hx],
    fun H ↦ H.of_ae_det_eq hK fun _ ↦
      (ae_submatrix_eq_of_ae_eq hdiag hoff).mono fun x hx ↦ by rw [hx]⟩

section WithDensity

variable [SigmaFinite μ] {f : S → ℝ≥0}

omit [TopologicalSpace S] in
/-- The kernel determinants of `K` are nonnegative almost everywhere for the measure with density
`f` exactly when those of the weighted kernel `√(f x) * K x y * √(f y)` are for `μ`. -/
theorem ae_det_nonneg_withDensity_iff (hf : AEMeasurable f μ) (K : S → S → 𝕜) (n : ℕ) :
    (∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ (f x : ℝ≥0∞)),
        0 ≤ ((Matrix.of K).submatrix x x).det) ↔
      ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), 0 ≤ ((Matrix.of fun y z ↦
        ((NNReal.sqrt (f y) : ℝ) : 𝕜) * K y z * ((NNReal.sqrt (f z) : ℝ) : 𝕜)).submatrix
          x x).det := by
  have hm : AEMeasurable (fun x : Fin n → S ↦ ∏ i, (f (x i) : ℝ≥0∞))
      (Measure.pi fun _ ↦ μ) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦ (hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i)).coe_nnreal_ennreal
  rw [pi_withDensity₀ (fun _ : Fin n ↦ μ) fun _ ↦ hf.coe_nnreal_ennreal, ae_withDensity_iff' hm]
  refine Filter.eventually_congr (ae_of_all _ fun x ↦ ?_)
  have hprod : ∏ i, ((f (x i) : ℝ) : 𝕜) = (((∏ i, f (x i) : ℝ≥0) : ℝ) : 𝕜) := by push_cast; rfl
  have hne : ∏ i, (f (x i) : ℝ≥0∞) ≠ 0 ↔ ∏ i, f (x i) ≠ 0 := by exact_mod_cast Iff.rfl
  rw [det_submatrix_sqrt_mul_mul_sqrt, hprod, hne]
  rcases eq_or_ne (∏ i, f (x i)) 0 with h0 | h0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((∏ i, f (x i) : ℝ≥0) : ℝ) := by positivity
    rw [RCLike.nonneg_iff (K := 𝕜), RCLike.nonneg_iff (K := 𝕜), RCLike.re_ofReal_mul,
      RCLike.im_ofReal_mul, mul_nonneg_iff_of_pos_left hpos, mul_eq_zero, or_iff_right hpos.ne']
    simp [h0]

omit [TopologicalSpace S] in
/-- The integral of the kernel determinants of `K` for the measure with density `f` is the
integral of those of the weighted kernel `√(f x) * K x y * √(f y)` for `μ`. -/
theorem setLIntegral_ofReal_re_det_withDensity (hf : AEMeasurable f μ) (K : S → S → 𝕜) {n : ℕ}
    (s : Set (Fin n → S)) :
    ∫⁻ x in s, ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
        ∂(Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ (f x : ℝ≥0∞)) =
      ∫⁻ x in s, ENNReal.ofReal (RCLike.re ((Matrix.of fun y z ↦
        ((NNReal.sqrt (f y) : ℝ) : 𝕜) * K y z * ((NNReal.sqrt (f z) : ℝ) : 𝕜)).submatrix x x).det)
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hm : AEMeasurable (fun x : Fin n → S ↦ ∏ i, (f (x i) : ℝ≥0∞))
      (Measure.pi fun _ ↦ μ) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦ (hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i)).coe_nnreal_ennreal
  rw [pi_withDensity₀ (fun _ : Fin n ↦ μ) fun _ ↦ hf.coe_nnreal_ennreal,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀' _ s hm.restrict _
      (ae_of_all _ fun x ↦ ENNReal.prod_lt_top fun i _ ↦ ENNReal.coe_lt_top)]
  refine lintegral_congr fun x ↦ ?_
  have hprod : ∏ i, ((f (x i) : ℝ) : 𝕜) = (((∏ i, f (x i) : ℝ≥0) : ℝ) : 𝕜) := by push_cast; rfl
  rw [det_submatrix_sqrt_mul_mul_sqrt, hprod, RCLike.re_ofReal_mul,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, Pi.mul_apply]
  push_cast
  rfl

/-- **Change of reference measure** (Hough–Krishnapur–Peres–Virág, §4.2, observation (4);
Baccelli–Błaszczyszyn–Karray, Remark 5.1.2). A point process is determinantal with kernel `K` for
the measure with density `f` with respect to `μ` exactly when it is determinantal for `μ` with the
weighted kernel `√(f x) * K x y * √(f y)`. -/
theorem isDeterminantal_withDensity_iff (hf : Measurable f) (hK : Measurable (uncurry K)) :
    IsDeterminantal P N K (μ.withDensity fun x ↦ (f x : ℝ≥0∞)) ↔
      IsDeterminantal P N (fun x y ↦
        ((NNReal.sqrt (f x) : ℝ) : 𝕜) * K x y * ((NNReal.sqrt (f y) : ℝ) : 𝕜)) μ := by
  have hs : Measurable fun x ↦ ((NNReal.sqrt (f x) : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.measurable.comp
      (NNReal.continuous_sqrt.measurable.comp hf).coe_nnreal_real
  refine ⟨fun H ↦ ⟨H.measurable, ((hs.comp measurable_fst).mul hK).mul (hs.comp measurable_snd),
      fun n ↦ (ae_det_nonneg_withDensity_iff hf.aemeasurable K n).1 (H.ae_det_nonneg n),
      fun B c hB hBc hd ↦ ?_⟩,
    fun H ↦ ⟨H.measurable, hK,
      fun n ↦ (ae_det_nonneg_withDensity_iff hf.aemeasurable K n).2 (H.ae_det_nonneg n),
      fun B c hB hBc hd ↦ ?_⟩⟩
  · rw [H.lintegral_factorialCountMoment B c hB hBc hd,
      setLIntegral_ofReal_re_det_withDensity hf.aemeasurable]
  · rw [H.lintegral_factorialCountMoment B c hB hBc hd,
      setLIntegral_ofReal_re_det_withDensity hf.aemeasurable]

end WithDensity

end TauCeti
