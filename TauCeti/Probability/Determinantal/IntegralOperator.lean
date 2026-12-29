/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Basic
public import TauCeti.Probability.Determinantal.SpectralForm
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Algebra.Algebra.Spectrum.Quasispectrum
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The integral operator of a spectral form

Let `F` be a spectral form of a kernel `K` on a measurable window `W` (`TauCeti.SpectralForm`):
on a carrier of full measure in `W`, `K x y = ∑ₖ λₖ φₖ(x) conj (φₖ(y))` with nonnegative summable
eigenvalues `λₖ` and eigenfunctions `φₖ`, orthonormal in `L²(μ|W)` where `λₖ ≠ 0`. Let `T` be an
integral operator of `K` on `L²(μ|W)` (`TauCeti.IsKernelOperatorL2`). Then `T` is the operator
`∑ₖ λₖ |φₖ⟩⟨φₖ|`, the series converging in operator norm. Hence `T` is positive, and it is trace
class with trace norm `‖T‖₁ = ∑ₖ λₖ`, which is also the integral of the diagonal of `K` over `W`
(`TauCeti.SpectralForm.lintegral_re_apply_self`). Each `φₖ` with `λₖ ≠ 0` is an eigenvector of `T`
with eigenvalue `λₖ`, and Bessel's inequality bounds `⟪f, T f⟫` by `‖f‖²` when every `λₖ ≤ 1`, so
the spectrum of `T` lies in `[0, 1]` exactly when every eigenvalue is at most `1`.

## Main definitions

* `TauCeti.SpectralForm.eigenvector F k`: the eigenfunction `φₖ` as a vector of `L²(μ|W)`.

## Main results

* `TauCeti.SpectralForm.inner_eigenvector`, `TauCeti.SpectralForm.orthonormal_eigenvector`: the
  eigenvectors of nonzero eigenvalue are orthonormal.
* `TauCeti.SpectralForm.memLp`: the kernel is square-integrable on `W × W`.
* `TauCeti.SpectralForm.exists_isKernelOperatorL2`: the kernel admits an integral operator on
  `L²(μ|W)`.
* `TauCeti.SpectralForm.hasSum_rankOne`: `T = ∑ₖ λₖ |φₖ⟩⟨φₖ|` in operator norm.
* `TauCeti.SpectralForm.isPositive`: `T` is positive.
* `TauCeti.SpectralForm.nuclearENorm_eq_tsum`: `‖T‖₁ = ∑ₖ λₖ` in `ℝ≥0∞`.
* `TauCeti.SpectralForm.apply_eigenvector`: `T φₖ = λₖ φₖ` when `λₖ ≠ 0`.
* `TauCeti.SpectralForm.le_one_iff`: `T ≤ 1` if and only if every `λₖ ≤ 1` (Bessel's inequality,
  `TauCeti.SpectralForm.le_one`).
* `TauCeti.SpectralForm.spectrum_subset_Icc_iff`: the real spectrum of `T` lies in `[0, 1]` if and
  only if every `λₖ ≤ 1`; `TauCeti.SpectralForm.spectrum_complex_subset_Icc_iff` is the same for
  the complex spectrum when `𝕜 = ℂ`.
* `TauCeti.SpectralForm.integralOperator`: over `ℂ`, positivity, the trace norm, the integral of
  the diagonal and the spectrum together.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Assumption 4.2.3
  (p. 51) and (4.2.12) (p. 52).
-/

public section

noncomputable section

open MeasureTheory Filter ComplexConjugate InnerProductSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace TauCeti

namespace SpectralForm

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S] {K : S → S → 𝕜} {μ : Measure S}
  {W : Set S} (F : SpectralForm K μ W)

/-- The eigenfunction `φₖ` of a spectral form as a vector of `L²(μ|W)`. -/
def eigenvector (k : ℕ) : Lp 𝕜 2 (μ.restrict W) :=
  (F.memLp_eigenfunction k).toLp (F.eigenfunction k)

theorem eigenvector_def (k : ℕ) :
    F.eigenvector k = (F.memLp_eigenfunction k).toLp (F.eigenfunction k) :=
  (rfl)

/-- The eigenvector `φₖ` is represented by the eigenfunction `φₖ`. -/
theorem coeFn_eigenvector (k : ℕ) : ⇑(F.eigenvector k) =ᵐ[μ.restrict W] F.eigenfunction k :=
  MemLp.coeFn_toLp _

/-- **Orthonormality**: the eigenvectors of nonzero eigenvalue are orthonormal in `L²(μ|W)`. -/
theorem inner_eigenvector {i j : ℕ} (hi : F.eigenvalue i ≠ 0) (hj : F.eigenvalue j ≠ 0) :
    ⟪F.eigenvector i, F.eigenvector j⟫_𝕜 = if i = j then 1 else 0 := by
  rw [← F.orthonormal i j hi hj, F.eigenvector_def i,
    L2.toLp_inner_of_ae_eq _ (F.coeFn_eigenvector j)]
  simp only [RCLike.inner_apply, mul_comm]

/-- The eigenvectors of nonzero eigenvalue form an orthonormal family in `L²(μ|W)`. -/
theorem orthonormal_eigenvector :
    Orthonormal 𝕜 fun i : {k // F.eigenvalue k ≠ 0} ↦ F.eigenvector i :=
  orthonormal_iff_ite.2 fun i j ↦ by
    simpa only [Subtype.ext_iff] using F.inner_eigenvector i.property j.property

/-- An eigenvector of nonzero eigenvalue has norm `1`. -/
theorem norm_eigenvector {k : ℕ} (hk : F.eigenvalue k ≠ 0) : ‖F.eigenvector k‖ = 1 :=
  F.orthonormal_eigenvector.1 ⟨k, hk⟩

/-- The weights `λₖ ‖φₖ‖²` of the expansion are the eigenvalues. -/
@[simp] theorem eigenvalue_mul_norm_eigenvector_sq (k : ℕ) :
    F.eigenvalue k * ‖F.eigenvector k‖ ^ 2 = F.eigenvalue k := by
  by_cases hk : F.eigenvalue k = 0
  · rw [hk, zero_mul]
  · rw [F.norm_eigenvector hk, one_pow, mul_one]

/-- A vector of norm at most `‖φₖ‖²`, scaled by `λₖ`, has norm at most `λₖ`. -/
private theorem norm_eigenvalue_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (k : ℕ) {v : E} (hv : ‖v‖ ≤ ‖F.eigenvector k‖ ^ 2) :
    ‖(F.eigenvalue k : 𝕜) • v‖ ≤ F.eigenvalue k := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (F.eigenvalue_nonneg k)]
  calc F.eigenvalue k * ‖v‖ ≤ F.eigenvalue k * ‖F.eigenvector k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hv (F.eigenvalue_nonneg k)
    _ = F.eigenvalue k := F.eigenvalue_mul_norm_eigenvector_sq k

/-- The `k`-th term `λₖ φₖ ⊗ conj φₖ` of the kernel series in `L²(μ|W ⊗ μ|W)`. -/
private def kernelTerm (k : ℕ) : Lp 𝕜 2 ((μ.restrict W).prod (μ.restrict W)) :=
  (F.eigenvalue k : 𝕜) • Lp.prodMul (F.eigenvector k) (star (F.eigenvector k))

private theorem summable_kernelTerm : Summable F.kernelTerm :=
  Summable.of_norm_bounded F.summable_eigenvalue fun k ↦ F.norm_eigenvalue_smul_le k <| by
    simpa only [sq, norm_star] using Lp.norm_prodMul_le (F.eigenvector k) (star (F.eigenvector k))

/-- The kernel series represents `K` almost everywhere on `W × W`. -/
private theorem tsum_kernelTerm_ae_eq (hW : MeasurableSet W) :
    ⇑(∑' k, F.kernelTerm k) =ᵐ[(μ.restrict W).prod (μ.restrict W)] fun z ↦ K z.1 z.2 := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := μ.restrict W) (ν := μ.restrict W)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := μ.restrict W) (ν := μ.restrict W)
  have hterm : ∀ᵐ z ∂(μ.restrict W).prod (μ.restrict W), ∀ k, F.kernelTerm k z =
      (F.eigenvalue k : 𝕜) * F.eigenfunction k z.1 * conj (F.eigenfunction k z.2) := by
    refine ae_all_iff.2 fun k ↦ ?_
    filter_upwards [Lp.coeFn_smul (F.eigenvalue k : 𝕜) (Lp.prodMul (F.eigenvector k)
      (star (F.eigenvector k))), Lp.coeFn_prodMul (F.eigenvector k) (star (F.eigenvector k)),
      h1.ae (F.coeFn_eigenvector k), h2.ae (Lp.coeFn_star (F.eigenvector k)),
      h2.ae (F.coeFn_eigenvector k)] with z hs hp he1 hst he2
    rw [kernelTerm, hs, Pi.smul_apply, hp, hst, Pi.star_apply, he1, he2, smul_eq_mul,
      RCLike.star_def, mul_assoc]
  refine Lp.ae_eq_of_hasSum_of_ae_hasSum F.summable_kernelTerm.hasSum ?_
  filter_upwards [hterm, h1.ae (F.ae_mem_carrier hW), h2.ae (F.ae_mem_carrier hW)]
    with z hz hz1 hz2
  simpa only [hz] using F.hasSum z.1 hz1 z.2 hz2

include F in
/-- A kernel with a spectral form on a measurable window is square-integrable there. -/
theorem memLp (hW : MeasurableSet W) :
    MemLp (fun z ↦ K z.1 z.2) 2 ((μ.restrict W).prod (μ.restrict W)) :=
  (Lp.memLp _).ae_eq (F.tsum_kernelTerm_ae_eq hW)

variable {T : Lp 𝕜 2 (μ.restrict W) →L[𝕜] Lp 𝕜 2 (μ.restrict W)}

/-- The diagonal expansion bounds the series for the conjugate kernel row in L². -/
private theorem summable_conj_row {x : S} (hx : x ∈ F.carrier) :
    Summable fun k ↦ conj ((F.eigenvalue k : 𝕜) * F.eigenfunction k x) • F.eigenvector k := by
  refine Summable.of_norm_bounded
    ((F.hasSum_re_apply_self hx).summable.add F.summable_eigenvalue) fun k ↦ ?_
  rw [norm_smul, RCLike.norm_conj, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (F.eigenvalue_nonneg k)]
  by_cases hk : F.eigenvalue k = 0
  · simp [hk]
  rw [F.norm_eigenvector hk, mul_one, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖F.eigenfunction k x‖ - 1)])
    (F.eigenvalue_nonneg k)

/-- Pair the conjugate kernel row with a vector to integrate the series termwise. -/
private theorem hasSum_integral_mul (hW : MeasurableSet W) {x : S} (hx : x ∈ F.carrier)
    (f : Lp 𝕜 2 (μ.restrict W)) :
    HasSum (fun k ↦ (F.eigenvalue k : 𝕜) * F.eigenfunction k x * ⟪F.eigenvector k, f⟫_𝕜)
      (∫ y, K x y * f y ∂μ.restrict W) := by
  let c := fun k ↦ conj ((F.eigenvalue k : 𝕜) * F.eigenfunction k x)
  obtain ⟨v, hv⟩ : Summable (fun k ↦ c k • F.eigenvector k) := F.summable_conj_row hx
  have he : ⇑v =ᵐ[μ.restrict W] fun y ↦ conj (K x y) := by
    refine Lp.ae_eq_of_hasSum_of_ae_hasSum hv ?_
    filter_upwards [F.ae_mem_carrier hW, ae_all_iff.2 F.coeFn_eigenvector,
      ae_all_iff.2 (fun k ↦ Lp.coeFn_smul (c k) (F.eigenvector k))] with y hy he hs
    simp only [hs, Pi.smul_apply, he, smul_eq_mul]
    simpa only [c, RCLike.star_def, map_mul, starRingEnd_self_apply]
      using (F.hasSum x hx y hy).star
  have hi : ⟪v, f⟫_𝕜 = ∫ y, K x y * f y ∂μ.restrict W := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he] with y hy
    simp [RCLike.inner_apply, hy, mul_comm]
  rw [← hi]
  simpa only [innerSL_apply_apply, RCLike.star_def, inner_conj_symm, inner_smul_left,
    c, starRingEnd_self_apply] using (hv.mapL (innerSL 𝕜 f)).star

private theorem exists_hasSum_rankOne (hW : MeasurableSet W) :
    ∃ T : Lp 𝕜 2 (μ.restrict W) →L[𝕜] Lp 𝕜 2 (μ.restrict W),
      (IsKernelOperatorL2 T fun z ↦ K z.1 z.2) ∧
      HasSum (fun k ↦ (F.eigenvalue k : 𝕜) • rankOne 𝕜 (F.eigenvector k) (F.eigenvector k)) T := by
  have hs : Summable fun k ↦ (F.eigenvalue k : 𝕜) •
      rankOne 𝕜 (F.eigenvector k) (F.eigenvector k) :=
    Summable.of_norm_bounded F.summable_eigenvalue fun k ↦
      F.norm_eigenvalue_smul_le k (v := rankOne 𝕜 (F.eigenvector k) (F.eigenvector k))
        (by rw [norm_rankOne, sq])
  refine ⟨_, ?_, hs.hasSum⟩
  rw [isKernelOperatorL2_def]
  intro f
  have h := hs.hasSum.mapL (ContinuousLinearMap.apply 𝕜 _ f)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply, smul_smul] at h
  refine Lp.ae_eq_of_hasSum_of_ae_hasSum h ?_
  filter_upwards [F.ae_mem_carrier hW, ae_all_iff.2 F.coeFn_eigenvector,
    ae_all_iff.2 (fun k ↦ Lp.coeFn_smul ((F.eigenvalue k : 𝕜) * ⟪F.eigenvector k, f⟫_𝕜)
      (F.eigenvector k))] with x hx he ha
  simpa only [ha, Pi.smul_apply, he, smul_eq_mul, mul_right_comm] using
    F.hasSum_integral_mul hW hx f

include F in
/-- A kernel with a spectral form on a measurable window admits an integral operator. -/
theorem exists_isKernelOperatorL2 (hW : MeasurableSet W) :
    ∃ T : Lp 𝕜 2 (μ.restrict W) →L[𝕜] Lp 𝕜 2 (μ.restrict W),
      IsKernelOperatorL2 T fun z ↦ K z.1 z.2 :=
  (F.exists_hasSum_rankOne hW).imp fun _ h ↦ h.1

/-- **The spectral expansion of the integral operator**: an integral operator `T` of a kernel
with a spectral form on a measurable window `W` is `∑ₖ λₖ |φₖ⟩⟨φₖ|`, the series converging in
operator norm. -/
theorem hasSum_rankOne (hW : MeasurableSet W) (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) :
    HasSum (fun k ↦ (F.eigenvalue k : 𝕜) • rankOne 𝕜 (F.eigenvector k) (F.eigenvector k)) T := by
  obtain ⟨S, hS, hs⟩ := F.exists_hasSum_rankOne hW
  rwa [hT.unique hS]

include F in
/-- **The integral operator of a spectral form is positive.** -/
theorem isPositive (hW : MeasurableSet W) (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) :
    T.IsPositive := by
  have hclosed : IsClosed {A : Lp 𝕜 2 (μ.restrict W) →L[𝕜] Lp 𝕜 2 (μ.restrict W) |
      A.IsPositive} :=
    ContinuousLinearMapWOT.isClosed_setOf_isPositive.preimage
      ContinuousLinearMapWOT.continuous_ofCLM
  refine hclosed.mem_of_tendsto (F.hasSum_rankOne hW hT) (Eventually.of_forall fun s ↦ ?_)
  exact ContinuousLinearMap.isPositive_sum s fun k _ ↦
    (isPositive_rankOne_self _).smul_of_nonneg (RCLike.ofReal_nonneg.2 (F.eigenvalue_nonneg k))

/-- The diagonal entries of the integral operator: `re ⟪f, T f⟫ = ∑ₖ λₖ |⟪f, φₖ⟫|²`. -/
theorem hasSum_re_inner_apply_self (hW : MeasurableSet W)
    (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) (f : Lp 𝕜 2 (μ.restrict W)) :
    HasSum (fun k ↦ F.eigenvalue k * ‖⟪f, F.eigenvector k⟫_𝕜‖ ^ 2) (RCLike.re ⟪f, T f⟫_𝕜) := by
  have h := (((F.hasSum_rankOne hW hT).mapL (ContinuousLinearMap.apply 𝕜 _ f)).mapL
    (innerSL 𝕜 f)).mapL RCLike.reCLM
  simp only [RCLike.reCLM_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    smul_apply, rankOne_apply, inner_smul_right] at h
  convert h using 2 with k
  -- `⟪φₖ, f⟫ ⟪f, φₖ⟫ = |⟪f, φₖ⟫|²`, a real number
  rw [← inner_conj_symm f, RCLike.mul_conj, RCLike.norm_conj]
  norm_cast

/-- **The trace norm of the integral operator of a spectral form** is the sum of the eigenvalues:
`‖T‖₁ = ∑ₖ λₖ` in `ℝ≥0∞`. -/
theorem nuclearENorm_eq_tsum (hW : MeasurableSet W) (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) :
    T.nuclearENorm = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 (μ.restrict W))
  have hnn (k : ℕ) (f : Lp 𝕜 2 (μ.restrict W)) :
      0 ≤ F.eigenvalue k * ‖⟪f, F.eigenvector k⟫_𝕜‖ ^ 2 :=
    mul_nonneg (F.eigenvalue_nonneg k) (sq_nonneg _)
  rw [(F.isPositive hW hT).nuclearENorm_eq_tsum_inner b]
  simp only [inner_re_symm (T _)]
  -- Expand each diagonal entry, exchange the sums, and use Parseval for each eigenvector.
  calc ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, T (b i)⟫_𝕜)
      = ∑' i, ∑' k, ENNReal.ofReal (F.eigenvalue k * ‖⟪b i, F.eigenvector k⟫_𝕜‖ ^ 2) := by
        refine tsum_congr fun i ↦ ?_
        have h := F.hasSum_re_inner_apply_self hW hT (b i)
        rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hnn · (b i)) h.summable]
    _ = ∑' k, ∑' i, ENNReal.ofReal (F.eigenvalue k * ‖⟪b i, F.eigenvector k⟫_𝕜‖ ^ 2) :=
        tsum_comm
    _ = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
        refine tsum_congr fun k ↦ ?_
        have h := (b.hasSum_norm_inner_sq (F.eigenvector k)).mul_left (F.eigenvalue k)
        rw [← ENNReal.ofReal_tsum_of_nonneg (hnn k <| b ·) h.summable, h.tsum_eq,
          F.eigenvalue_mul_norm_eigenvector_sq k]

/-- **Eigenvectors**: each eigenfunction of nonzero eigenvalue is an eigenvector of the integral
operator, `T φₖ = λₖ φₖ`. -/
theorem apply_eigenvector (hW : MeasurableSet W) (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2)
    {k : ℕ} (hk : F.eigenvalue k ≠ 0) :
    T (F.eigenvector k) = (F.eigenvalue k : 𝕜) • F.eigenvector k := by
  have hs := (hasSum_subtype_iff_of_support_subset (s := {k | F.eigenvalue k ≠ 0})
    fun k hk h0 ↦ hk (by simp [h0])).2 (F.hasSum_rankOne hW hT)
  exact F.orthonormal_eigenvector.apply_eq_of_hasSum_smul_rankOne
    (c := fun i ↦ (F.eigenvalue i : 𝕜)) (f := fun i ↦ F.eigenvector i) hs ⟨k, hk⟩

/-- Each nonzero eigenvalue `λₖ` lies in the real spectrum of the integral operator. -/
theorem eigenvalue_mem_spectrum (hW : MeasurableSet W)
    (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) {k : ℕ} (hk : F.eigenvalue k ≠ 0) :
    F.eigenvalue k ∈ spectrum ℝ T := by
  have h : Module.End.HasEigenvector (T : Module.End 𝕜 (Lp 𝕜 2 (μ.restrict W)))
      (F.eigenvalue k : 𝕜) (F.eigenvector k) :=
    ⟨Module.End.mem_eigenspace_iff.2 (F.apply_eigenvector hW hT hk), fun h0 ↦ by
      simpa [h0] using F.norm_eigenvector hk⟩
  have hmem := (Module.End.hasEigenvalue_of_hasEigenvector h).mem_spectrum
  rw [← ContinuousLinearMap.spectrum_eq] at hmem
  exact (spectrum.algebraMap_mem_iff 𝕜).1 hmem

/-- **Bessel bound**: if every eigenvalue is at most `1`, then `re ⟪f, T f⟫ ≤ ‖f‖²` for every `f`,
that is, the integral operator is at most the identity. -/
theorem le_one (hW : MeasurableSet W) (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2)
    (h : ∀ k, F.eigenvalue k ≤ 1) : T ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨isPositive_one.isSymmetric.sub (F.isPositive hW hT).isSymmetric, fun x ↦ ?_⟩
  -- Bessel's inequality for the orthonormal eigenvectors of nonzero eigenvalue.
  have hs := (hasSum_subtype_iff_of_support_subset (s := {k | F.eigenvalue k ≠ 0})
    fun k hk ↦ left_ne_zero_of_mul hk).2 (F.hasSum_re_inner_apply_self hW hT x)
  have hx : RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
    refine (hasSum_le (fun i ↦ ?_) hs (F.orthonormal_eigenvector.inner_products_summable
      x).hasSum).trans (F.orthonormal_eigenvector.tsum_inner_products_le x)
    rw [norm_inner_symm]
    exact mul_le_of_le_one_left (sq_nonneg _) (h i)
  rw [inner_re_symm] at hx
  simpa [reApplyInnerSelf_apply, inner_sub_left, inner_self_eq_norm_sq] using hx

/-- **The spectrum of the integral operator** lies in `[0, 1]` exactly when every eigenvalue is
at most `1`. -/
theorem spectrum_subset_Icc_iff (hW : MeasurableSet W)
    (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) :
    spectrum ℝ T ⊆ Set.Icc 0 1 ↔ ∀ k, F.eigenvalue k ≤ 1 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk : F.eigenvalue k = 0
    · rw [hk]
      exact zero_le_one
    · exact (h (F.eigenvalue_mem_spectrum hW hT hk)).2
  refine TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap
    (nonneg_iff_isPositive.2 (F.isPositive hW hT)) ?_
  rw [map_one]
  exact F.le_one hW hT h

/-- **The operator bound `T ≤ 1`** holds for the integral operator exactly when every eigenvalue
is at most `1`. -/
theorem le_one_iff (hW : MeasurableSet W) (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) :
    T ≤ 1 ↔ ∀ k, F.eigenvalue k ≤ 1 := by
  refine ⟨fun h ↦ (F.spectrum_subset_Icc_iff hW hT).1 ?_, F.le_one hW hT⟩
  refine TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap
    (nonneg_iff_isPositive.2 (F.isPositive hW hT)) ?_
  rwa [map_one]

end SpectralForm

section Complex

open scoped ComplexOrder

variable {S : Type*} [MeasurableSpace S] {K : S → S → ℂ} {μ : Measure S} {W : Set S}
  (F : SpectralForm K μ W)
  {T : Lp ℂ 2 (μ.restrict W) →L[ℂ] Lp ℂ 2 (μ.restrict W)}

/-- **The complex spectrum of the integral operator** of a spectral form lies in `[0, 1]`
exactly when every eigenvalue is at most `1`. -/
theorem SpectralForm.spectrum_complex_subset_Icc_iff (hW : MeasurableSet W)
    (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) :
    spectrum ℂ T ⊆ Set.Icc 0 1 ↔ ∀ k, F.eigenvalue k ≤ 1 := by
  rw [← F.spectrum_subset_Icc_iff hW hT,
    ← (F.isPositive hW hT).isSelfAdjoint.spectrumRestricts.algebraMap_image,
    Set.image_subset_iff]
  refine forall₂_congr fun r _ ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Icc, Complex.coe_algebraMap, Complex.zero_le_real,
    ← Complex.ofReal_one, Complex.real_le_real]

/-- **The integral operator of a spectral form** on a measurable window is positive and trace
class, with trace norm `∑ₖ λₖ`, which is also the lower integral `∫⁻_W ofReal (re K(x, x)) dμ` of
the diagonal; its spectrum lies in `[0, 1]` exactly when every eigenvalue is at most `1`. -/
theorem SpectralForm.integralOperator (hW : MeasurableSet W)
    (hT : IsKernelOperatorL2 T fun z ↦ K z.1 z.2) :
    T.IsPositive ∧ T.nuclearENorm = ∑' k, ENNReal.ofReal (F.eigenvalue k) ∧
      ∫⁻ x in W, ENNReal.ofReal (K x x).re ∂μ = ∑' k, ENNReal.ofReal (F.eigenvalue k) ∧
      (spectrum ℂ T ⊆ Set.Icc 0 1 ↔ ∀ k, F.eigenvalue k ≤ 1) :=
  ⟨F.isPositive hW hT, F.nuclearENorm_eq_tsum hW hT, F.lintegral_re_apply_self hW,
    F.spectrum_complex_subset_Icc_iff hW hT⟩

end Complex

end TauCeti
