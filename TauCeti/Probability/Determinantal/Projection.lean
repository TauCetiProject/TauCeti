/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.FiniteRank
public import TauCeti.Probability.Determinantal.PointProcess
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Projection kernels

Functions `φ k`, `k ∈ I`, are orthonormal on `I` (`TauCeti.IsOrthonormalOn φ I μ`) when they are
measurable and orthonormal in `L²(μ)`; nothing is asked of `φ k` for `k ∉ I`. For a finite set
`J` of indices, `TauCeti.projectionKernel φ J x y = ∑_{k ∈ J} φ k x * conj (φ k y)` is the
finite-rank kernel of the family `φ k`, `k ∈ J`; for an orthonormal family it is the kernel of the
orthogonal projection onto its span.

**A determinantal point process with a projection kernel of rank `n` has exactly `n` points**
almost surely (`TauCeti.IsDeterminantal.count_univ_projectionKernel`; J. B. Hough,
M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and Determinantal
Point Processes*, AMS University Lecture Series 51 (2009), Lemma 4.4.1, p. 63). The proof:

* the kernel matrices of order `n + 1` factor through the `n` functions, so their determinants
  vanish, and the factorial moment `𝔼 N(B)^{(n+1)}` of every bounded window `B` is `0`; hence
  `N(B) ≤ n` almost surely, and `N(S) ≤ n` along a compact exhaustion of `S`;
* the expected number of points is `∫ K(x, x) dμ = ∑_{k ∈ J} ∫ |φ k|² dμ = n`;

so the nonnegative variable `n - N(S)` has mean `0` and vanishes almost surely.

## Main definitions

* `TauCeti.IsOrthonormalOn φ I μ`: the `φ k`, `k ∈ I`, are measurable and orthonormal in `L²(μ)`.
* `TauCeti.projectionKernel φ J`: the kernel `∑_{k ∈ J} φ k x * conj (φ k y)`.

## Main results

* `TauCeti.det_submatrix_projectionKernel_eq_zero`: kernel determinants of order larger than `J`
  vanish.
* `TauCeti.lintegral_ofReal_re_projectionKernel_self`: `∫ K(x, x) dμ = card J`.
* `TauCeti.IsDeterminantal.ae_count_le_card_projectionKernel`: `N(B) ≤ card J` a.s.
* `TauCeti.IsDeterminantal.count_univ_projectionKernel`: `N(S) = card J` a.s.
-/

public section

noncomputable section

open MeasureTheory Matrix Set ComplexConjugate
open scoped ENNReal

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜]

/-- The projection kernel `∑_{k ∈ J} φₖ(x) conj φₖ(y)` onto the span of `φₖ`, `k ∈ J`: the
finite-rank kernel of the family `φ k`, `k ∈ J`. -/
def projectionKernel (φ : ℕ → S → 𝕜) (J : Finset ℕ) : S → S → 𝕜 :=
  finiteRankKernel fun k : J ↦ φ k

/-- The projection kernel is `∑_{k ∈ J} φₖ(x) conj φₖ(y)`. -/
theorem projectionKernel_apply (φ : ℕ → S → 𝕜) (J : Finset ℕ) (x y : S) :
    projectionKernel φ J x y = ∑ k ∈ J, φ k x * conj (φ k y) := by
  rw [projectionKernel, finiteRankKernel_def]
  exact J.sum_coe_sort fun k ↦ φ k x * conj (φ k y)

/-- The real diagonal of the projection kernel is `∑_{k ∈ J} ‖φₖ(x)‖²`. -/
theorem re_projectionKernel_self (φ : ℕ → S → 𝕜) (J : Finset ℕ) (x : S) :
    RCLike.re (projectionKernel φ J x x) = ∑ k ∈ J, ‖φ k x‖ ^ 2 := by
  rw [projectionKernel, re_finiteRankKernel_self]
  exact J.sum_coe_sort fun k ↦ ‖φ k x‖ ^ 2

/-- The kernel determinants of a projection kernel of rank `card J` at more than `card J` points
vanish: the kernel matrix factors through the `card J` functions. -/
theorem det_submatrix_projectionKernel_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ℕ → S → 𝕜) {J : Finset ℕ} (hJ : J.card < Fintype.card ι) (x : ι → S) :
    ((of (projectionKernel φ J)).submatrix x x).det = 0 := by
  have hM : (of (projectionKernel φ J)).submatrix x x =
      of fun i j ↦ finiteRankKernel (fun k : J ↦ φ k) (x i) (x j) := by
    ext i j
    simp [projectionKernel]
  rw [hM, matrix_finiteRankKernel_eq_mul_conjTranspose]
  exact det_mul_eq_zero_of_card_lt _ _ (by rwa [Fintype.card_coe])

variable [MeasurableSpace Ω] [MeasurableSpace S]

/-- The functions `φ k`, `k ∈ I`, are measurable and orthonormal in `L²(μ)`; nothing is asked of
`φ k` for `k ∉ I`. -/
def IsOrthonormalOn (φ : ℕ → S → 𝕜) (I : Set ℕ) (μ : Measure S) : Prop :=
  (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
    ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0

/-- The defining properties of an orthonormal family. -/
theorem isOrthonormalOn_iff {φ : ℕ → S → 𝕜} {I : Set ℕ} {μ : Measure S} :
    IsOrthonormalOn φ I μ ↔ (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0 :=
  Iff.rfl

/-- Each function of an orthonormal family has `∫ ‖φ k‖² dμ = 1`. -/
theorem IsOrthonormalOn.lintegral_enorm_sq {φ : ℕ → S → 𝕜} {I : Set ℕ} {μ : Measure S}
    (hφ : IsOrthonormalOn φ I μ) {k : ℕ} (hk : k ∈ I) :
    ∫⁻ x, ‖φ k x‖ₑ ^ 2 ∂μ = 1 := by
  have h1 : ∫ x, ‖φ k x‖ ^ 2 ∂μ = 1 := by
    have := hφ.2.2 k hk k hk
    simp only [RCLike.conj_mul, ↓reduceIte, ← RCLike.ofReal_pow, integral_ofReal] at this
    exact_mod_cast this
  have hint : Integrable (fun x ↦ ‖φ k x‖ ^ 2) μ := (hφ.2.1 k hk).integrable_norm_pow two_ne_zero
  rw [← ENNReal.ofReal_one, ← h1, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ by positivity)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For an orthonormal family, `∫ K(x, x) dμ = card J`. -/
theorem lintegral_ofReal_re_projectionKernel_self {φ : ℕ → S → 𝕜} {J : Finset ℕ}
    {μ : Measure S} (hφ : IsOrthonormalOn φ J μ) :
    ∫⁻ x, ENNReal.ofReal (RCLike.re (projectionKernel φ J x x)) ∂μ = J.card := by
  have hx (x : S) : ENNReal.ofReal (RCLike.re (projectionKernel φ J x x)) =
      ∑ k ∈ J, ‖φ k x‖ₑ ^ 2 := by
    rw [re_projectionKernel_self, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hx]
  rw [lintegral_finsetSum' _ fun k hk ↦ ((hφ.1 k hk).eNorm.pow_const 2).aemeasurable]
  rw [Finset.sum_congr rfl fun k hk ↦ hφ.lintegral_enorm_sq (Finset.mem_coe.2 hk)]
  simp

namespace IsDeterminantal

variable [TopologicalSpace S] {P : Measure Ω} {N : Ω → PointMeasure S} {φ : ℕ → S → 𝕜}
  {J : Finset ℕ} {μ : Measure S}

/-- A determinantal point process with a projection kernel of rank `card J` has at most `card J`
points in each bounded window: its factorial moment of order `card J + 1` vanishes. -/
theorem ae_count_le_card_projectionKernel
    (h : IsDeterminantal P N (projectionKernel φ J) μ) {B : Set S} (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∀ᵐ ω ∂P, (N ω).count B ≤ J.card := by
  have h0 := h.lintegral_factorialCountMoment (fun _ : Fin 1 ↦ B) (fun _ : Fin (J.card + 1) ↦ 0)
    (fun _ ↦ hB) (fun _ ↦ hBc) Subsingleton.pairwise
  simp only [PointMeasure.factorialCountMoment_const, Fintype.card_fin,
    det_submatrix_projectionKernel_eq_zero φ
      (by simp : J.card < Fintype.card (Fin (J.card + 1))),
    map_zero, ENNReal.ofReal_zero, lintegral_zero] at h0
  have hmeas : Measurable fun ω ↦ (((N ω).count B).toNat.descFactorial (J.card + 1) : ℝ≥0∞) :=
    (measurable_of_countable fun e : ℕ∞ ↦ (e.toNat.descFactorial (J.card + 1) : ℝ≥0∞)).comp
      ((PointMeasure.measurable_count hB).comp h.measurable)
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 h0] with ω hω
  rw [Pi.zero_apply, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt] at hω
  rw [← ENat.natCast_toNat ((N ω).count_lt_top hBc).ne]
  exact_mod_cast Nat.lt_succ_iff.1 hω

/-- **A rank-`n` projection process has exactly `n` points** (Hough–Krishnapur–Peres–Virág,
Lemma 4.4.1): for `φ k`, `k ∈ J`, orthonormal, a determinantal point process with kernel
`projectionKernel φ J` has `card J` points almost surely. -/
theorem count_univ_projectionKernel [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [SigmaFinite μ] (hφ : IsOrthonormalOn φ J μ)
    (h : IsDeterminantal P N (projectionKernel φ J) μ) :
    ∀ᵐ ω ∂P, (N ω).count univ = J.card := by
  have := h.isProbabilityMeasure
  have hB (m : ℕ) : MeasurableSet (closure (compactCovering S m)) :=
    isClosed_closure.measurableSet
  have hBc (m : ℕ) : IsCompact (closure (closure (compactCovering S m))) := by
    rw [closure_closure]
    exact (isCompact_compactCovering S m).closure
  -- Along the exhaustion by bounded windows, `N(S) ≤ card J` almost surely.
  have hle : ∀ᵐ ω ∂P, ((N ω).count univ : ℝ≥0∞) ≤ J.card := by
    filter_upwards [ae_all_iff.2 fun m ↦ h.ae_count_le_card_projectionKernel (hB m) (hBc m)]
      with ω hω
    rw [PointMeasure.coe_count, ← iUnion_closure_compactCovering S,
      Monotone.measure_iUnion fun m m' hm ↦ closure_mono (compactCovering_subset S hm)]
    refine iSup_le fun m ↦ ?_
    rw [← PointMeasure.coe_count]
    exact_mod_cast hω m
  -- The mean number of points is `∫ K(x, x) dμ = card J`.
  have hmean : ∫⁻ ω, ((N ω).count univ : ℝ≥0∞) ∂P = J.card := by
    have hi := congrArg (fun m : Measure S ↦ m univ) h.intensity_eq_withDensity
    rw [Measure.intensity_apply (N := fun ω ↦ (N ω : Measure S))
        (PointMeasure.measurable_toMeasure.comp h.measurable).aemeasurable MeasurableSet.univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_ofReal_re_projectionKernel_self hφ] at hi
    simpa only [PointMeasure.coe_count] using hi
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hle (hmean ▸ ENNReal.natCast_ne_top _)
    aemeasurable_const (by rw [hmean, lintegral_const, measure_univ, mul_one])] with ω hω
  exact_mod_cast hω

end IsDeterminantal

end TauCeti
