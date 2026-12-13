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

* `TauCeti.projectionKernel_eq_finiteRankKernel`: `projectionKernel φ J` is the finite-rank kernel
  `TauCeti.finiteRankKernel` of the family `φ k`, `k ∈ J`.
* `TauCeti.IsOrthonormalOn.mono`: orthonormality passes to smaller index sets.
* `TauCeti.lintegral_ofReal_re_projectionKernel_self`: `∫ K(x, x) dμ = card J`.
* `TauCeti.IsDeterminantal.ae_count_le_card_finiteRankKernel`: for the finite-rank kernel of `n`
  functions, `N(B) ≤ n` a.s.; `TauCeti.IsDeterminantal.ae_count_le_card_projectionKernel`:
  `N(B) ≤ card J` a.s.
* `TauCeti.IsDeterminantal.count_univ_finiteRankKernel`: for `n` unit-norm generators,
  `N(S) = n` almost surely.
* `TauCeti.IsDeterminantal.count_univ_projectionKernel`: `N(S) = card J` a.s.
-/

public section

noncomputable section

open MeasureTheory Matrix Set ComplexConjugate
open scoped ENNReal

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜]

/-- The finite-rank kernel `∑_{k ∈ J} φₖ(x) conj φₖ(y)` of the family `φ k`, `k ∈ J`. When the
`φ k`, `k ∈ J`, are orthonormal it is the kernel of the orthogonal projection onto their span. -/
def projectionKernel (φ : ℕ → S → 𝕜) (J : Finset ℕ) : S → S → 𝕜 :=
  finiteRankKernel fun k : J ↦ φ k

/-- The projection kernel is the finite-rank kernel of the family `φ k`, `k ∈ J`. -/
theorem projectionKernel_eq_finiteRankKernel (φ : ℕ → S → 𝕜) (J : Finset ℕ) :
    projectionKernel φ J = finiteRankKernel fun k : J ↦ φ k := (rfl)

/-- The projection kernel is `∑_{k ∈ J} φₖ(x) conj φₖ(y)`. -/
theorem projectionKernel_apply (φ : ℕ → S → 𝕜) (J : Finset ℕ) (x y : S) :
    projectionKernel φ J x y = ∑ k ∈ J, φ k x * conj (φ k y) := by
  rw [projectionKernel_eq_finiteRankKernel, finiteRankKernel_def]
  exact J.sum_coe_sort fun k ↦ φ k x * conj (φ k y)

/-- The real diagonal of the projection kernel is `∑_{k ∈ J} ‖φₖ(x)‖²`. -/
theorem re_projectionKernel_self (φ : ℕ → S → 𝕜) (J : Finset ℕ) (x : S) :
    RCLike.re (projectionKernel φ J x x) = ∑ k ∈ J, ‖φ k x‖ ^ 2 := by
  rw [projectionKernel_eq_finiteRankKernel, re_finiteRankKernel_self]
  exact J.sum_coe_sort fun k ↦ ‖φ k x‖ ^ 2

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

/-- An orthonormal family stays orthonormal on a smaller index set. -/
theorem IsOrthonormalOn.mono {φ : ℕ → S → 𝕜} {I J : Set ℕ} {μ : Measure S}
    (h : IsOrthonormalOn φ I μ) (hJI : J ⊆ I) : IsOrthonormalOn φ J μ :=
  ⟨fun k hk ↦ h.1 k (hJI hk), fun k hk ↦ h.2.1 k (hJI hk),
    fun i hi j hj ↦ h.2.2 i (hJI hi) j (hJI hj)⟩

/-- For an orthonormal family, `∫ K(x, x) dμ = card J`. -/
theorem lintegral_ofReal_re_projectionKernel_self {φ : ℕ → S → 𝕜} {J : Finset ℕ}
    {μ : Measure S} (hφ : IsOrthonormalOn φ J μ) :
    ∫⁻ x, ENNReal.ofReal (RCLike.re (projectionKernel φ J x x)) ∂μ = J.card := by
  rw [projectionKernel_eq_finiteRankKernel, lintegral_ofReal_re_finiteRankKernel_self
      fun k : J ↦ by simpa [mul_comm] using hφ.2.2 k k.property k k.property,
    Fintype.card_coe]

namespace IsDeterminantal

variable [TopologicalSpace S] {P : Measure Ω} {N : Ω → PointMeasure S} {φ : ℕ → S → 𝕜}
  {J : Finset ℕ} {μ : Measure S}

/-- A determinantal point process whose kernel is the finite-rank kernel of `n` functions has at
most `n` points in each bounded window: its factorial moment of order `n + 1` vanishes. No
orthonormality is needed. -/
theorem ae_count_le_card_finiteRankKernel {ι : Type*} [Fintype ι] {ψ : ι → S → 𝕜}
    (h : IsDeterminantal P N (finiteRankKernel ψ) μ) {B : Set S} (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∀ᵐ ω ∂P, (N ω).count B ≤ Fintype.card ι := by
  set n := Fintype.card ι
  have h0 := h.lintegral_factorialCountMoment (fun _ : Fin 1 ↦ B) (fun _ : Fin (n + 1) ↦ 0)
    (fun _ ↦ hB) (fun _ ↦ hBc) Subsingleton.pairwise
  simp only [PointMeasure.factorialCountMoment_const, Fintype.card_fin,
    det_finiteRankKernel_eq_zero_of_card_lt ψ (by simp : n < Fintype.card (Fin (n + 1))),
    map_zero, ENNReal.ofReal_zero, lintegral_zero] at h0
  have hmeas : Measurable fun ω ↦ (((N ω).count B).toNat.descFactorial (n + 1) : ℝ≥0∞) :=
    (measurable_of_countable fun e : ℕ∞ ↦ (e.toNat.descFactorial (n + 1) : ℝ≥0∞)).comp
      ((PointMeasure.measurable_count hB).comp h.measurable)
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 h0] with ω hω
  rw [Pi.zero_apply, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt] at hω
  rw [← ENat.natCast_toNat ((N ω).count_lt_top hBc).ne]
  exact_mod_cast Nat.lt_succ_iff.1 hω

/-- A determinantal point process with kernel `projectionKernel φ J` (of rank at most `card J`,
for any `φ`) has at most `card J` points in each bounded window. -/
theorem ae_count_le_card_projectionKernel
    (h : IsDeterminantal P N (projectionKernel φ J) μ) {B : Set S} (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∀ᵐ ω ∂P, (N ω).count B ≤ J.card := by
  rw [projectionKernel_eq_finiteRankKernel] at h
  simpa only [Fintype.card_coe] using h.ae_count_le_card_finiteRankKernel hB hBc

/-- A determinantal process with a finite-rank kernel generated by `n` functions of unit
squared integral norm has exactly `n` points almost surely. -/
theorem count_univ_finiteRankKernel [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [SigmaFinite μ] {ι : Type*} [Fintype ι] {ψ : ι → S → 𝕜}
    (hnorm : ∀ i, ∫ x, ψ i x * star (ψ i x) ∂μ = 1)
    (h : IsDeterminantal P N (finiteRankKernel ψ) μ) :
    ∀ᵐ ω ∂P, (N ω).count univ = Fintype.card ι := by
  have := h.isProbabilityMeasure
  have hB (m : ℕ) : MeasurableSet (closure (compactCovering S m)) :=
    isClosed_closure.measurableSet
  have hBc (m : ℕ) : IsCompact (closure (closure (compactCovering S m))) := by
    rw [closure_closure]
    exact (isCompact_compactCovering S m).closure
  -- Along the exhaustion by bounded windows, `N(S) ≤ card ι` almost surely.
  have hle : ∀ᵐ ω ∂P, ((N ω).count univ : ℝ≥0∞) ≤ Fintype.card ι := by
    filter_upwards [ae_all_iff.2 fun m ↦ h.ae_count_le_card_finiteRankKernel (hB m) (hBc m)]
      with ω hω
    rw [PointMeasure.coe_count, ← iUnion_closure_compactCovering S,
      Monotone.measure_iUnion fun m m' hm ↦ closure_mono (compactCovering_subset S hm)]
    refine iSup_le fun m ↦ ?_
    rw [← PointMeasure.coe_count]
    exact_mod_cast hω m
  -- The mean number of points is `∫ K(x, x) dμ = card ι`.
  have hmean : ∫⁻ ω, ((N ω).count univ : ℝ≥0∞) ∂P = Fintype.card ι := by
    have hi := congrArg (fun m : Measure S ↦ m univ) h.intensity_eq_withDensity
    rw [Measure.intensity_apply (N := fun ω ↦ (N ω : Measure S))
        (PointMeasure.measurable_toMeasure.comp h.measurable).aemeasurable MeasurableSet.univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_ofReal_re_finiteRankKernel_self hnorm] at hi
    simpa only [PointMeasure.coe_count] using hi
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hle (hmean ▸ ENNReal.natCast_ne_top _)
    aemeasurable_const (by rw [hmean, lintegral_const, measure_univ, mul_one])] with ω hω
  exact_mod_cast hω

/-- **A rank-`n` projection process has exactly `n` points** (Hough–Krishnapur–Peres–Virág,
Lemma 4.4.1): for `φ k`, `k ∈ J`, orthonormal, a determinantal point process with kernel
`projectionKernel φ J` has `card J` points almost surely. -/
theorem count_univ_projectionKernel [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [SigmaFinite μ] (hφ : IsOrthonormalOn φ J μ)
    (h : IsDeterminantal P N (projectionKernel φ J) μ) :
    ∀ᵐ ω ∂P, (N ω).count univ = J.card := by
  rw [projectionKernel_eq_finiteRankKernel] at h
  simpa only [Fintype.card_coe] using h.count_univ_finiteRankKernel
    (fun k : J ↦ by simpa [mul_comm] using hφ.2.2 k k.property k k.property)

end IsDeterminantal

end TauCeti
