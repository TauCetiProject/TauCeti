/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.SpectralSchur
import TauCeti.Analysis.Calculus.IteratedFDeriv.Indicator
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval

/-!
# Triangular truncation on Schatten classes

Let `Pᵢ` be pairwise orthogonal projections on a Hilbert space `H` with real labels `aᵢ`, and `Qⱼ`
pairwise orthogonal projections on a Hilbert space `K` with real labels `bⱼ`. The *strict*
triangular truncation of an operator `A : K → H` keeps the blocks `Pᵢ A Qⱼ` with `bⱼ < aᵢ`, and
the *weak* triangular truncation keeps those with `bⱼ ≤ aᵢ`. For the spectral projections of a
self-adjoint operator with discrete spectrum, taken on both sides with its eigenvalues as labels,
these are the classical triangular truncations along its spectral resolution.

If the Hilbert transform, the Fourier multiplier with symbol `-i sign ξ`, has bound `C` on the
Bochner space `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`, then on `S_p(K, H)`

* the strict truncation has norm at most `1 + C`
  (`TauCeti.FourierMultiplierBound.schattenGauge_sum_sum_ite_lt_comp_comp_le`);
* the weak truncation has norm at most `2 + C`
  (`TauCeti.FourierMultiplierBound.schattenGauge_sum_sum_ite_le_comp_comp_le`).

For families indexed by arbitrary types and `‖A‖_p < ∞`, the finite partial sums of both
truncations converge in `‖·‖_p` as the two finite sets of indices increase independently, and the
limits obey the same bounds, by
`exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_lt_comp_comp_sub` and
`exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_le_comp_comp_sub` in the namespace
`TauCeti.FourierMultiplierBound`.

The strict truncation is the spectral Schur multiplier of the Riesz projection onto positive
frequencies, with symbol `1_{(0,∞)}`. This symbol is continuous off zero, and the Hilbert bound
gives it the multiplier bound `(1 + C) / 2`, so spectral transference with the factor two for the
deleted blocks with equal labels bounds the strict truncation. The weak truncation is the
compression of `A` minus the strict truncation with the opposite order, which is the strict
truncation for the negated labels.

At `p = ∞` no such bound is uniform in the dimension: triangular truncation is not uniformly
bounded on the operators on `ℓ²_n`
(`TauCeti.exists_norm_le_pi_and_log_sub_one_le_norm_triangularTruncation`).

## References

* I. C. Gohberg, M. G. Krein, *Theory and Applications of Volterra Operators in Hilbert Space*,
  Translations of Mathematical Monographs 24, AMS, 1970 (Macaev's theorem on triangular
  truncation in `S_p`).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 5.4.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal Function NNReal StarRing Topology

namespace TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : ι → H →L[ℂ] H} {Q : κ → K →L[ℂ] K}

/-- Off-diagonal blocks weighted by the indicator of the positive half-line at the label
difference are the blocks of the strict upper triangle. -/
private theorem ite_ne_indicator_Ioi_smul_eq_ite_lt {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (x y : ℝ) (B : M) :
    (if x ≠ y then (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) (x - y) • B else 0) =
      if y < x then B else 0 := by
  rcases lt_trichotomy y x with h | rfl | h
  · simp [h.ne', h, sub_pos.2 h]
  · simp
  · simp [h.ne, not_lt.2 h.le]

omit [CompleteSpace H] [CompleteSpace K] in
/-- The weak upper triangle of a two-sided compression is the compression minus the strict
upper triangle for the negated labels. -/
private theorem sum_sum_ite_le_comp_comp_eq (s : Finset ι) (t : Finset κ) (a : ι → ℝ)
    (b : κ → ℝ) (A : K →L[ℂ] H) :
    (∑ i ∈ s, ∑ j ∈ t, if b j ≤ a i then P i ∘L A ∘L Q j else 0) =
      (∑ i ∈ s, P i) ∘L A ∘L (∑ j ∈ t, Q j) -
        ∑ i ∈ s, ∑ j ∈ t, if -b j < -a i then P i ∘L A ∘L Q j else 0 := by
  rw [finsetSum_comp, ← Finset.sum_sub_distrib]
  simp only [comp_finsetSum, ← Finset.sum_sub_distrib, neg_lt_neg_iff]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : b j ≤ a i
  · simp [hij, not_lt.2 hij]
  · simp [hij, not_le.1 hij]

/-- The factor two of spectral transference turns the half-line bound `(1 + C) / 2` into
`1 + C`. -/
private theorem two_mul_coe_add_div_two (C : ℝ≥0) :
    (2 : ℝ≥0∞) * ((1 + C) / 2 : ℝ≥0) = 1 + C := by
  rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_div_cancel₀ _ two_ne_zero, ENNReal.coe_add,
    ENNReal.coe_one]

section Finite

variable {s : Finset ι} {t : Finset κ}
  (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
  (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
include hP hPo hQ hQo

/-- **Strict triangular truncation.** If the Hilbert transform has a Fourier multiplier bound `C`
on `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`, then for pairwise orthogonal projections `Pᵢ` and `Qⱼ` with
real labels `aᵢ` and `bⱼ`, and every `A ∈ S_p(K, H)`,
`‖∑_{bⱼ < aᵢ} Pᵢ A Qⱼ‖_p ≤ (1 + C) ‖A‖_p`. -/
theorem FourierMultiplierBound.schattenGauge_sum_sum_ite_lt_comp_comp_le {q : ℝ≥0∞} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (a : ι → ℝ) (b : κ → ℝ) {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if b j < a i then P i ∘L A ∘L Q j else 0) ≤
      (1 + C) * schattenGauge p A := by
  have hT := (h.indicator_Ioi_of_hilbert hq).schattenGauge_sum_sum_ite_ne_smul_comp_comp_le
    hP hPo hQ hQo hq (contDiffOn_indicator_Ioi (1 : ℂ) (n := 0)).continuousOn a b hA
  simp only [ite_ne_indicator_Ioi_smul_eq_ite_lt] at hT
  rwa [two_mul_coe_add_div_two] at hT

/-- **Weak triangular truncation.** If the Hilbert transform has a Fourier multiplier bound `C`
on `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`, then for pairwise orthogonal projections `Pᵢ` and `Qⱼ` with
real labels `aᵢ` and `bⱼ`, and every `A ∈ S_p(K, H)`,
`‖∑_{bⱼ ≤ aᵢ} Pᵢ A Qⱼ‖_p ≤ (2 + C) ‖A‖_p`. -/
theorem FourierMultiplierBound.schattenGauge_sum_sum_ite_le_comp_comp_le {q : ℝ≥0∞} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (a : ι → ℝ) (b : κ → ℝ) {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if b j ≤ a i then P i ∘L A ∘L Q j else 0) ≤
      (2 + C) * schattenGauge p A := by
  -- The weak truncation is the compression minus the strict truncation for the negated labels.
  rw [sum_sum_ite_le_comp_comp_eq, sub_eq_add_neg,
    show (2 : ℝ≥0∞) + C = 1 + (1 + C) by ring, add_mul, one_mul]
  refine (schattenGauge_add_le p _ _).trans (add_le_add ?_ ?_)
  · rw [finsetSum_comp]
    simpa only [comp_finsetSum] using schattenGauge_sum_sum_comp_comp_le p hP hPo hQ hQo A
  · rw [← schattenOperatorGauge_apply, OperatorGauge.map_neg, schattenOperatorGauge_apply]
    exact h.schattenGauge_sum_sum_ite_lt_comp_comp_le hP hPo hQ hQo hq (fun i ↦ -a i)
      (fun j ↦ -b j) hA

end Finite

namespace FourierMultiplierBound

variable (hP : ∀ i, IsStarProjection (P i)) (hPo : Pairwise ((· ⋆⟂ ·) on P))
  (hQ : ∀ j, IsStarProjection (Q j)) (hQo : Pairwise ((· ⋆⟂ ·) on Q))
include hP hPo hQ hQo

/-- **Strict triangular truncation of infinite families.** If the Hilbert transform has a Fourier
multiplier bound `C` on `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`, let `Pᵢ` and `Qⱼ` be pairwise orthogonal
projections, indexed by arbitrary types, with real labels `aᵢ` and `bⱼ`, and let `‖A‖_p < ∞`.
Then the finite partial sums of `∑_{bⱼ < aᵢ} Pᵢ A Qⱼ` converge in `‖·‖_p` as the two finite sets
of indices increase independently, to an operator `B` with `‖B‖_p ≤ (1 + C) ‖A‖_p`. -/
theorem exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_lt_comp_comp_sub
    {q : ℝ≥0∞} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (a : ι → ℝ) (b : κ → ℝ) {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    ∃ B : K →L[ℂ] H, schattenGauge p B ≤ (1 + C) * schattenGauge p A ∧
      Tendsto (fun st : Finset ι × Finset κ ↦ schattenGauge p
        ((∑ i ∈ st.1, ∑ j ∈ st.2, if b j < a i then P i ∘L A ∘L Q j else 0) - B))
        atTop (𝓝 0) := by
  have hpos := h.indicator_Ioi_of_hilbert hq
  obtain ⟨B, hB, hlim⟩ :=
    hpos.exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_ne_smul_comp_comp_sub
      hq (contDiffOn_indicator_Ioi (1 : ℂ) (n := 0)).continuousOn hP hPo hQ hQo a b hA
  exact ⟨B, hB.trans_eq (by rw [two_mul_coe_add_div_two]),
    by simpa only [ite_ne_indicator_Ioi_smul_eq_ite_lt] using hlim⟩

/-- **Weak triangular truncation of infinite families.** If the Hilbert transform has a Fourier
multiplier bound `C` on `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`, let `Pᵢ` and `Qⱼ` be pairwise orthogonal
projections, indexed by arbitrary types, with real labels `aᵢ` and `bⱼ`, and let `‖A‖_p < ∞`.
Then the finite partial sums of `∑_{bⱼ ≤ aᵢ} Pᵢ A Qⱼ` converge in `‖·‖_p` as the two finite sets
of indices increase independently, to an operator `B` with `‖B‖_p ≤ (2 + C) ‖A‖_p`. -/
theorem exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_le_comp_comp_sub
    {q : ℝ≥0∞} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (a : ι → ℝ) (b : κ → ℝ) {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    ∃ B : K →L[ℂ] H, schattenGauge p B ≤ (2 + C) * schattenGauge p A ∧
      Tendsto (fun st : Finset ι × Finset κ ↦ schattenGauge p
        ((∑ i ∈ st.1, ∑ j ∈ st.2, if b j ≤ a i then P i ∘L A ∘L Q j else 0) - B))
        atTop (𝓝 0) := by
  -- The limit of the compressions minus the strict truncation for the negated labels.
  obtain ⟨B₀, hB₀, hlim₀⟩ :=
    exists_schattenGauge_le_and_tendsto_schattenGauge_sum_comp_comp_sum_sub p hP hPo hQ hQo hA
  obtain ⟨B₁, hB₁, hlim₁⟩ :=
    h.exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_lt_comp_comp_sub hP hPo hQ hQo
      hq (fun i ↦ -a i) (fun j ↦ -b j) hA
  refine ⟨B₀ - B₁, ?_, ?_⟩
  · rw [sub_eq_add_neg, show (2 : ℝ≥0∞) + C = 1 + (1 + C) by ring, add_mul, one_mul]
    refine (schattenGauge_add_le p _ _).trans (add_le_add hB₀ ?_)
    rwa [← schattenOperatorGauge_apply, OperatorGauge.map_neg, schattenOperatorGauge_apply]
  · have hsub (st : Finset ι × Finset κ) :
        (∑ i ∈ st.1, ∑ j ∈ st.2, if b j ≤ a i then P i ∘L A ∘L Q j else 0) - (B₀ - B₁) =
          ((∑ i ∈ st.1, P i) ∘L A ∘L (∑ j ∈ st.2, Q j) - B₀) -
            ((∑ i ∈ st.1, ∑ j ∈ st.2, if -b j < -a i then P i ∘L A ∘L Q j else 0) - B₁) := by
      rw [sum_sum_ite_le_comp_comp_eq]
      abel
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hlim₀.add hlim₁) (fun _ ↦ zero_le) fun st ↦ ?_
    rw [hsub, sub_eq_add_neg]
    refine (schattenGauge_add_le p _ _).trans (add_le_add le_rfl ?_)
    rw [← schattenOperatorGauge_apply, OperatorGauge.map_neg, schattenOperatorGauge_apply]

end FourierMultiplierBound

end TauCeti
