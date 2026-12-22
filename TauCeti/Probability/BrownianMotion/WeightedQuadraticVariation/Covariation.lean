/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Limit
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Adapted weighted covariation sums of vector Brownian motion

Let `B` be a coordinate vector pre-Brownian motion relative to a filtration `ℱ`
(`TauCeti.Probability.IsFilteredPreBrownianVector`) with finitely many coordinates, and write
`⟨u, B⟩ = ∑ i, u i * B i` for `u : ι → ℝ`. Along deterministic grids `(tₘ)` with vanishing mesh,
the weighted cross-increment sums

`∑ₘ H(tₘ) (⟨u, B⟩(tₘ₊₁) - ⟨u, B⟩(tₘ)) (⟨v, B⟩(tₘ₊₁) - ⟨v, B⟩(tₘ))`

converge in probability to `(∑ i, u i * v i) ∫ H`, for every adapted weight `H` with almost surely
continuous paths and uniformly bounded second moments
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_sum_mul`).
For the coordinates themselves, of any family of coordinates, finite or not, this reads: the
weighted sums of `ΔBᵢ ΔBⱼ` converge to `∫ H` if `i = j` and to `0` otherwise
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub`).
The centered sums, with `(∑ i, u i * v i) (tₘ₊₁ - tₘ)` subtracted from each product of
increments, vanish in probability for heights measurable at the left endpoint with uniformly
bounded second moments, along grids of bounded total length, with no path regularity of the weights
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_sub_sum_mul`
and `TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_sub`).

These are the second-order terms of the partition proof of Itô's formula for a function of
several Brownian coordinates: the mixed second derivatives meet the products `ΔBᵢ ΔBⱼ`, whose
weighted sums vanish off the diagonal.

The proof is by polarization. For `w ≠ 0` the process `⟨w, B⟩` is `‖w‖` times a pre-Brownian
motion relative to `ℱ`
(`TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownianReal_sum_mul`), so the
scalar limits `TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_mul_sq_sub_sub`
and `TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_mul_sq_sub` apply to
`⟨u + v, B⟩` and `⟨u - v, B⟩`, and the product of increments is a quarter of the difference of
their squares.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open Finset hiding Iic mem_Iic
open scoped Topology NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianVector

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  {κ : Type*} {l : Filter κ} {n : κ → ℕ} {t : κ → ℕ → ℝ≥0} {δ : κ → ℝ}

section Combination

variable [Fintype ι]

/-- For `w ≠ 0`, the squared increment of `⟨w, B⟩` is `∑ i, w i ^ 2` times the squared increment
of the normalized combination `⟨‖w‖⁻¹ w, B⟩`. -/
private theorem sum_mul_sub_sq_eq (w : ι → ℝ) (hw : 0 < ∑ i, w i ^ 2) (r r' : ℝ≥0) (ω : Ω) :
    (∑ i, w i * B i r' ω - ∑ i, w i * B i r ω) ^ 2 = (∑ i, w i ^ 2) *
      (∑ i, (√(∑ j, w j ^ 2))⁻¹ * w i * B i r' ω -
        ∑ i, (√(∑ j, w j ^ 2))⁻¹ * w i * B i r ω) ^ 2 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_sub, mul_pow, inv_pow, Real.sq_sqrt hw.le]
  field_simp

/-- The normalized combination `⟨‖w‖⁻¹ w, B⟩` has coefficients of unit Euclidean norm. -/
private theorem sum_inv_sqrt_mul_sq (w : ι → ℝ) (hw : 0 < ∑ i, w i ^ 2) :
    ∑ i, ((√(∑ j, w j ^ 2))⁻¹ * w i) ^ 2 = 1 := by
  simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hw.le]
  exact inv_mul_cancel₀ hw.ne'

/-- Centered weighted quadratic sums of `⟨w, B⟩`, the diagonal case `u = v` of
`tendstoInMeasure_sum_mul_sub_mul_sub_sub_sum_mul`. -/
private theorem tendstoInMeasure_sum_mul_sq_sub_sub_sum_mul (hB : IsFilteredPreBrownianVector ℱ B P)
    (w : ι → ℝ) (ht : ∀ k, MonotoneOn (t k) (Iic (n k))) {H : κ → ℕ → Ω → ℝ}
    (hH : ∀ k m, m < n k → Measurable[ℱ (t k m)] (H k m))
    (hHi : ∀ k m, m < n k → MemLp (H k m) 2 P) {M L : ℝ}
    (hM : ∀ k m, m < n k → (∫ ω, H k m ω ^ 2 ∂P) ≤ M)
    (hL : ∀ k, (t k (n k) : ℝ) - t k 0 ≤ L)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H k m ω *
      ((∑ i, w i * B i (t k (m + 1)) ω - ∑ i, w i * B i (t k m) ω) ^ 2 -
        (∑ i, w i ^ 2) * ((t k (m + 1) : ℝ) - t k m))) l (fun _ ↦ 0) := by
  rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)).eq_or_lt' with hw | hw
  · simpa [(Finset.sum_sq_eq_zero_iff _ _).1 hw _ (Finset.mem_univ _), hw] using
      tendstoInMeasure_const (μ := P) (l := l) (fun _ : Ω ↦ (0 : ℝ))
  have h := ((hB.isFilteredPreBrownianReal_sum_mul (sum_inv_sqrt_mul_sq w hw)
    ).tendstoInMeasure_sum_mul_sq_sub_sub ht hH hHi hM hL hmesh hlim).const_smul (∑ i, w i ^ 2)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ smul_zero _) h
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_mul_sub_sq_eq w hw]
  ring

/-- Weighted quadratic sums of `⟨w, B⟩`, the diagonal case `u = v` of
`tendstoInMeasure_sum_mul_sub_mul_sub_sum_mul`. -/
private theorem tendstoInMeasure_sum_mul_sq_sub_sum_mul (hB : IsFilteredPreBrownianVector ℱ B P)
    (w : ι → ℝ) {H : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {M : ℝ}
    (hH : ∀ r ∈ Icc a b, Measurable[ℱ r] (H r))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (H · ω) (Icc a b))
    (hHi : ∀ r ∈ Icc a b, MemLp (H r) 2 P)
    (hM : ∀ r ∈ Icc a b, (∫ ω, H r ω ^ 2 ∂P) ≤ M)
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H (t k m) ω *
      (∑ i, w i * B i (t k (m + 1)) ω - ∑ i, w i * B i (t k m) ω) ^ 2) l
      (fun ω ↦ (∑ i, w i ^ 2) * ∫ r in (a : ℝ)..b, H r.toNNReal ω) := by
  rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)).eq_or_lt' with hw | hw
  · simpa [(Finset.sum_sq_eq_zero_iff _ _).1 hw _ (Finset.mem_univ _), hw] using
      tendstoInMeasure_const (μ := P) (l := l) (fun _ : Ω ↦ (0 : ℝ))
  have h := ((hB.isFilteredPreBrownianReal_sum_mul (sum_inv_sqrt_mul_sq w hw)
    ).tendstoInMeasure_sum_mul_sq_sub hH hcont hHi hM ht ha hb hmesh hlim).const_smul
      (∑ i, w i ^ 2)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ rfl) h
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_mul_sub_sq_eq w hw]
  ring

/-- The increment of `⟨u + v, B⟩` is the sum of the increments of `⟨u, B⟩` and `⟨v, B⟩`. -/
private theorem sum_add_mul_sub (u v : ι → ℝ) (r r' : ℝ≥0) (ω : Ω) :
    ∑ i, (u + v) i * B i r' ω - ∑ i, (u + v) i * B i r ω =
      (∑ i, u i * B i r' ω - ∑ i, u i * B i r ω) +
        (∑ i, v i * B i r' ω - ∑ i, v i * B i r ω) := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The increment of `⟨u - v, B⟩` is the difference of the increments of `⟨u, B⟩` and
`⟨v, B⟩`. -/
private theorem sum_sub_mul_sub (u v : ι → ℝ) (r r' : ℝ≥0) (ω : Ω) :
    ∑ i, (u - v) i * B i r' ω - ∑ i, (u - v) i * B i r ω =
      (∑ i, u i * B i r' ω - ∑ i, u i * B i r ω) -
        (∑ i, v i * B i r' ω - ∑ i, v i * B i r ω) := by
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Polarization of the Euclidean inner product of coefficient vectors. -/
private theorem sum_add_sq_sub_sum_sub_sq (u v : ι → ℝ) :
    ∑ i, (u + v) i ^ 2 - ∑ i, (u - v) i ^ 2 = 4 * ∑ i, u i * v i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- **Centered weighted covariation of Brownian combinations.** For a finite vector pre-Brownian
motion `B` relative to `ℱ` and coefficient vectors `u`, `v`, the sums
`∑ₘ Hₘ ((⟨u, B⟩(tₘ₊₁) - ⟨u, B⟩(tₘ)) (⟨v, B⟩(tₘ₊₁) - ⟨v, B⟩(tₘ)) - (∑ i, u i * v i) (tₘ₊₁ - tₘ))`
vanish in probability along vanishing-mesh deterministic grids with uniformly bounded elapsed
times, for heights `Hₘ` measurable at the left endpoint `tₘ` with uniformly bounded second
moments. No sample-path regularity of the heights is required. -/
theorem tendstoInMeasure_sum_mul_sub_mul_sub_sub_sum_mul
    (hB : IsFilteredPreBrownianVector ℱ B P) (u v : ι → ℝ)
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k))) {H : κ → ℕ → Ω → ℝ}
    (hH : ∀ k m, m < n k → Measurable[ℱ (t k m)] (H k m))
    (hHi : ∀ k m, m < n k → MemLp (H k m) 2 P) {M L : ℝ}
    (hM : ∀ k m, m < n k → (∫ ω, H k m ω ^ 2 ∂P) ≤ M)
    (hL : ∀ k, (t k (n k) : ℝ) - t k 0 ≤ L)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H k m ω *
      ((∑ i, u i * B i (t k (m + 1)) ω - ∑ i, u i * B i (t k m) ω) *
        (∑ i, v i * B i (t k (m + 1)) ω - ∑ i, v i * B i (t k m) ω) -
        (∑ i, u i * v i) * ((t k (m + 1) : ℝ) - t k m))) l (fun _ ↦ 0) := by
  have h := ((hB.tendstoInMeasure_sum_mul_sq_sub_sub_sum_mul (u + v) ht hH hHi hM hL hmesh
    hlim).sub (hB.tendstoInMeasure_sum_mul_sq_sub_sub_sum_mul (u - v) ht hH hHi hM hL hmesh
      hlim)).const_smul (1 / 4 : ℝ)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun _ ↦ by simp) h
  rw [smul_eq_mul, ← Finset.sum_sub_distrib (s := range (n k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_add_mul_sub, sum_sub_mul_sub]
  linear_combination (-(H k m ω * ((t k (m + 1) : ℝ) - t k m)) / 4) *
    sum_add_sq_sub_sum_sub_sq u v

/-- **Weighted covariation of Brownian combinations.** For a finite vector pre-Brownian motion
`B` relative to `ℱ`, coefficient vectors `u`, `v`, and an adapted weight `H` with almost surely
continuous paths and uniformly bounded second moments on `[a, b]`, the left-weighted sums
`∑ₘ H(tₘ) (⟨u, B⟩(tₘ₊₁) - ⟨u, B⟩(tₘ)) (⟨v, B⟩(tₘ₊₁) - ⟨v, B⟩(tₘ))` converge in probability to
`(∑ i, u i * v i) ∫ₐᵇ H` along vanishing-mesh deterministic grids from `a` to `b`. -/
theorem tendstoInMeasure_sum_mul_sub_mul_sub_sum_mul (hB : IsFilteredPreBrownianVector ℱ B P)
    (u v : ι → ℝ) {H : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {M : ℝ}
    (hH : ∀ r ∈ Icc a b, Measurable[ℱ r] (H r))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (H · ω) (Icc a b))
    (hHi : ∀ r ∈ Icc a b, MemLp (H r) 2 P)
    (hM : ∀ r ∈ Icc a b, (∫ ω, H r ω ^ 2 ∂P) ≤ M)
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H (t k m) ω *
      ((∑ i, u i * B i (t k (m + 1)) ω - ∑ i, u i * B i (t k m) ω) *
        (∑ i, v i * B i (t k (m + 1)) ω - ∑ i, v i * B i (t k m) ω))) l
      (fun ω ↦ (∑ i, u i * v i) * ∫ r in (a : ℝ)..b, H r.toNNReal ω) := by
  have h := ((hB.tendstoInMeasure_sum_mul_sq_sub_sum_mul (u + v) hH hcont hHi hM ht ha hb hmesh
    hlim).sub (hB.tendstoInMeasure_sum_mul_sq_sub_sum_mul (u - v) hH hcont hHi hM ht ha hb
      hmesh hlim)).const_smul (1 / 4 : ℝ)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_) h
  · rw [smul_eq_mul, ← Finset.sum_sub_distrib (s := range (n k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sum_add_mul_sub, sum_sub_mul_sub]
    ring
  · simp only [smul_eq_mul]
    linear_combination (1 / 4 * ∫ r in (a : ℝ)..b, H r.toNNReal ω) *
      sum_add_sq_sub_sum_sub_sq u v

/-- The combination with a standard basis vector of coefficients is a coordinate. -/
private theorem sum_single_mul [DecidableEq ι] (i : ι) (r : ℝ≥0) (ω : Ω) :
    ∑ p, (Pi.single i 1 : ι → ℝ) p * B p r ω = B i r ω := by
  simp [Pi.single_apply]

/-- Standard basis vectors of coefficients are orthonormal. -/
private theorem sum_single_mul_single [DecidableEq ι] (i j : ι) :
    ∑ p, (Pi.single i 1 : ι → ℝ) p * (Pi.single j 1 : ι → ℝ) p = if i = j then 1 else 0 := by
  simp [Pi.single_apply, eq_comm]

end Combination

variable [DecidableEq ι]

/-- **Centered weighted covariation of Brownian coordinates.** For a vector pre-Brownian motion
`B` relative to `ℱ`, with any index type, the sums
`∑ₘ Hₘ ((B i (tₘ₊₁) - B i (tₘ)) (B j (tₘ₊₁) - B j (tₘ)) - δᵢⱼ (tₘ₊₁ - tₘ))` vanish in probability
along vanishing-mesh deterministic grids with uniformly bounded elapsed times, for heights `Hₘ`
measurable at the left endpoint `tₘ` with uniformly bounded second moments. -/
theorem tendstoInMeasure_sum_mul_sub_mul_sub_sub (hB : IsFilteredPreBrownianVector ℱ B P)
    (i j : ι) (ht : ∀ k, MonotoneOn (t k) (Iic (n k))) {H : κ → ℕ → Ω → ℝ}
    (hH : ∀ k m, m < n k → Measurable[ℱ (t k m)] (H k m))
    (hHi : ∀ k m, m < n k → MemLp (H k m) 2 P) {M L : ℝ}
    (hM : ∀ k m, m < n k → (∫ ω, H k m ω ^ 2 ∂P) ≤ M)
    (hL : ∀ k, (t k (n k) : ℝ) - t k 0 ≤ L)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H k m ω *
      ((B i (t k (m + 1)) ω - B i (t k m) ω) * (B j (t k (m + 1)) ω - B j (t k m) ω) -
        if i = j then (t k (m + 1) : ℝ) - t k m else 0)) l (fun _ ↦ 0) := by
  -- Restrict to the coordinates `i` and `j`, and take standard basis vectors as coefficients.
  have h := (hB.precomp (g := ((↑) : ({i, j} : Finset ι) → ι)) Subtype.val_injective
    ).tendstoInMeasure_sum_mul_sub_mul_sub_sub_sum_mul (Pi.single ⟨i, by simp⟩ 1 : _ → ℝ)
      (Pi.single ⟨j, by simp⟩ 1) ht hH hHi hM hL hmesh hlim
  simpa only [sum_single_mul, sum_single_mul_single, Subtype.mk.injEq, ite_mul, one_mul,
    zero_mul] using h

/-- **Weighted covariation of Brownian coordinates.** For a vector pre-Brownian motion `B` relative
to `ℱ`, with any index type, and an adapted weight `H` with almost surely continuous paths and
uniformly bounded second moments on `[a, b]`, the left-weighted sums
`∑ₘ H(tₘ) (B i (tₘ₊₁) - B i (tₘ)) (B j (tₘ₊₁) - B j (tₘ))` converge in probability to `∫ₐᵇ H`
if `i = j` and to `0` if `i ≠ j`, along vanishing-mesh deterministic grids from `a` to `b`. -/
theorem tendstoInMeasure_sum_mul_sub_mul_sub (hB : IsFilteredPreBrownianVector ℱ B P)
    (i j : ι) {H : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {M : ℝ}
    (hH : ∀ r ∈ Icc a b, Measurable[ℱ r] (H r))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (H · ω) (Icc a b))
    (hHi : ∀ r ∈ Icc a b, MemLp (H r) 2 P)
    (hM : ∀ r ∈ Icc a b, (∫ ω, H r ω ^ 2 ∂P) ≤ M)
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H (t k m) ω *
      ((B i (t k (m + 1)) ω - B i (t k m) ω) * (B j (t k (m + 1)) ω - B j (t k m) ω))) l
      (fun ω ↦ if i = j then ∫ r in (a : ℝ)..b, H r.toNNReal ω else 0) := by
  -- Restrict to the coordinates `i` and `j`, and take standard basis vectors as coefficients.
  have h := (hB.precomp (g := ((↑) : ({i, j} : Finset ι) → ι)) Subtype.val_injective
    ).tendstoInMeasure_sum_mul_sub_mul_sub_sum_mul (Pi.single ⟨i, by simp⟩ 1 : _ → ℝ)
      (Pi.single ⟨j, by simp⟩ 1) hH hcont hHi hM ht ha hb hmesh hlim
  simpa only [sum_single_mul, sum_single_mul_single, Subtype.mk.injEq, ite_mul, one_mul,
    zero_mul] using h

end TauCeti.Probability.IsFilteredPreBrownianVector
