/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Limit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Process.ContinuousAE

/-!
# Adapted weighted covariation sums of vector Brownian motion

Let `W` be a pre-Brownian motion relative to a filtration `ℱ` in a real inner-product space `E`
(`TauCeti.Probability.IsFilteredPreBrownian`). Along deterministic grids `(tₘ)` with vanishing
mesh, the weighted cross-increment sums of two projections

`∑ₘ H(tₘ) ⟪u, W(tₘ₊₁) - W(tₘ)⟫ ⟪v, W(tₘ₊₁) - W(tₘ)⟫`

converge in probability to `⟪u, v⟫ ∫ H`, for every adapted weight `H` with almost surely
continuous paths and uniformly bounded second moments
(`TauCeti.Probability.IsFilteredPreBrownian.tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub`).
The centered sums, with `⟪u, v⟫ (tₘ₊₁ - tₘ)` subtracted from each product of increments, vanish
in probability for heights measurable at the left endpoint with uniformly bounded second moments,
along grids of bounded total length, with no path regularity of the weights
(`TauCeti.Probability.IsFilteredPreBrownian.tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub_sub`).

For a coordinate vector pre-Brownian motion `B` relative to `ℱ`
(`TauCeti.Probability.IsFilteredPreBrownianVector`) with finitely many coordinates, realized in
`EuclideanSpace ℝ ι`, this reads: writing `⟨u, B⟩ = ∑ i, u i * B i` for `u : ι → ℝ`, the weighted
sums of `Δ⟨u, B⟩ Δ⟨v, B⟩` converge to `(∑ i, u i * v i) ∫ H`
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_sum_mul`
and its centered form
`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_sub_sum_mul`).
For the coordinates themselves, of any family of coordinates, finite or not, the weighted sums of
`ΔBᵢ ΔBⱼ` converge to `∫ H` if `i = j` and to `0` otherwise
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub` and
`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_sub`).
For adapted weights with almost surely continuous paths, the coordinate limits need no moment bound
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_of_continuous`).
For a single coordinate this gives the limit of the quadratic sums with weights `g (B tₘ)`, for any
continuous `g`
(`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_comp_mul_sq_sub`).

These are the second-order terms of the partition proof of Itô's formula for a function of
several Brownian coordinates: the mixed second derivatives meet the products `ΔBᵢ ΔBⱼ`, whose
weighted sums vanish off the diagonal.

The proof is by polarization. For `w ≠ 0` the process `⟪w, W⟫` is `‖w‖` times a pre-Brownian
motion relative to `ℱ`
(`TauCeti.Probability.IsFilteredPreBrownian.isFilteredPreBrownianReal_norm_inv_mul_inner`), so
the scalar limits
`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_mul_sq_sub_sub` and
`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_mul_sq_sub` apply to
`⟪u + v, W⟫` and `⟪u - v, W⟫`, and the product of increments is a quarter of the difference of
their squares.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open Finset hiding Iic mem_Iic
open scoped Topology NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ : Type*} {l : Filter κ} {n : κ → ℕ} {t : κ → ℕ → ℝ≥0} {δ : κ → ℝ}

namespace IsFilteredPreBrownian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {W : ℝ≥0 → Ω → E}

/-- Centered weighted quadratic sums of `⟪w, W⟫`, the diagonal case `u = v` of
`tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub_sub`. -/
private theorem tendstoInMeasure_sum_mul_inner_sub_sq_sub (hW : IsFilteredPreBrownian ℱ W P)
    (w : E) (ht : ∀ k, MonotoneOn (t k) (Iic (n k))) {H : κ → ℕ → Ω → ℝ}
    (hH : ∀ k m, m < n k → Measurable[ℱ (t k m)] (H k m))
    (hHi : ∀ k m, m < n k → MemLp (H k m) 2 P) {M L : ℝ}
    (hM : ∀ k m, m < n k → (∫ ω, H k m ω ^ 2 ∂P) ≤ M)
    (hL : ∀ k, (t k (n k) : ℝ) - t k 0 ≤ L)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H k m ω *
      (⟪w, W (t k (m + 1)) ω - W (t k m) ω⟫ ^ 2 - ‖w‖ ^ 2 * ((t k (m + 1) : ℝ) - t k m))) l
      (fun _ ↦ 0) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using tendstoInMeasure_const (μ := P) (l := l) (fun _ : Ω ↦ (0 : ℝ))
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h := ((hW.isFilteredPreBrownianReal_norm_inv_mul_inner hw
    ).tendstoInMeasure_sum_mul_sq_sub_sub ht hH hHi hM hL hmesh hlim).const_smul (‖w‖ ^ 2)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ smul_zero _) h
  simp only [smul_eq_mul, Finset.mul_sum, inner_sub_right]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp

/-- Weighted quadratic sums of `⟪w, W⟫`, the diagonal case `u = v` of
`tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub`. -/
private theorem tendstoInMeasure_sum_mul_inner_sub_sq (hW : IsFilteredPreBrownian ℱ W P)
    (w : E) {H : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {M : ℝ}
    (hH : ∀ r ∈ Icc a b, Measurable[ℱ r] (H r))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (H · ω) (Icc a b))
    (hHi : ∀ r ∈ Icc a b, MemLp (H r) 2 P)
    (hM : ∀ r ∈ Icc a b, (∫ ω, H r ω ^ 2 ∂P) ≤ M)
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H (t k m) ω *
      ⟪w, W (t k (m + 1)) ω - W (t k m) ω⟫ ^ 2) l
      (fun ω ↦ ‖w‖ ^ 2 * ∫ r in (a : ℝ)..b, H r.toNNReal ω) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using tendstoInMeasure_const (μ := P) (l := l) (fun _ : Ω ↦ (0 : ℝ))
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h := ((hW.isFilteredPreBrownianReal_norm_inv_mul_inner hw
    ).tendstoInMeasure_sum_mul_sq_sub hH hcont hHi hM ht ha hb hmesh hlim).const_smul (‖w‖ ^ 2)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ rfl) h
  simp only [smul_eq_mul, Finset.mul_sum, inner_sub_right]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp

/-- **Centered weighted covariation of Brownian projections.** For a pre-Brownian motion `W`
relative to `ℱ` in a real inner-product space `E` and vectors `u v : E`, the sums
`∑ₘ Hₘ (⟪u, W(tₘ₊₁) - W(tₘ)⟫ ⟪v, W(tₘ₊₁) - W(tₘ)⟫ - ⟪u, v⟫ (tₘ₊₁ - tₘ))` vanish in probability
along vanishing-mesh deterministic grids with uniformly bounded elapsed times, for heights `Hₘ`
measurable at the left endpoint `tₘ` with uniformly bounded second moments. No sample-path
regularity of the heights is required. -/
theorem tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub_sub (hW : IsFilteredPreBrownian ℱ W P)
    (u v : E) (ht : ∀ k, MonotoneOn (t k) (Iic (n k))) {H : κ → ℕ → Ω → ℝ}
    (hH : ∀ k m, m < n k → Measurable[ℱ (t k m)] (H k m))
    (hHi : ∀ k m, m < n k → MemLp (H k m) 2 P) {M L : ℝ}
    (hM : ∀ k m, m < n k → (∫ ω, H k m ω ^ 2 ∂P) ≤ M)
    (hL : ∀ k, (t k (n k) : ℝ) - t k 0 ≤ L)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H k m ω *
      (⟪u, W (t k (m + 1)) ω - W (t k m) ω⟫ * ⟪v, W (t k (m + 1)) ω - W (t k m) ω⟫ -
        ⟪u, v⟫ * ((t k (m + 1) : ℝ) - t k m))) l (fun _ ↦ 0) := by
  have h := ((hW.tendstoInMeasure_sum_mul_inner_sub_sq_sub (u + v) ht hH hHi hM hL hmesh
    hlim).sub (hW.tendstoInMeasure_sum_mul_inner_sub_sq_sub (u - v) ht hH hHi hM hL hmesh
      hlim)).const_smul (1 / 4 : ℝ)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun _ ↦ by simp) h
  rw [smul_eq_mul, ← Finset.sum_sub_distrib (s := range (n k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_add_left, inner_sub_left, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- **Weighted covariation of Brownian projections.** For a pre-Brownian motion `W` relative to
`ℱ` in a real inner-product space `E`, vectors `u v : E`, and an adapted weight `H` with almost
surely continuous paths and uniformly bounded second moments on `[a, b]`, the left-weighted sums
`∑ₘ H(tₘ) ⟪u, W(tₘ₊₁) - W(tₘ)⟫ ⟪v, W(tₘ₊₁) - W(tₘ)⟫` converge in probability to
`⟪u, v⟫ ∫ₐᵇ H` along vanishing-mesh deterministic grids from `a` to `b`. -/
theorem tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub (hW : IsFilteredPreBrownian ℱ W P)
    (u v : E) {H : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {M : ℝ}
    (hH : ∀ r ∈ Icc a b, Measurable[ℱ r] (H r))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (H · ω) (Icc a b))
    (hHi : ∀ r ∈ Icc a b, MemLp (H r) 2 P)
    (hM : ∀ r ∈ Icc a b, (∫ ω, H r ω ^ 2 ∂P) ≤ M)
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H (t k m) ω *
      (⟪u, W (t k (m + 1)) ω - W (t k m) ω⟫ * ⟪v, W (t k (m + 1)) ω - W (t k m) ω⟫)) l
      (fun ω ↦ ⟪u, v⟫ * ∫ r in (a : ℝ)..b, H r.toNNReal ω) := by
  have h := ((hW.tendstoInMeasure_sum_mul_inner_sub_sq (u + v) hH hcont hHi hM ht ha hb hmesh
    hlim).sub (hW.tendstoInMeasure_sum_mul_inner_sub_sq (u - v) hH hcont hHi hM ht ha hb
      hmesh hlim)).const_smul (1 / 4 : ℝ)
  refine TendstoInMeasure.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_) h
  · rw [smul_eq_mul, ← Finset.sum_sub_distrib (s := range (n k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_add_left, inner_sub_left]
    ring
  · simp only [smul_eq_mul]
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring

end IsFilteredPreBrownian

namespace IsFilteredPreBrownianVector

variable {ι : Type*} {B : ι → ℝ≥0 → Ω → ℝ}

section Combination

variable [Fintype ι]

/-- In `EuclideanSpace ℝ ι`, the projection onto `u` of an increment of the expansion
`∑ i, B i • EuclideanSpace.basisFun ι ℝ i` is the increment of `∑ i, u i * B i`. -/
private theorem inner_toLp_sum_smul_basisFun_sub (u : ι → ℝ) (r r' : ℝ≥0) (ω : Ω) :
    ⟪WithLp.toLp 2 u, ∑ i, B i r' ω • EuclideanSpace.basisFun ι ℝ i -
      ∑ i, B i r ω • EuclideanSpace.basisFun ι ℝ i⟫ =
        ∑ i, u i * B i r' ω - ∑ i, u i * B i r ω := by
  simp only [inner_sub_right, inner_sum, inner_smul_right, EuclideanSpace.inner_basisFun_real,
    mul_comm]

/-- The inner product of coefficient vectors in `EuclideanSpace ℝ ι`. -/
private theorem inner_toLp_toLp_eq_sum_mul (u v : ι → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = ∑ i, u i * v i := by
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, mul_comm]

/-- **Centered weighted covariation of Brownian combinations.** For a finite vector pre-Brownian
motion `B` relative to `ℱ` and coefficient vectors `u`, `v`, the sums
`∑ₘ Hₘ ((⟨u, B⟩(tₘ₊₁) - ⟨u, B⟩(tₘ)) (⟨v, B⟩(tₘ₊₁) - ⟨v, B⟩(tₘ)) - (∑ i, u i * v i) (tₘ₊₁ - tₘ))`
vanish in probability along vanishing-mesh deterministic grids with uniformly bounded elapsed
times, for heights `Hₘ` measurable at the left endpoint `tₘ` with uniformly bounded second
moments. No sample-path regularity of the heights is required. This is
`TauCeti.Probability.IsFilteredPreBrownian.tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub_sub`
in `EuclideanSpace ℝ ι`. -/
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
  simpa only [inner_toLp_sum_smul_basisFun_sub, inner_toLp_toLp_eq_sum_mul] using
    (hB.isFilteredPreBrownian_sum_smul (EuclideanSpace.basisFun ι ℝ)
      ).tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub_sub (WithLp.toLp 2 u)
        (WithLp.toLp 2 v) ht hH hHi hM hL hmesh hlim

/-- **Weighted covariation of Brownian combinations.** For a finite vector pre-Brownian motion
`B` relative to `ℱ`, coefficient vectors `u`, `v`, and an adapted weight `H` with almost surely
continuous paths and uniformly bounded second moments on `[a, b]`, the left-weighted sums
`∑ₘ H(tₘ) (⟨u, B⟩(tₘ₊₁) - ⟨u, B⟩(tₘ)) (⟨v, B⟩(tₘ₊₁) - ⟨v, B⟩(tₘ))` converge in probability to
`(∑ i, u i * v i) ∫ₐᵇ H` along vanishing-mesh deterministic grids from `a` to `b`. This is
`TauCeti.Probability.IsFilteredPreBrownian.tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub` in
`EuclideanSpace ℝ ι`. -/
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
  simpa only [inner_toLp_sum_smul_basisFun_sub, inner_toLp_toLp_eq_sum_mul] using
    (hB.isFilteredPreBrownian_sum_smul (EuclideanSpace.basisFun ι ℝ)
      ).tendstoInMeasure_sum_mul_inner_sub_mul_inner_sub (WithLp.toLp 2 u) (WithLp.toLp 2 v) hH
        hcont hHi hM ht ha hb hmesh hlim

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

/-- **Weighted covariation of Brownian coordinates, without moment bounds.** For a vector
pre-Brownian motion `B` relative to `ℱ`, with any index type, and an adapted weight `H` with almost
surely continuous paths, the left-weighted sums
`∑ₘ H(tₘ) (B i (tₘ₊₁) - B i (tₘ)) (B j (tₘ₊₁) - B j (tₘ))` converge in probability to `∫ₐᵇ H`
if `i = j` and to `0` if `i ≠ j`, along vanishing-mesh deterministic grids from `a` to `b`. Unlike
`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub`, no moment
of the weight is assumed. This covers weights `g (X s)` for a continuous function `g` of an adapted
process `X` with continuous paths, such as the second derivatives in Itô's formula for a function of
several Brownian coordinates. -/
theorem tendstoInMeasure_sum_mul_sub_mul_sub_of_continuous
    (hB : IsFilteredPreBrownianVector ℱ B P) (i j : ι) {H : ℝ≥0 → Ω → ℝ}
    (hH : ∀ r, Measurable[ℱ r] (H r)) (hcont : ∀ᵐ ω ∂P, Continuous (H · ω)) {a b : ℝ≥0}
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H (t k m) ω *
      ((B i (t k (m + 1)) ω - B i (t k m) ω) * (B j (t k (m + 1)) ω - B j (t k m) ω))) l
      (fun ω ↦ if i = j then ∫ r in (a : ℝ)..b, H r.toNNReal ω else 0) := by
  have := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hHm (r : ℝ≥0) : Measurable (H r) := (hH r).mono (ℱ.le r) le_rfl
  have hmem (k : κ) (m : ℕ) (hm : m < n k) : t k m ∈ Iic (max a b) := by
    have : t k m ≤ b := by simpa [hb k] using ht k hm.le self_mem_Iic hm.le
    exact this.trans (le_max_right a b)
  -- On the events where `|H|` stays below `R` up to the horizon, the weight agrees with its
  -- truncation at level `R`, so bounded functions of the weight suffice.
  refine TauCeti.tendstoInMeasure_of_forall_bounded_continuous
    (f := fun g k ω ↦ ∑ m ∈ range (n k), g (H (t k m) ω) *
      ((B i (t k (m + 1)) ω - B i (t k m) ω) * (B j (t k (m + 1)) ω - B j (t k m) ω)))
    (f' := fun g ω ↦ if i = j then ∫ r in (a : ℝ)..b, g (H r.toNNReal ω) else 0)
    (g := fun x ↦ x) hHm hcont (max a b) (fun g₁ g₂ ω hω ↦ ⟨fun k ↦ sum_congr rfl fun m hm ↦ by
      rw [hω _ (hmem k m (mem_range.1 hm))], ?_⟩) (fun g hg ⟨C, hC⟩ ↦ ?_) continuous_id'
  · refine if_congr Iff.rfl (intervalIntegral.integral_congr fun r hr ↦ hω _ ?_) rfl
    rw [mem_Iic, Real.toNNReal_le_iff_le_coe, NNReal.coe_max]
    exact (Set.mem_uIcc.1 hr).elim (fun h ↦ h.2.trans (le_max_right _ _))
      fun h ↦ h.2.trans (le_max_left _ _)
  · exact hB.tendstoInMeasure_sum_mul_sub_mul_sub i j (H := fun r ω ↦ g (H r ω)) (M := C ^ 2)
      (fun r _ ↦ hg.measurable.comp (hH r))
      (hcont.mono fun ω hω ↦ (hg.comp hω).continuousOn)
      (fun r _ ↦ MemLp.of_bound (hg.measurable.comp (hHm r)).aestronglyMeasurable C
        (ae_of_all _ fun ω ↦ hC (H r ω)))
      (fun r _ ↦ by
        simpa only [Real.norm_eq_abs, sq_abs, probReal_univ, mul_one] using
          TauCeti.integral_norm_sq_le_of_ae_bound (f := fun ω ↦ g (H r ω))
            (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hC (H r ω)))
      ht ha hb hmesh hlim

end IsFilteredPreBrownianVector

/-- Left-weighted Brownian quadratic sums with weights `g (B tₘ)` converge in probability to the
samplewise time integral of `g ∘ B`, for every continuous `g : ℝ → ℝ`, when `B` has almost
surely continuous paths. No moment of `g ∘ B` is assumed. This is the case of one coordinate of
`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_of_continuous`.
-/
theorem IsFilteredPreBrownianReal.tendstoInMeasure_sum_comp_mul_sq_sub {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {g : ℝ → ℝ}
    (hg : Continuous g) {a b : ℝ≥0} (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k),
      g (B (t k m) ω) * (B (t k (m + 1)) ω - B (t k m) ω) ^ 2) l
      (fun ω ↦ ∫ r in (a : ℝ)..b, g (B r.toNNReal ω)) := by
  have hB' : IsFilteredPreBrownianVector ℱ (fun _ : Unit ↦ B) P :=
    isFilteredPreBrownianVector_unique_iff.2 hB
  simpa only [ite_true, ← sq] using hB'.tendstoInMeasure_sum_mul_sub_mul_sub_of_continuous () ()
    (H := fun r ω ↦ g (B r ω)) (fun r ↦ hg.measurable.comp (hB.adapted r))
    (hcont.mono fun ω hω ↦ hg.comp hω) ht ha hb hmesh hlim

end TauCeti.Probability
