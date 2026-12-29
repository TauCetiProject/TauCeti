/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Spectrum
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.WeightedPair.EigenExpansion

/-!
# Examples: the spectrum and the resolvent of the weighted pair

For the weighted pair `TauCeti.Examples.WeightedPair.weightedPair`, in its diagonal form
`V = H = ℓ²`, `(j u)ₙ = uₙ / (n+1)`, `q(u) = ‖u‖²`, the images `eₙ` of the eigenvectors `(n+1) eₙ`
form a Hilbert basis of `ℓ²`, with eigenvalues `(n+1)²`. The represented operator `A` acts by
`(A x)ₙ = (n+1)² xₙ`.

* `TauCeti.Examples.WeightedPair.spectrum_closedFormOperator`: the spectrum of `A` is
  `{1, 4, 9, …}`.
* `TauCeti.Examples.WeightedPair.norm_resolvent_closedFormOperator_ofReal`: at a real `t < 1`, below
  the lowest eigenvalue, the resolvent `(t - A)⁻¹` has norm `1 / (1 - t)`, the reciprocal of the
  distance from `t` to the spectrum.
* `TauCeti.Examples.WeightedPair.norm_resolvent_closedFormOperator_zero` and
  `TauCeti.Examples.WeightedPair.norm_resolvent_closedFormOperator_one_half`: in particular
  `‖(0 - A)⁻¹‖ = 1` and `‖(1/2 - A)⁻¹‖ = 2`.
-/

public section

noncomputable section

open RCLike
open scoped lp InnerProductSpace

namespace TauCeti.Examples.WeightedPair

open HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The images of the eigenvectors `(n + 1) eₙ` are the vectors of the standard Hilbert basis of
`ℓ²`. -/
private theorem inclusion_eigenvector (n : ℕ) :
    (weightedPair 𝕜).inclusion (eigenvector 𝕜 n) = (default : HilbertBasis ℕ 𝕜 (L2 𝕜)) n := by
  rw [weightedPair_inclusion, j_eigenvector, HilbertBasis.default_apply]

/-- **The spectrum of the weighted pair**: the represented operator has spectrum
`{(n + 1)² | n ∈ ℕ} = {1, 4, 9, …}`. -/
theorem spectrum_closedFormOperator :
    (ContinuousLinearMap.closedFormOperator (weightedPair 𝕜).inclusion (weightedPair 𝕜).injective
      (weightedPair 𝕜).denseRange (weightedPair 𝕜).form).spectrum =
      Set.range fun n : ℕ ↦ ((((n : ℝ) + 1) ^ 2 : ℝ) : 𝕜) :=
  CompactFormPair.spectrum_closedFormOperator inclusion_eigenvector eigenvector_mem_formEigenspace

/-- The eigenvalues `(n + 1)²` are at least the lowest one, `1`. -/
private theorem one_le_eigenvalue (n : ℕ) : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
  one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])

/-- At a real `t ≤ 1` the distance to the eigenvalues `(n + 1)²` is `1 - t`, attained at the
lowest eigenvalue `1`. -/
private theorem infDist_ofReal_range_eigenvalue {t : ℝ} (ht : t ≤ 1) :
    Metric.infDist (t : 𝕜) (Set.range fun n : ℕ ↦ ((((n : ℝ) + 1) ^ 2 : ℝ) : 𝕜)) = 1 - t := by
  have hdist (n : ℕ) : dist (t : 𝕜) ((((n : ℝ) + 1) ^ 2 : ℝ) : 𝕜) = ((n : ℝ) + 1) ^ 2 - t := by
    rw [dist_eq_norm, ← ofReal_sub, norm_ofReal, abs_sub_comm,
      abs_of_nonneg (by linarith [one_le_eigenvalue n])]
  refine le_antisymm ?_ ((Metric.le_infDist (Set.range_nonempty _)).2 ?_)
  · have h := Metric.infDist_le_dist_of_mem (x := (t : 𝕜))
      (Set.mem_range_self (f := fun n : ℕ ↦ ((((n : ℝ) + 1) ^ 2 : ℝ) : 𝕜)) 0)
    rw [hdist] at h
    exact h.trans_eq (by norm_num)
  · rintro _ ⟨n, rfl⟩
    rw [hdist]
    linarith [one_le_eigenvalue n]

/-- **The resolvent of the weighted pair below its spectrum**: at a real `t < 1` the resolvent
`(t - A)⁻¹` has norm `1 / (1 - t)`. -/
theorem norm_resolvent_closedFormOperator_ofReal {t : ℝ} (ht : t < 1) :
    ‖(ContinuousLinearMap.closedFormOperator (weightedPair 𝕜).inclusion
        (weightedPair 𝕜).injective (weightedPair 𝕜).denseRange
        (weightedPair 𝕜).form).resolvent (t : 𝕜)‖ = (1 - t)⁻¹ := by
  have hne (n : ℕ) : (t : 𝕜) ≠ ((((n : ℝ) + 1) ^ 2 : ℝ) : 𝕜) :=
    ofReal_injective.ne (ht.trans_le (one_le_eigenvalue n)).ne
  rw [CompactFormPair.norm_resolvent_closedFormOperator inclusion_eigenvector
    eigenvector_mem_formEigenspace hne, infDist_ofReal_range_eigenvalue ht.le]

/-- The resolvent of the weighted pair at `0` has norm `1 = 1 / dist(0, {1, 4, 9, …})`. -/
theorem norm_resolvent_closedFormOperator_zero :
    ‖(ContinuousLinearMap.closedFormOperator (weightedPair 𝕜).inclusion
        (weightedPair 𝕜).injective (weightedPair 𝕜).denseRange
        (weightedPair 𝕜).form).resolvent 0‖ = 1 := by
  simpa using norm_resolvent_closedFormOperator_ofReal (𝕜 := 𝕜) zero_lt_one

/-- The resolvent of the weighted pair at `1/2` has norm `2 = 1 / dist(1/2, {1, 4, 9, …})`. -/
theorem norm_resolvent_closedFormOperator_one_half :
    ‖(ContinuousLinearMap.closedFormOperator (weightedPair 𝕜).inclusion
        (weightedPair 𝕜).injective (weightedPair 𝕜).denseRange
        (weightedPair 𝕜).form).resolvent (1 / 2)‖ = 2 := by
  have h := norm_resolvent_closedFormOperator_ofReal (𝕜 := 𝕜) (t := 1 / 2) (by norm_num)
  rw [ofReal_div, ofReal_one, ofReal_ofNat] at h
  rw [h]
  norm_num

end TauCeti.Examples.WeightedPair
