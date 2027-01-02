/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Resolvents of symmetric partial linear maps across a spectral gap

Let `A` be a symmetric partial linear map on a complex Hilbert space, and suppose that its
spectrum avoids the real interval `(c - s, c + s)` for some `s > 0`. Then `c` is a resolvent
point and `‖R(c)‖ ≤ s⁻¹`; equivalently, `s ‖x‖ ≤ ‖c • x - A x‖` on the domain of `A`.

The resolvent `R(c)` is a bounded self-adjoint operator, so its norm is its spectral radius and its
spectrum is real. A nonzero spectral value `μ` of `R(c)` corresponds to the real spectral value
`c - μ⁻¹` of `A`; the gap forces `|μ⁻¹| ≥ s`, that is `|μ| ≤ s⁻¹`. Symmetry of `A` is enough: a
symmetric operator with a real resolvent point is self-adjoint.

This runs in the opposite direction to the lower-bound criterion
`LinearPMap.norm_resolvent_le_of_norm_le`, which produces a resolvent bound from a lower bound
for the shift. Such shifted inverses turn spectral separation into the operator estimates used in
perturbation bounds for spectral subspaces.

## Main results

* `LinearPMap.IsFormalAdjoint.norm_resolvent_le_of_spectrum_gap`: if the spectrum avoids
  `(c - s, c + s)`, then `‖R(c)‖ ≤ s⁻¹`.
* `LinearPMap.IsFormalAdjoint.mul_norm_le_norm_smul_sub_of_spectrum_gap`: under the same
  hypothesis, `s ‖x‖ ≤ ‖c • x - A x‖` for every `x` in the domain.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Chapter VIII.
-/

public section

namespace TauCeti

open _root_.LinearPMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E} {c s : ℝ}

/-- If the spectrum of a symmetric partial linear map avoids `(c - s, c + s)`, then every spectral
value of the resolvent `R(c)` has modulus at most `s⁻¹`. -/
private theorem norm_le_of_mem_spectrum_resolvent (hA : A.IsFormalAdjoint A) (hs : 0 < s)
    (hgap : ∀ t : ℝ, |t - c| < s → (t : ℂ) ∉ A.spectrum)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.resolvent (c : ℂ))) : ‖μ‖ ≤ s⁻¹ := by
  have hc : (c : ℂ) ∈ A.continuousResolventSet := by
    simpa using hgap c (by simpa using hs)
  have hR : IsSelfAdjoint (A.resolvent (c : ℂ)) := hA.isSelfAdjoint_resolvent (by simp)
  by_contra! hlt
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hs).trans hlt)
  refine (LinearPMap.notMem_spectrum_resolvent_iff hc hμ0).mpr ?_ hμ
  -- As `R(c)` is self-adjoint, `μ` is real, so `c - μ⁻¹` is real and lies in the gap.
  have him : μ⁻¹.im = 0 := by simp [Complex.inv_im, hR.im_eq_zero_of_mem_spectrum hμ]
  have heq : (c : ℂ) - μ⁻¹ = ((c - μ⁻¹.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [heq]
  by_contra hmem
  refine hgap _ ?_ ((A.mem_spectrum_iff _).mpr hmem)
  rw [sub_sub_cancel_left, abs_neg]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [norm_inv]
  exact inv_lt_of_inv_lt₀ hs hlt

/-- **Resolvent bound across a spectral gap.** If the spectrum of a symmetric partial linear map on
a complex Hilbert space avoids the real interval `(c - s, c + s)` with `s > 0`, then the resolvent
at `c` has norm at most `s⁻¹`. The point `c` itself is a resolvent point, since it lies in the
gap. -/
theorem _root_.LinearPMap.IsFormalAdjoint.norm_resolvent_le_of_spectrum_gap
    (hA : A.IsFormalAdjoint A) (hs : 0 < s)
    (hgap : ∀ t : ℝ, |t - c| < s → (t : ℂ) ∉ A.spectrum) :
    ‖A.resolvent (c : ℂ)‖ ≤ s⁻¹ := by
  have hR : IsSelfAdjoint (A.resolvent (c : ℂ)) := hA.isSelfAdjoint_resolvent (by simp)
  rw [← hR.toReal_spectralRadius_complex_eq_norm]
  refine ENNReal.toReal_le_of_le_ofReal (inv_nonneg.mpr hs.le) ?_
  rw [spectralRadius]
  refine iSup₂_le fun μ hμ => ?_
  have hμ' : ‖μ‖ ≤ s⁻¹ := by
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
    rcases hμ with hμ | rfl
    · exact norm_le_of_mem_spectrum_resolvent hA hs hgap hμ
    · simpa using hs.le
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hμ'

/-- **Lower bound across a spectral gap.** If the spectrum of a symmetric partial linear map on a
complex Hilbert space avoids the real interval `(c - s, c + s)`, then the shift `c - A` is bounded
below by `s` on the domain. For `s ≤ 0` the interval is empty and the bound is trivial. -/
theorem _root_.LinearPMap.IsFormalAdjoint.mul_norm_le_norm_smul_sub_of_spectrum_gap
    (hA : A.IsFormalAdjoint A) (hgap : ∀ t : ℝ, |t - c| < s → (t : ℂ) ∉ A.spectrum)
    (x : A.domain) : s * ‖(x : E)‖ ≤ ‖(c : ℂ) • (x : E) - A x‖ := by
  rcases le_or_gt s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (norm_nonneg _)).trans (norm_nonneg _)
  have hc : (c : ℂ) ∈ A.continuousResolventSet := by
    simpa using hgap c (by simpa using hs)
  exact ((isResolventAt_resolvent hc).norm_le_inv_iff hs).mp
    (hA.norm_resolvent_le_of_spectrum_gap hs hgap) x

end TauCeti
