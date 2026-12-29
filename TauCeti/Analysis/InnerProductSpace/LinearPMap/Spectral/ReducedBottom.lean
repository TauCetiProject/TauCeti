/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Rayleigh.Bottom
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom

/-!
# The bottom of the spectrum of a reduced part

Let `A` be a self-adjoint operator on a complex Hilbert space, and let `K` be a nonzero closed
subspace that reduces `A`. The reduced part `A_K` is a self-adjoint operator on `K`, and it is
bounded below exactly when the Rayleigh quotients `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors
`x` of `dom A ∩ K` are; `A` itself need not be bounded below. In that case the bottom of the
spectrum of `A_K` is the infimum of these quotients
(`LinearPMap.IsReducing.isGLB_rayleighQuotients_spectralBottom`). This number is the least point of
the spectrum of `A_K`, and it is at least `t` exactly when the spectral measure of `A_K` vanishes on
`(-∞, t)`.

## Main results

* `LinearPMap.IsReducing.bddBelow_realSpectrum_restrict_iff`: `A_K` is bounded below exactly when
  the Rayleigh quotients of `A` on `K` are.
* `LinearPMap.IsReducing.isGLB_rayleighQuotients_spectralBottom`,
  `LinearPMap.IsReducing.rayleighBottom_eq_spectralBottom`: the variational
  characterisation of the bottom of the spectrum of `A_K`.
* `LinearPMap.IsReducing.isLeast_rayleighBottom`: it is the least point of the spectrum.
* `LinearPMap.IsReducing.le_rayleighBottom_iff_spectralPVM_proj_Iio_eq_zero`: its lower bounds
  through the spectral measure.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Theorem 4.10 (with `n = 1`).
-/

public section

open Complex
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {K : Submodule ℂ H} [CompleteSpace K]

/-- The reduced part of a self-adjoint operator is bounded below exactly when the Rayleigh quotients
of the operator on the reducing subspace are. -/
theorem IsReducing.bddBelow_realSpectrum_restrict_iff (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) :
    BddBelow (realSpectrum (A.restrict hK.isInvariant.apply_mem)) ↔
      BddBelow (A.rayleighQuotients K) := by
  rw [(hK.isSelfAdjoint_restrict hA).bddBelow_realSpectrum_iff_rayleighQuotients_top,
    rayleighQuotients_restrict_top]

/-- **The bottom of the spectrum of a reduced part.** Let `A` be self-adjoint, and let `K ≠ 0`
reduce `A`. If the values `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors `x` of `dom A ∩ K` are
bounded below, their greatest lower bound is the bottom of the spectrum of the reduced part
`A_K`. -/
theorem IsReducing.isGLB_rayleighQuotients_spectralBottom [Nontrivial K] (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (A.rayleighQuotients K)) :
    IsGLB (A.rayleighQuotients K) (A.restrict hK.isInvariant.apply_mem).spectralBottom := by
  rw [← rayleighQuotients_restrict_top hK.isInvariant.apply_mem]
  exact (hK.isSelfAdjoint_restrict hA).isGLB_rayleighQuotients_top
    ((hK.bddBelow_realSpectrum_restrict_iff hA).2 hbdd)

/-- The infimum of the Rayleigh quotients of a self-adjoint operator on a reducing subspace is the
bottom of the spectrum of the reduced part. On the zero subspace, or when the reduced part is not
bounded below, both take the junk value `0`. -/
theorem IsReducing.rayleighBottom_eq_spectralBottom (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) :
    A.rayleighBottom K = (A.restrict hK.isInvariant.apply_mem).spectralBottom := by
  rw [rayleighBottom_def, ← rayleighQuotients_restrict_top hK.isInvariant.apply_mem,
    ← rayleighBottom_def]
  exact (hK.isSelfAdjoint_restrict hA).rayleighBottom_top

/-- If the Rayleigh quotients of a self-adjoint operator on a nonzero reducing subspace are bounded
below, their infimum is the least point of the spectrum of the reduced part. -/
theorem IsReducing.isLeast_rayleighBottom [Nontrivial K] (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (A.rayleighQuotients K)) :
    IsLeast (realSpectrum (A.restrict hK.isInvariant.apply_mem)) (A.rayleighBottom K) := by
  rw [hK.rayleighBottom_eq_spectralBottom hA]
  exact (hK.isSelfAdjoint_restrict hA).isLeast_spectralBottom
    ((hK.bddBelow_realSpectrum_restrict_iff hA).2 hbdd)

/-- If the Rayleigh quotients of a self-adjoint operator on a nonzero reducing subspace are bounded
below, their infimum is at least `t` exactly when the spectral measure of the reduced part vanishes
on `(-∞, t)`. -/
theorem IsReducing.le_rayleighBottom_iff_spectralPVM_proj_Iio_eq_zero [Nontrivial K]
    (hK : A.IsReducing K) (hA : IsSelfAdjoint A) (hbdd : BddBelow (A.rayleighQuotients K)) {t : ℝ} :
    t ≤ A.rayleighBottom K ↔
      ((A.restrict hK.isInvariant.apply_mem).spectralPVM (hK.isSelfAdjoint_restrict hA)).proj
        (Set.Iio t) measurableSet_Iio = 0 := by
  rw [hK.rayleighBottom_eq_spectralBottom hA]
  exact (hK.isSelfAdjoint_restrict hA).le_spectralBottom_iff_spectralPVM_proj_Iio_eq_zero
    ((hK.bddBelow_realSpectrum_restrict_iff hA).2 hbdd)

end LinearPMap
