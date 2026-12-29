/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.RayleighQuotients
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom

/-!
# The bottom of the spectrum of a reduced part

Let `A` be a self-adjoint operator on a complex Hilbert space, bounded below, and let `K` be a
nonzero closed subspace that reduces `A`. The reduced part `A_K` is a self-adjoint operator on `K`
with the same lower bounds, and the bottom of its spectrum is the infimum of the Rayleigh quotients
`re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors `x` of `dom A ∩ K`
(`LinearPMap.IsReducing.isGLB_rayleighQuotients_spectralBottom`). This number is the least point of
the spectrum of `A_K`, and it is at least `t` exactly when the spectral measure of `A_K` vanishes on
`(-∞, t)`.

## Main results

* `IsSelfAdjoint.isGLB_rayleighQuotients_top`: the bottom of the spectrum of `A` is the greatest
  lower bound of its Rayleigh quotients; `IsSelfAdjoint.sInf_rayleighQuotients_top` gives the
  infimum without assuming that `A` is bounded below.
* `LinearPMap.IsReducing.bddBelow_realSpectrum_restrict`: `A_K` is bounded below when `A` is.
* `LinearPMap.IsReducing.isGLB_rayleighQuotients_spectralBottom`,
  `LinearPMap.IsReducing.sInf_rayleighQuotients_eq_spectralBottom`: the variational
  characterisation of the bottom of the spectrum of `A_K`.
* `LinearPMap.IsReducing.isLeast_sInf_rayleighQuotients`: it is the least point of the spectrum.
* `LinearPMap.IsReducing.le_sInf_rayleighQuotients_iff`: its lower bounds through the spectral
  measure.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Theorem 4.10 (with `n = 1`).
-/

public section

open Complex
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {K : Submodule ℂ H}

/-- A self-adjoint operator is bounded below exactly when its Rayleigh quotients on the whole space
are. -/
theorem _root_.IsSelfAdjoint.bddBelow_realSpectrum_iff_rayleighQuotients_top
    (hA : IsSelfAdjoint A) :
    BddBelow (realSpectrum A) ↔ BddBelow (A.rayleighQuotients ⊤) := by
  rw [hA.bddBelow_realSpectrum_iff]
  refine exists_congr fun γ ↦ ?_
  simp only [mem_lowerBounds_rayleighQuotients_iff, Submodule.mem_top, forall_const,
    RCLike.re_eq_complex_re]

/-- The bottom of the spectrum of a self-adjoint operator bounded below on a nonzero Hilbert space
is the greatest lower bound of its Rayleigh quotients on the whole space. -/
theorem _root_.IsSelfAdjoint.isGLB_rayleighQuotients_top [Nontrivial H] (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) : IsGLB (A.rayleighQuotients ⊤) A.spectralBottom :=
  isGLB_iff_le_iff.2 fun t ↦ by
    rw [hA.le_spectralBottom_iff hbdd]
    simp only [mem_lowerBounds_rayleighQuotients_iff, Submodule.mem_top, forall_const,
      RCLike.re_eq_complex_re]

/-- The bottom of the spectrum of a self-adjoint operator is the infimum of its Rayleigh quotients
on the whole space. On the zero space, or when the operator is not bounded below, both take the
junk value `0`. -/
theorem _root_.IsSelfAdjoint.sInf_rayleighQuotients_top (hA : IsSelfAdjoint A) :
    sInf (A.rayleighQuotients ⊤) = A.spectralBottom := by
  cases subsingleton_or_nontrivial H
  · have : Subsingleton (Submodule ℂ H) := (Submodule.subsingleton_iff ℂ).2 ‹_›
    rw [Subsingleton.elim (⊤ : Submodule ℂ H) ⊥, rayleighQuotients_bot, spectralBottom_def,
      hA.realSpectrum_eq_empty]
  by_cases hbdd : BddBelow (realSpectrum A)
  · exact (hA.isGLB_rayleighQuotients_top hbdd).sInf_eq
  · rw [spectralBottom_def, Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow
      (mt hA.bddBelow_realSpectrum_iff_rayleighQuotients_top.2 hbdd)]

variable [CompleteSpace K]

/-- The reduced part of a self-adjoint operator bounded below is bounded below. -/
theorem IsReducing.bddBelow_realSpectrum_restrict (hK : A.IsReducing K) (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) :
    BddBelow (realSpectrum (A.restrict hK.isInvariant.apply_mem)) := by
  rw [(hK.isSelfAdjoint_restrict hA).bddBelow_realSpectrum_iff_rayleighQuotients_top,
    rayleighQuotients_restrict_top]
  exact (hA.bddBelow_realSpectrum_iff_rayleighQuotients_top.1 hbdd).mono
    (rayleighQuotients_mono le_top)

/-- **The bottom of the spectrum of a reduced part.** Let `A` be self-adjoint and bounded below, and
let `K ≠ 0` reduce `A`. The bottom of the spectrum of the reduced part `A_K` is the greatest lower
bound of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors `x` of `dom A ∩ K`. -/
theorem IsReducing.isGLB_rayleighQuotients_spectralBottom [Nontrivial K] (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (realSpectrum A)) :
    IsGLB (A.rayleighQuotients K) (A.restrict hK.isInvariant.apply_mem).spectralBottom := by
  rw [← rayleighQuotients_restrict_top hK.isInvariant.apply_mem]
  exact (hK.isSelfAdjoint_restrict hA).isGLB_rayleighQuotients_top
    (hK.bddBelow_realSpectrum_restrict hA hbdd)

/-- The infimum of the Rayleigh quotients of a self-adjoint operator on a reducing subspace is the
bottom of the spectrum of the reduced part. On the zero subspace, or when the reduced part is not
bounded below, both take the junk value `0`. -/
theorem IsReducing.sInf_rayleighQuotients_eq_spectralBottom (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) :
    sInf (A.rayleighQuotients K) = (A.restrict hK.isInvariant.apply_mem).spectralBottom := by
  rw [← rayleighQuotients_restrict_top hK.isInvariant.apply_mem]
  exact (hK.isSelfAdjoint_restrict hA).sInf_rayleighQuotients_top

/-- The infimum of the Rayleigh quotients of a self-adjoint operator bounded below on a nonzero
reducing subspace is the least point of the spectrum of the reduced part. -/
theorem IsReducing.isLeast_sInf_rayleighQuotients [Nontrivial K] (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (realSpectrum A)) :
    IsLeast (realSpectrum (A.restrict hK.isInvariant.apply_mem))
      (sInf (A.rayleighQuotients K)) := by
  rw [hK.sInf_rayleighQuotients_eq_spectralBottom hA]
  exact (hK.isSelfAdjoint_restrict hA).isLeast_spectralBottom
    (hK.bddBelow_realSpectrum_restrict hA hbdd)

/-- The infimum of the Rayleigh quotients of a self-adjoint operator bounded below on a nonzero
reducing subspace is at least `t` exactly when the spectral measure of the reduced part vanishes on
`(-∞, t)`. -/
theorem IsReducing.le_sInf_rayleighQuotients_iff [Nontrivial K] (hK : A.IsReducing K)
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (realSpectrum A)) {t : ℝ} :
    t ≤ sInf (A.rayleighQuotients K) ↔
      ((A.restrict hK.isInvariant.apply_mem).spectralPVM (hK.isSelfAdjoint_restrict hA)).proj
        (Set.Iio t) measurableSet_Iio = 0 := by
  rw [hK.sInf_rayleighQuotients_eq_spectralBottom hA]
  exact (hK.isSelfAdjoint_restrict hA).le_spectralBottom_iff_spectralPVM_proj_Iio_eq_zero
    (hK.bddBelow_realSpectrum_restrict hA hbdd)

end LinearPMap
