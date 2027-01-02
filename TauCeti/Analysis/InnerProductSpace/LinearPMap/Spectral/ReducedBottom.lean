/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Rayleigh.Bottom
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectrumParts
import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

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
* `IsSelfAdjoint.rayleighBottom_orthogonal_ker_le_of_mem_spectrum`: when the form is bounded below
  on `(ker A)ᗮ`, every nonzero real point of the spectrum of `A` is at least the infimum of the
  Rayleigh quotients on `(ker A)ᗮ`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Theorem 4.10 (with `n = 1`).
-/

public section

open Complex Filter Topology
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

/-- **Nonzero spectral values lie above the Rayleigh infimum off the kernel.** Let `A` be
self-adjoint, with form bounded below on `(ker A)ᗮ`. Every nonzero real point of the spectrum of
`A`, whether or not it is an eigenvalue, is at least the infimum of the Rayleigh quotients of `A`
over the nonzero vectors of `dom A ∩ (ker A)ᗮ`. -/
theorem _root_.IsSelfAdjoint.rayleighBottom_orthogonal_ker_le_of_mem_spectrum
    (hA : IsSelfAdjoint A) {γ : ℝ}
    (hγ : ∀ x : A.domain, (x : H) ∈ A.kerᗮ → γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : H)⟫_ℂ)
    {μ : ℝ} (hμ : μ ≠ 0) (hμA : (μ : ℂ) ∈ A.spectrum) : A.rayleighBottom A.kerᗮ ≤ μ := by
  have : CompleteSpace A.ker := (IsClosed.isClosed_ker hA.isClosed).completeSpace_coe
  have hR : A.IsReducing A.ker := hA.isFormalAdjoint.isReducing_of_le_ker le_rfl
  have horth (x : A.domain) : A x ∈ A.kerᗮ := hA.isFormalAdjoint.apply_mem_orthogonal_ker x
  rw [IsSelfAdjoint.spectrum_eq_approximatePointSpectrum hA,
    mem_approximatePointSpectrum_iff] at hμA
  obtain ⟨x, hx, hlim⟩ := hμA
  -- The components `P x_n` in the kernel tend to `0`, since `μ P x_n = -P (A x_n - μ x_n)`.
  have hP : Tendsto (fun n ↦ A.ker.starProjection (x n : H)) atTop (𝓝 0) := by
    have h := ((A.ker.starProjection.continuous.tendsto _).comp hlim).const_smul (-(μ : ℂ)⁻¹)
    simp only [_root_.map_zero, smul_zero] at h
    refine h.congr fun n ↦ ?_
    have h0 : A.ker.starProjection (A (x n)) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).2 (horth _)
    rw [Function.comp_apply, _root_.map_sub, h0, _root_.map_smul, zero_sub, neg_smul_neg,
      inv_smul_smul₀ (ofReal_ne_zero.2 hμ)]
  have hnorm : Tendsto (fun n ↦ ‖(x n : H) - A.ker.starProjection (x n : H)‖) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hP.norm))
    simpa [hx n] using abs_norm_sub_norm_le ((x n : H) - A.ker.starProjection (x n : H)) (x n : H)
  -- The form at `x_n - P x_n` is `⟪A x_n, x_n⟫`, which tends to `μ`.
  have hform : Tendsto (fun n ↦ re ⟪A (x n), (x n : H)⟫_ℂ) atTop (𝓝 μ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hlim.norm))
    have h : re ⟪A (x n), (x n : H)⟫_ℂ - μ = re ⟪A (x n) - (μ : ℂ) • (x n : H), (x n : H)⟫_ℂ := by
      rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hx n]
      simp
    rw [h, Real.norm_eq_abs]
    simpa [hx n] using (abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (A (x n) - (μ : ℂ) • (x n : H)) (x n : H))
  refine le_of_tendsto_of_tendsto' (by simpa using (hnorm.pow 2).const_mul _) hform fun n ↦ ?_
  set p : A.domain := ⟨_, hR.starProjection_mem_domain (x n).property⟩
  have hp : A p = 0 := coe_mem_ker_iff.1 (A.ker.starProjection_apply_mem _)
  have hv := rayleighBottom_mul_norm_sq_le_re_inner hγ (x n - p)
    (A.ker.sub_starProjection_mem_orthogonal _)
  rwa [LinearPMap.map_sub, hp, sub_zero, Submodule.coe_sub, inner_sub_right,
    (Submodule.mem_orthogonal' _ _).1 (horth (x n)) _ (A.ker.starProjection_apply_mem _),
    sub_zero] at hv

end LinearPMap
