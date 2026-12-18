/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
public import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Operator.RangePow

/-!
# Riesz idempotents of compact operators

Let `T` be a compact operator on a Banach space and `μ` a nonzero scalar. The point `μ` is
isolated in the spectrum of `T`, so `{μ}` is a clopen part of the spectrum
(`IsCompactOperator.isClopen_setOf_coe_eq`); it is empty when `μ` is not a spectral value.

Over `ℂ`, the Riesz idempotent of this part, defined by the holomorphic calculus as the contour
integral `(2πi)⁻¹ ∫_Γ (z - T)⁻¹ dz` over a small circle `Γ` around `μ`, is the coordinate
projection of the stable Riesz splitting of `T - μ`
(`IsCompactOperator.exists_projection_ker_range_pow_sub_smul`). Its range is the stable kernel
and its kernel is the stable range of the powers of `T - μ`
(`IsCompactOperator.exists_forall_range_rieszIdempotent_eq_ker_pow`), so its range is the
algebraic eigenspace `maxGenEigenspace T μ`
(`IsCompactOperator.range_rieszIdempotent_eq_maxGenEigenspace`). The proof checks that the
coordinate projection `P` satisfies the characterization `TauCeti.rieszIdempotent_eq_iff`:
`T - μ` is nilpotent on the range of `P` and invertible on its kernel.

Combined with the continuity of Riesz idempotents, this conserves the rank of the spectral
projection: if a circle around `μ` isolates `μ` in the spectrum, the spectral subspace of every
operator near `T` for the disc has dimension `finrank (maxGenEigenspace T μ)`.
Since the generalized eigenspaces of an operator for the points of a clopen part of its spectrum
add up to a finite-dimensional range of its Riesz idempotent, this conserves the algebraic
multiplicity: if `T_n → T` in norm, then for large `n` the operator `T_n` has finitely many
spectral values in the disc, and their algebraic multiplicities add up to that of `μ`
(`IsCompactOperator.eventually_sum_finrank_maxGenEigenspace_eq`).

## References

* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4 and VII.7.
* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  Theorem 9.1, p. 60.
* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer, 2021, §48.1.1, p. 334.
-/

public section

open Filter Topology TopologicalSpace TauCeti

namespace IsCompactOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E}

/-- **The Riesz idempotent of a nonzero point of the spectrum of a compact operator.** For a
compact operator `T` on a complex Banach space and `μ ≠ 0`, the Riesz idempotent of the part
`{μ}` of the spectrum is the coordinate projection of the stable Riesz splitting of `T - μ`: from
some power on, its range is the kernel and its kernel is the range of the powers of `T - μ`.
When `μ` is not a spectral value, both sides are trivial. -/
theorem exists_forall_range_rieszIdempotent_eq_ker_pow (hT : IsCompactOperator T) {μ : ℂ}
    (hμ : μ ≠ 0) {K : Clopens (spectrum ℂ T)} (hK : ∀ x : spectrum ℂ T, x ∈ K ↔ (x : ℂ) = μ) :
    ∃ p : ℕ, ∀ n, p ≤ n →
      (rieszIdempotent T K).range =
          LinearMap.ker (((T - μ • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) ^ n) ∧
        (rieszIdempotent T K).ker =
          LinearMap.range (((T - μ • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) ^ n) := by
  obtain ⟨p, P, hP, hPT, hPn⟩ := hT.exists_projection_ker_range_pow_sub_smul hμ
  suffices h : rieszIdempotent T K = P from ⟨p, fun n hn ↦ h ▸ hPn n hn⟩
  set g : E →L[ℂ] E := T - μ • 1
  obtain ⟨hr, hk'⟩ := hPn (p + 1) p.le_succ
  have hgP : Commute g P := hPT.symm.sub_left ((Commute.one_left P).smul_left μ)
  have hc : algebraMap ℂ (E →L[ℂ] E) μ - T = -g := by
    simp [g, Algebra.algebraMap_eq_smul_one]
  -- `g` is invertible on the kernel of `P`; multiplying by the involution `P - (1 - P)` flips
  -- the sign of `g (1 - P)`.
  have hU := ContinuousLinearMap.isUnit_mul_one_sub_add_of_stable hP hgP hr hk'
  have hinv : (P - (1 - P)) * (P - (1 - P)) = 1 := by
    simp [mul_sub, sub_mul, hP.eq]
  have hneg : -g * (1 - P) + P = (g * (1 - P) + P) * (P - (1 - P)) := by
    simp [mul_sub, sub_mul, add_mul, mul_assoc, hP.eq]
    abel
  refine (rieszIdempotent_eq_iff T hK).mpr
    ⟨hP, hPT, ?_, hc ▸ hneg ▸ hU.mul ⟨⟨_, _, hinv, hinv⟩, rfl⟩⟩
  -- `(μ - T) P = -g P` is nilpotent, hence quasinilpotent.
  have hnil : (g * P) ^ (p + 1) = 0 := by
    rw [hgP.mul_pow, hP.pow_succ_eq]
    ext x
    have hx : P x ∈ LinearMap.ker ((g : E →ₗ[ℂ] E) ^ (p + 1)) :=
      hr ▸ LinearMap.mem_range_self (P : E →ₗ[ℂ] E) x
    simpa [← ContinuousLinearMap.toLinearMap_pow] using hx
  rw [hc, neg_mul, spectralRadius_eq_zero_iff_gelfandRadius_eq_zero, gelfandRadius_neg]
  exact IsNilpotent.gelfandRadius_eq_zero ⟨p + 1, hnil⟩

/-- **The range of the Riesz idempotent of a nonzero point of the spectrum of a compact operator**
is the algebraic eigenspace, the generalized eigenspace `maxGenEigenspace T μ`. -/
theorem range_rieszIdempotent_eq_maxGenEigenspace (hT : IsCompactOperator T) {μ : ℂ}
    (hμ : μ ≠ 0) {K : Clopens (spectrum ℂ T)} (hK : ∀ x : spectrum ℂ T, x ∈ K ↔ (x : ℂ) = μ) :
    (rieszIdempotent T K).range = Module.End.maxGenEigenspace (T : E →ₗ[ℂ] E) μ := by
  obtain ⟨p, hp⟩ := hT.exists_forall_range_rieszIdempotent_eq_ker_pow hμ hK
  have hg : ((T - μ • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) = (T : E →ₗ[ℂ] E) - μ • 1 := by
    ext; simp
  ext x
  rw [Module.End.mem_maxGenEigenspace, ← hg]
  constructor
  · intro hx
    rw [(hp p le_rfl).1] at hx
    exact ⟨p, hx⟩
  · rintro ⟨k, hk⟩
    rw [(hp (max k p) (le_max_right k p)).1, LinearMap.mem_ker, ← Nat.sub_add_cancel
      (le_max_left k p), pow_add, mul_apply_eq_comp, hk, map_zero]

open Metric Set

/-- **Conservation of the rank of the spectral projection.** Let `μ ≠ 0` be the only point of the
spectrum of a compact operator `T` in the closed disc `closedBall μ r`. For every operator `S` near
`T` in norm, the range of the Riesz idempotent of the part of the spectrum of `S` in the open disc
`ball μ r` has the dimension of the algebraic eigenspace `maxGenEigenspace T μ`. -/
theorem eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq_finrank_maxGenEigenspace
    (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0) {r : ℝ} (hr : 0 < r)
    (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) :
    ∀ᶠ S in 𝓝 T, Module.finrank ℂ (rieszIdempotent S (spectrumBallClopens S μ r)).range =
      Module.finrank ℂ (Module.End.maxGenEigenspace (T : E →ₗ[ℂ] E) μ) := by
  rw [← hT.range_rieszIdempotent_eq_maxGenEigenspace hμ
    fun _ ↦ mem_spectrumBallClopens_iff_of_inter_closedBall_eq_singleton hr hiso]
  exact eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq
    (disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso)

/-- **Conservation of algebraic multiplicity.** Let `μ ≠ 0` be the only point of the spectrum of a
compact operator `T` on a complex Banach space in the closed disc `closedBall μ r`, `0 < r`. If
`Tn → T` in operator norm along a filter, then eventually `Tn n` has finitely many spectral values
in the open disc `ball μ r`, and the dimensions of their generalized eigenspaces add up to that of
the generalized eigenspace `maxGenEigenspace T μ`. -/
theorem eventually_sum_finrank_maxGenEigenspace_eq (hT : IsCompactOperator T) {ι : Type*}
    {l : Filter ι} {Tn : ι → E →L[ℂ] E} (hconv : Tendsto Tn l (𝓝 T)) {μ : ℂ} {r : ℝ}
    (hr : 0 < r) (hμ : μ ≠ 0) (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) :
    ∀ᶠ n in l, (spectrum ℂ (Tn n) ∩ ball μ r).Finite ∧
      ∑ᶠ ν ∈ spectrum ℂ (Tn n) ∩ ball μ r,
          Module.finrank ℂ (Module.End.maxGenEigenspace (Tn n : Module.End ℂ E) ν) =
        Module.finrank ℂ (Module.End.maxGenEigenspace (T : Module.End ℂ E) μ) := by
  have h := disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso
  -- the spectral subspace of `T` for the disc is a finite-order generalized eigenspace
  have hfin : FiniteDimensional ℂ (rieszIdempotent T (spectrumBallClopens T μ r)).range := by
    obtain ⟨p, hp⟩ := hT.exists_forall_range_rieszIdempotent_eq_ker_pow hμ
      fun _ ↦ mem_spectrumBallClopens_iff_of_inter_closedBall_eq_singleton hr hiso
    have hg : ((T - μ • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) = (T : E →ₗ[ℂ] E) - μ • 1 := by
      ext; simp
    rw [(hp p le_rfl).1, hg, ← Module.End.genEigenspace_nat]
    exact hT.finiteDimensional_genEigenspace_nat hμ p
  have hrank :=
    hT.eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq_finrank_maxGenEigenspace
      hμ hr hiso
  filter_upwards [hconv.eventually
      (eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumBallClopens h),
    hconv.eventually (spectrum.eventually_disjoint_of_isClosed isClosed_sphere h),
    hconv.eventually hrank] with n ⟨e⟩ hn hd
  have := e.toLinearEquiv.finiteDimensional
  rw [← coe_image_spectrumBallClopens hn, ← hd]
  exact ⟨ContinuousLinearMap.finite_coe_image_of_finiteDimensional_range_rieszIdempotent,
    ContinuousLinearMap.finsum_mem_finrank_maxGenEigenspace_eq_finrank_range_rieszIdempotent⟩

end IsCompactOperator
