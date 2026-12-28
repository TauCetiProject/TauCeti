/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.ClusterSpace
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
public import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace
import TauCeti.Analysis.Normed.Algebra.Spectrum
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
operator near `T` for the disc has dimension `finrank (maxGenEigenspace T μ)`. Since this
dimension is finite (`IsCompactOperator.finiteDimensional_range_rieszIdempotent`), the spectral
subspace of a nearby operator `S` is the sum of its algebraic eigenspaces for its finitely many
spectral values in the disc (`ContinuousLinearMap.range_rieszIdempotent_eq_iSup_maxGenEigenspace`).
This conserves algebraic multiplicity
(`IsCompactOperator.eventually_sum_finrank_maxGenEigenspace_eq`): the algebraic multiplicities of
the spectral values of `S` in the disc add up to that of `μ`. This is the multiplicity statement
of the Babuška–Osborn spectral approximation theory for norm-convergent approximations of a
compact operator.

The algebraic eigenspaces converge too, at a rate that involves `T - S` only on
`maxGenEigenspace T μ`: the gap between this space and the sum of the algebraic eigenspaces of `S`
in the disc is at most a constant times the norm of the restriction of `T - S`
(`IsCompactOperator.exists_eventually_gap_maxGenEigenspace_clusterSpace_le`).

## References

* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4 and VII.7.
* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorems 9.1 and 9.3.
* A. Ern, J.-L. Guermond, *Finite Elements II*, Texts in Applied Mathematics 73, Springer, 2021,
  Theorem 48.1.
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
  obtain ⟨q, hq⟩ := hT.exists_forall_maxGenEigenspace_eq_ker_pow hμ
  exact (hp _ (le_max_left p q)).1.trans (hq _ (le_max_right p q)).symm

/-- The Riesz idempotent of a nonzero point of the spectrum of a compact operator has finite
rank. -/
theorem finiteDimensional_range_rieszIdempotent (hT : IsCompactOperator T) {μ : ℂ}
    (hμ : μ ≠ 0) {K : Clopens (spectrum ℂ T)} (hK : ∀ x : spectrum ℂ T, x ∈ K ↔ (x : ℂ) = μ) :
    FiniteDimensional ℂ (rieszIdempotent T K).range := by
  rw [hT.range_rieszIdempotent_eq_maxGenEigenspace hμ hK]
  exact hT.finiteDimensional_maxGenEigenspace hμ

open Metric Set in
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
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso]
  exact TauCeti.eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq
    (disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso)

open Metric Set in
/-- **Conservation of algebraic multiplicity.** Let `μ ≠ 0` be the only point of the spectrum of a
compact operator `T` in the closed disc `closedBall μ r`. Every operator `S` near `T` in norm has
only finitely many spectral values in the open disc `ball μ r`, and the dimensions of their
algebraic eigenspaces `maxGenEigenspace S ν` add up to that of `maxGenEigenspace T μ`. The
operators `S` need not be compact. -/
theorem eventually_sum_finrank_maxGenEigenspace_eq (hT : IsCompactOperator T) {μ : ℂ}
    (hμ : μ ≠ 0) {r : ℝ} (hr : 0 < r) (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) :
    ∀ᶠ S : E →L[ℂ] E in 𝓝 T, (spectrum ℂ S ∩ ball μ r).Finite ∧
      ∑ᶠ ν ∈ spectrum ℂ S ∩ ball μ r,
          Module.finrank ℂ (Module.End.maxGenEigenspace (S : E →ₗ[ℂ] E) ν) =
        Module.finrank ℂ (Module.End.maxGenEigenspace (T : E →ₗ[ℂ] E) μ) := by
  have h := disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso
  have := hT.finiteDimensional_range_rieszIdempotent hμ
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso
  filter_upwards [spectrum.eventually_disjoint_of_isClosed isClosed_sphere h,
    TauCeti.eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumBallClopens h,
    hT.eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq_finrank_maxGenEigenspace hμ
      hr hiso] with S hS ⟨e⟩ hrank
  have := e.toLinearEquiv.finiteDimensional
  rw [← image_coe_spectrumBallClopens hS,
    ← ContinuousLinearMap.finrank_range_rieszIdempotent_eq_finsum_finrank_maxGenEigenspace, hrank]
  exact ⟨(ContinuousLinearMap.finite_of_finiteDimensional_range_rieszIdempotent S _).image _, rfl⟩

open Metric Set in
/-- **The gap between generalized eigenspaces.** Let `μ ≠ 0` be the only point of the spectrum of a
compact operator `T` in the closed disc `closedBall μ r`, and let `G` be its generalized eigenspace.
For every operator `S` near `T` in norm, the gap between `G` and the cluster space of `S` for the
open disc `ball μ r`, the sum of the generalized eigenspaces of `S` for its spectral values there,
is at most a constant times the norm of `T - S` on `G`. The operators `S` need not be compact. -/
theorem exists_eventually_gap_maxGenEigenspace_clusterSpace_le (hT : IsCompactOperator T) {μ : ℂ}
    (hμ : μ ≠ 0) {r : ℝ} (hr : 0 < r) (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) :
    ∃ c : ℝ, ∀ᶠ S : E →L[ℂ] E in 𝓝 T,
      (Module.End.maxGenEigenspace (T : E →ₗ[ℂ] E) μ).gap (S.clusterSpace (ball μ r)) ≤
        c * ‖(T - S) ∘L (Module.End.maxGenEigenspace (T : E →ₗ[ℂ] E) μ).subtypeL‖ := by
  have h := disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso
  have := hT.finiteDimensional_maxGenEigenspace hμ
  rw [← hT.range_rieszIdempotent_eq_maxGenEigenspace hμ
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso,
    spectrumBallClopens_def] at this
  have hball : spectrum ℂ T ∩ ball μ r = {μ} := by
    refine (inter_subset_inter_right _ ball_subset_closedBall).trans_eq hiso |>.antisymm ?_
    exact singleton_subset_iff.2 ⟨(hiso.ge rfl).1, mem_ball_self hr⟩
  rw [← ContinuousLinearMap.clusterSpace_eq_maxGenEigenspace hball]
  exact ContinuousLinearMap.exists_eventually_gap_clusterSpace_le
    (h.mono_left frontier_ball_subset_sphere)

end IsCompactOperator
