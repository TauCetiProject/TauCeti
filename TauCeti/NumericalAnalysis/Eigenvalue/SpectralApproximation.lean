/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace
public import TauCeti.Analysis.Normed.Operator.Compact.SpectralProjection
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Normed.Operator.NilpotentPerturbation
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Eigenvalue errors in the spectral approximation of an operator

Let `T` be a bounded operator on a complex Banach space, and let the circle `|z - μ| = r` miss its
spectrum and enclose only finitely many eigenvalues of finite algebraic multiplicity. For an
operator `S` near `T` in norm, the eigenvalues of `S` in the disc approximate those of `T`. This
file bounds the error by the norm of `T - S` on the spectral subspace of `T` for the disc, the
range of its Riesz idempotent. In a Galerkin method this restricted norm is governed by the
approximation of the eigenfunctions, and it can be much smaller than `‖T - S‖`.

* The sum of the eigenvalues in the disc, counted with algebraic multiplicity, has an error of
  first order. If `μ` is the only eigenvalue of `T` in the disc, the arithmetic mean of the
  eigenvalues of `S` in the disc approximates `μ` to first order.
* If `μ` is the only eigenvalue of `T` in the disc and `(T - μ) ^ α` vanishes on its generalized
  eigenspace, every single eigenvalue of `S` in the disc approximates `μ` with an error of order
  `1 / α`. The least such `α` is the ascent of `T - μ`. The exponent is attained by the
  perturbation of a Jordan block.

These are the eigenvalue estimates of the Babuška–Osborn theory of the approximation of compact
operators. Both follow from one comparison: `S` on its spectral subspace is conjugate to an operator
on the spectral subspace of `T` that differs from `T` by at most a constant times the restricted
norm.

## Main results

* `ContinuousLinearMap.exists_eventually_norm_conj_restrict_range_rieszIdempotent_sub_le`: the
  comparison of `S` and `T` on their spectral subspaces.
* `ContinuousLinearMap.exists_eventually_norm_finsum_finrank_mul_sub_finsum_finrank_mul_le`: the
  error of the sum of the eigenvalues in a disc.
* `ContinuousLinearMap.exists_eventually_norm_sub_le_rpow_inv` and
  `ContinuousLinearMap.exists_eventually_norm_sub_inv_finrank_mul_finsum_le`: the errors of a single
  eigenvalue and of the arithmetic mean near an isolated eigenvalue of finite algebraic
  multiplicity.
* `IsCompactOperator.exists_eventually_norm_sub_le_rpow_inv` and
  `IsCompactOperator.exists_eventually_norm_sub_inv_finrank_mul_finsum_le`: the errors of a single
  eigenvalue and of the arithmetic mean near a nonzero eigenvalue of a compact operator.

## References

* I. Babuška, J. Osborn, *Eigenvalue problems*, in Handbook of Numerical Analysis II,
  North-Holland, 1991, 641–787.
* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorems 9.5 and 9.7, pp. 62–63.
* A. Ern, J.-L. Guermond, *Finite Elements II*, Texts in Applied Mathematics 73, Springer, 2021,
  Theorem 48.2, pp. 334–335.
-/

public section

open Filter Metric Module Topology TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

namespace ContinuousLinearMap

/-- **Comparison of nearby operators on their spectral subspaces.** Let the circle `sphere μ r` miss
the spectrum of `T`, and let `G` be the spectral subspace of `T` for the disc. For every `S` near
`T`, the restriction of `S` to its spectral subspace for the disc is conjugate to an operator on `G`
that differs from `T` by at most a constant times the norm of `T - S` on `G`. -/
theorem exists_eventually_norm_conj_restrict_range_rieszIdempotent_sub_le {T : E →L[ℂ] E} {μ : ℂ}
    {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T)) :
    ∃ c : ℝ, ∀ᶠ S : E →L[ℂ] E in 𝓝 T,
      ∃ e : (rieszIdempotent T (spectrumBallClopens T μ r)).range ≃L[ℂ]
          (rieszIdempotent S (spectrumBallClopens S μ r)).range,
        ‖e.conjContinuousAlgEquiv.symm (S.restrict (mapsTo_range_rieszIdempotent S _)) -
            T.restrict (mapsTo_range_rieszIdempotent T _)‖ ≤
          c * ‖(T - S) ∘L (rieszIdempotent T (spectrumBallClopens T μ r)).range.subtypeL‖ := by
  obtain ⟨c, hc⟩ := IsIdempotentElem.exists_eventually_norm_conj_restrict_sub_restrict_le
    (isIdempotentElem_rieszIdempotent T (spectrumBallClopens T μ r))
  refine ⟨c, ((continuousAt_rieszIdempotent_spectrumBallClopens h).eventually hc).mono
    fun S hS ↦ ?_⟩
  obtain ⟨e, he⟩ := hS (isIdempotentElem_rieszIdempotent S _)
  exact ⟨e, he T S _ _ (commute_rieszIdempotent S _)⟩

/- The next lemma and `eventually_mul_norm_sub_comp_lt` are stated for a normed space `G` and
applied to a spectral subspace. For operators on a submodule the general norm lemmas do not apply
directly: their two norm instances are not identified at instance transparency. -/

/-- The trace is bounded with respect to the operator norm. -/
private theorem exists_norm_traceCLM_le (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : G →L[ℂ] G, ‖traceCLM ℂ G A‖ ≤ C * ‖A‖ :=
  ⟨‖traceCLM ℂ G‖, norm_nonneg _, (traceCLM ℂ G).le_opNorm⟩

/-- **The sum of the eigenvalues in a disc converges to first order.** Let the circle `sphere μ r`
miss the spectrum of `T`, and let the spectral subspace `G` of `T` for the disc be finite
dimensional. For every `S` near `T`, the sums of the eigenvalues of `T` and of `S` in the disc,
counted with algebraic multiplicity, differ by at most a constant times the norm of `T - S`
on `G`. -/
theorem exists_eventually_norm_finsum_finrank_mul_sub_finsum_finrank_mul_le {T : E →L[ℂ] E} {μ : ℂ}
    {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumBallClopens T μ r)).range] :
    ∃ c : ℝ, ∀ᶠ S : E →L[ℂ] E in 𝓝 T,
      ‖∑ᶠ ν ∈ spectrum ℂ T ∩ ball μ r, (finrank ℂ (End.maxGenEigenspace (T : End ℂ E) ν) : ℂ) * ν -
          ∑ᶠ ν ∈ spectrum ℂ S ∩ ball μ r,
            (finrank ℂ (End.maxGenEigenspace (S : End ℂ E) ν) : ℂ) * ν‖ ≤
        c * ‖(T - S) ∘L (rieszIdempotent T (spectrumBallClopens T μ r)).range.subtypeL‖ := by
  obtain ⟨c, hc⟩ := exists_eventually_norm_conj_restrict_range_rieszIdempotent_sub_le h
  set G := (rieszIdempotent T (spectrumBallClopens T μ r)).range
  obtain ⟨C, hC₀, hC⟩ := exists_norm_traceCLM_le G
  refine ⟨C * c, ?_⟩
  filter_upwards [hc, spectrum.eventually_disjoint_of_isClosed isClosed_sphere h] with S ⟨e, he⟩ hS
  have := e.toLinearEquiv.finiteDimensional
  -- Both sums are traces, and the trace does not change under conjugation by `e`.
  rw [← image_coe_spectrumBallClopens h, ← image_coe_spectrumBallClopens hS,
    ← trace_restrict_range_rieszIdempotent_eq_finsum_finrank_mul,
    ← trace_restrict_range_rieszIdempotent_eq_finsum_finrank_mul, norm_sub_rev,
    ← toLinearMap_restrict, ← toLinearMap_restrict,
    ← e.symm.trace_conjContinuousAlgEquiv (S.restrict _), ← traceCLM_apply, ← traceCLM_apply,
    ← map_sub, mul_assoc]
  exact (hC _).trans (mul_le_mul_of_nonneg_left he hC₀)

omit [CompleteSpace E] in
/-- The norm of `(T - S) ∘ ι` is small for `S` near `T`. -/
private theorem eventually_mul_norm_sub_comp_lt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (T : E →L[ℂ] E) (ι : G →L[ℂ] E) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ S : E →L[ℂ] E in 𝓝 T, c * ‖(T - S) ∘L ι‖ < δ := by
  have : Continuous fun S : E →L[ℂ] E ↦ c * ‖(T - S) ∘L ι‖ := by fun_prop
  exact this.continuousAt.eventually_lt_const (by simpa using hδ)

omit [CompleteSpace E] in
/-- If `(T - μ) ^ n` vanishes on an invariant subspace `G`, so does the `n`-th power of the
restriction of `T` to `G` minus `μ`. -/
private theorem restrict_sub_smul_one_pow_eq_zero {T : E →L[ℂ] E} {G : Submodule ℂ E} {μ : ℂ}
    {n : ℕ} (hG : ∀ x ∈ G, T x ∈ G)
    (hn : G ≤ LinearMap.ker (((T - μ • 1 : E →L[ℂ] E) : End ℂ E) ^ n)) :
    (T.restrict hG - μ • 1) ^ n = 0 := by
  have hcoe (k : ℕ) (x : G) :
      (((T.restrict hG - μ • 1) ^ k) x : E) = ((T - μ • 1) ^ k) x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => simp [pow_succ, ih]
  ext x
  have hx := hn x.property
  rw [← toLinearMap_pow] at hx
  exact (hcoe n x).trans hx

/-- **The error of an eigenvalue near an isolated eigenvalue.** Let `μ` be the only point of the
spectrum of `T` in the closed disc `closedBall μ r`, of finite algebraic multiplicity, and let
`(T - μ) ^ α` vanish on the generalized eigenspace `G` of `μ`. For every `S` near `T`, each spectral
value `ν` of `S` in the open disc satisfies `‖μ - ν‖ ≤ c ‖(T - S)|_G‖ ^ (1 / α)`, with a constant
`c` independent of `S` and `ν`. -/
theorem exists_eventually_norm_sub_le_rpow_inv {T : E →L[ℂ] E} {μ : ℂ} {r : ℝ}
    (hiso : spectrum ℂ T ∩ closedBall μ r = {μ})
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumBallClopens T μ r)).range] {α : ℕ}
    (hα : End.maxGenEigenspace (T : End ℂ E) μ ≤
      LinearMap.ker (((T - μ • 1 : E →L[ℂ] E) : End ℂ E) ^ α)) :
    ∃ c : ℝ, ∀ᶠ S : E →L[ℂ] E in 𝓝 T, ∀ ν ∈ spectrum ℂ S ∩ ball μ r,
      ‖μ - ν‖ ≤ c * ‖(T - S) ∘L (End.maxGenEigenspace (T : End ℂ E) μ).subtypeL‖ ^ (α : ℝ)⁻¹ := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, by simp [ball_eq_empty.2 hr]⟩
  have h := disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso
  obtain ⟨c, hc⟩ := exists_eventually_norm_conj_restrict_range_rieszIdempotent_sub_le h
  rw [← range_rieszIdempotent_eq_maxGenEigenspace T _
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso] at hα ⊢
  set G := (rieszIdempotent T (spectrumBallClopens T μ r)).range
  set A : G →L[ℂ] G := T.restrict (mapsTo_range_rieszIdempotent T _)
  have hN : (A - μ • 1) ^ α = 0 := restrict_sub_smul_one_pow_eq_zero _ hα
  obtain ⟨K, hK₀, hK⟩ := exists_eventually_norm_le_rpow_inv_of_pow_eq_zero hN
  obtain ⟨δ, hδ, hKδ⟩ := Metric.eventually_nhds_iff.1 hK
  refine ⟨K * |c| ^ (α : ℝ)⁻¹, ?_⟩
  filter_upwards [hc, eventually_mul_norm_sub_comp_lt T G.subtypeL c hδ,
    spectrum.eventually_disjoint_of_isClosed isClosed_sphere h] with S ⟨e, he⟩ hSδ hS ν hν
  have := e.toLinearEquiv.finiteDimensional
  -- Transport an eigenvector of `S` in its spectral subspace to `G`.
  rw [← image_coe_spectrumBallClopens hS] at hν
  obtain ⟨ν, hν, rfl⟩ := hν
  obtain ⟨x, hx⟩ := (hasEigenvalue_restrict_range_rieszIdempotent S _ hν).exists_hasEigenvector
  set B : G →L[ℂ] G :=
    e.conjContinuousAlgEquiv.symm (S.restrict (mapsTo_range_rieszIdempotent S _))
  have hBx : (B - μ • 1) (e.symm x) = ((ν : ℂ) - μ) • e.symm x := by
    have : S.restrict (mapsTo_range_rieszIdempotent S _) x = (ν : ℂ) • x := hx.apply_eq_smul
    simp [B, this, sub_smul]
  have hBA : B - μ • 1 - (A - μ • 1) = B - A := sub_sub_sub_cancel_right _ _ _
  have hB := hKδ (y := B - μ • 1) (by rw [dist_eq_norm, hBA]; exact he.trans_lt hSδ) _ _
    (e.symm.map_ne_zero_iff.2 hx.2) hBx
  rw [hBA] at hB
  rw [norm_sub_rev, mul_assoc, ← Real.mul_rpow (abs_nonneg c) (opNorm_nonneg _)]
  refine hB.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (opNorm_nonneg _) (he.trans ?_)
    (by positivity)) hK₀)
  exact mul_le_mul_of_nonneg_right (le_abs_self c) (opNorm_nonneg _)

/-- **The mean of the eigenvalues near an isolated eigenvalue.** Let `μ` be the only point of the
spectrum of `T` in the closed disc `closedBall μ r`, of finite algebraic multiplicity, with
generalized eigenspace `G`. For every `S` near `T`, the arithmetic mean of the eigenvalues of `S` in
the open disc, counted with algebraic multiplicity, differs from `μ` by at most a constant times the
norm of `T - S` on `G`. -/
theorem exists_eventually_norm_sub_inv_finrank_mul_finsum_le {T : E →L[ℂ] E} {μ : ℂ} {r : ℝ}
    (hr : 0 < r) (hiso : spectrum ℂ T ∩ closedBall μ r = {μ})
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumBallClopens T μ r)).range] :
    ∃ c : ℝ, ∀ᶠ S : E →L[ℂ] E in 𝓝 T,
      ‖μ - (finrank ℂ (End.maxGenEigenspace (T : End ℂ E) μ) : ℂ)⁻¹ *
          ∑ᶠ ν ∈ spectrum ℂ S ∩ ball μ r,
            (finrank ℂ (End.maxGenEigenspace (S : End ℂ E) ν) : ℂ) * ν‖ ≤
        c * ‖(T - S) ∘L (End.maxGenEigenspace (T : End ℂ E) μ).subtypeL‖ := by
  have hK : ∀ x : spectrum ℂ T, x ∈ spectrumBallClopens T μ r ↔ (x : ℂ) = μ :=
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso
  have hG := range_rieszIdempotent_eq_maxGenEigenspace T _ hK
  obtain ⟨c, hc⟩ := exists_eventually_norm_finsum_finrank_mul_sub_finsum_finrank_mul_le
    (disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso)
  rw [hG, spectrum_inter_ball_eq_singleton_of_inter_closedBall_eq_singleton hr hiso] at hc
  simp only [finsum_mem_singleton] at hc
  -- The multiplicity `m` of `μ` is not zero, since `μ` is a spectral value.
  have hm : (finrank ℂ (End.maxGenEigenspace (T : End ℂ E) μ) : ℂ) ≠ 0 := by
    have hfin : FiniteDimensional ℂ (End.maxGenEigenspace (T : End ℂ E) μ) := hG ▸ ‹_›
    rw [Nat.cast_ne_zero, Ne, Submodule.finrank_eq_zero, ← hG, range_rieszIdempotent_eq_bot_iff]
    intro hbot
    have := (hK ⟨μ, (hiso.superset rfl).1⟩).2 rfl
    rw [hbot] at this
    exact this
  set m : ℂ := (finrank ℂ (End.maxGenEigenspace (T : End ℂ E) μ) : ℂ)
  refine ⟨‖m⁻¹‖ * c, hc.mono fun S hS ↦ ?_⟩
  have hsplit (z : ℂ) : μ - m⁻¹ * z = m⁻¹ * (m * μ - z) := by
    rw [mul_sub, inv_mul_cancel_left₀ hm]
  rw [hsplit, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hS (norm_nonneg _)

end ContinuousLinearMap

namespace IsCompactOperator

variable {T : E →L[ℂ] E}

/-- **The eigenvalue error and the ascent.** Let `μ ≠ 0` be the only point of the spectrum of a
compact operator `T` in the closed disc `closedBall μ r`, and let `(T - μ) ^ α` vanish on the
generalized eigenspace `G` of `μ`; the least such `α` is the ascent of `T - μ`. For every operator
`S` near `T` in norm, compact or not, each spectral value `ν` of `S` in the open disc satisfies
`‖μ - ν‖ ≤ c ‖(T - S)|_G‖ ^ (1 / α)`, with a constant `c` independent of `S` and `ν`. -/
theorem exists_eventually_norm_sub_le_rpow_inv (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0)
    {r : ℝ} (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) {α : ℕ}
    (hα : End.maxGenEigenspace (T : End ℂ E) μ ≤
      LinearMap.ker (((T - μ • 1 : E →L[ℂ] E) : End ℂ E) ^ α)) :
    ∃ c : ℝ, ∀ᶠ S : E →L[ℂ] E in 𝓝 T, ∀ ν ∈ spectrum ℂ S ∩ ball μ r,
      ‖μ - ν‖ ≤ c * ‖(T - S) ∘L (End.maxGenEigenspace (T : End ℂ E) μ).subtypeL‖ ^ (α : ℝ)⁻¹ := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, by simp [ball_eq_empty.2 hr]⟩
  have := hT.finiteDimensional_range_rieszIdempotent hμ
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso
  exact ContinuousLinearMap.exists_eventually_norm_sub_le_rpow_inv hiso hα

/-- **The arithmetic mean of the approximate eigenvalues.** Let `μ ≠ 0` be the only point of the
spectrum of a compact operator `T` in the closed disc `closedBall μ r`, with generalized eigenspace
`G`. For every operator `S` near `T` in norm, compact or not, the arithmetic mean of the eigenvalues
of `S` in the open disc, counted with algebraic multiplicity, differs from `μ` by at most a constant
times the norm of `T - S` on `G`. The exponent is `1`, whatever the ascent of `T - μ`. -/
theorem exists_eventually_norm_sub_inv_finrank_mul_finsum_le (hT : IsCompactOperator T) {μ : ℂ}
    (hμ : μ ≠ 0) {r : ℝ} (hr : 0 < r) (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) :
    ∃ c : ℝ, ∀ᶠ S : E →L[ℂ] E in 𝓝 T,
      ‖μ - (finrank ℂ (End.maxGenEigenspace (T : End ℂ E) μ) : ℂ)⁻¹ *
          ∑ᶠ ν ∈ spectrum ℂ S ∩ ball μ r,
            (finrank ℂ (End.maxGenEigenspace (S : End ℂ E) ν) : ℂ) * ν‖ ≤
        c * ‖(T - S) ∘L (End.maxGenEigenspace (T : End ℂ E) μ).subtypeL‖ :=
  have := hT.finiteDimensional_range_rieszIdempotent hμ
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso
  ContinuousLinearMap.exists_eventually_norm_sub_inv_finrank_mul_finsum_le hr hiso

end IsCompactOperator
