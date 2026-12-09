/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.NumericalAnalysis.Galerkin.QuasiOptimality
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Pointwise convergence of discrete solution operators is norm convergence

Let `P` be a real compact form pair, with compact injective inclusion `j : V → H` and bounded
symmetric form `a` on `V`, which is coercive: `α ‖u‖² ≤ a(u, u)` with `α > 0`. Let `S₀` be its
solution map on `V` and `Sᵢ` its solution maps on a family of subspaces `Lᵢ` of `V`
(`TauCeti.CompactFormPair.IsSolutionMap`). The solution operators `T = j ∘ S₀` and `Tᵢ = j ∘ Sᵢ`
on `H` are the objects whose spectra are compared in the spectral approximation of the
variational eigenproblem: the eigenvalues of `T` are the reciprocals of the eigenvalues of the
pair, and those of `Tᵢ` the reciprocals of the Ritz values on `Lᵢ`.

This file proves that pointwise convergence `Tᵢ f → T f` for every `f ∈ H` already forces
convergence in operator norm, `‖T - Tᵢ‖ → 0`
(`TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply`). The subspaces `Lᵢ` are arbitrary;
no density, nestedness or finite dimensionality is assumed. In fact the solution maps themselves
converge in the operator norm of `H →L[ℝ] V`, and this is equivalent to the pointwise convergence
of the `Tᵢ` (`TauCeti.CompactFormPair.tendsto_iff_forall_tendsto_inclusion_apply`).

The argument runs as follows.
* The energy of the error `S₀ f - Sᵢ f` is `⟪f, (T - Tᵢ) f⟫`, so `Tᵢ f → T f` in `H` gives
  `Sᵢ f → S₀ f` in `V` (`TauCeti.CompactFormPair.tendsto_apply_of_tendsto_inclusion_apply`).
* By Céa's lemma, `‖S₀ f - Sᵢ f‖ ≤ √(‖a‖ / α) dist(S₀ f, Lᵢ)`
  (`TauCeti.CompactFormPair.norm_solutionMap_sub_le_infDist`). The distance to `Lᵢ` is the norm
  of the orthogonal projection `Aᵢ` onto the orthogonal complement of the closure of `Lᵢ`.
* The `Aᵢ` have norm at most `1` and tend to zero pointwise on the range of `S₀`, which is
  dense, hence on all of `V`. Since `S₀ : H → V` is compact, `‖Aᵢ ∘ S₀‖ → 0`, and therefore
  `‖S₀ - Sᵢ‖ → 0`.

## Main results

* `TauCeti.CompactFormPair.tendsto_iff_forall_tendsto_inclusion_apply`: `Sᵢ → S₀` in operator
  norm if and only if `j (Sᵢ f) → j (S₀ f)` for every `f`.
* `TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply`: pointwise convergence of the solution
  operators `Tᵢ` implies `‖T - Tᵢ‖ → 0`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Proposition 7.6, pp. 50–51 (stated there with the hypothesis on the energy projections
  instead of on the `Tᵢ`).
-/

public section

open Filter Metric Topology
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- **Céa's lemma for solution maps.** For a coercive pair, `α ‖u‖² ≤ a(u, u)` with `α > 0`,
the solution map `S` on a subspace `L` is quasi-optimal:
`‖S₀ f - S f‖ ≤ √(‖a‖ / α) * dist(S₀ f, L)`. -/
theorem norm_solutionMap_sub_le_infDist (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) :
    ‖S₀ f - S f‖ ≤ √(‖P.form‖ / α) * infDist (S₀ f) (L : Set V) :=
  -- Over `ℝ`, `starRingEnd ℝ` is definitionally `RingHom.id ℝ`, so `P.form` is a real bilinear
  -- form `V →L[ℝ] StrongDual ℝ V`.
  ContinuousLinearMap.norm_sub_le_of_coercive_of_symm (P.form : V →L[ℝ] StrongDual ℝ V) L hα
    (fun v ↦ (hcoer v).trans_eq (by rw [energy_def, RCLike.re_to_real]))
    (fun v w ↦ (P.hermitian v w).trans (star_trivial _)) (uh := ⟨S f, h.apply_mem f⟩)
    fun w ↦ P.form_solutionMap_sub_eq_zero h₀ h f w.property

/-- For a coercive pair, if the solution operators converge at `f`, `j (Sᵢ f) → j (S₀ f)` in
`H`, then the solution maps converge at `f` in `V`: `Sᵢ f → S₀ f`. -/
theorem tendsto_apply_of_tendsto_inclusion_apply (P : CompactFormPair ℝ V H) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i)) {f : H}
    (hf : Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f)))) :
    Tendsto (fun i ↦ S i f) l (𝓝 (S₀ f)) := by
  have hj : Tendsto (fun i ↦ ‖P.inclusion (S₀ f - S i f)‖) l (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hf
  -- `α ‖S₀ f - Sᵢ f‖² ≤ a(S₀ f - Sᵢ f, S₀ f - Sᵢ f) = ⟪f, j (S₀ f - Sᵢ f)⟫`.
  have hsq : Tendsto (fun i ↦ ‖S₀ f - S i f‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero (g := fun i ↦ ‖f‖ / α * ‖P.inclusion (S₀ f - S i f)‖)
      (fun _ ↦ by positivity) (fun i ↦ ?_) (by simpa using hj.const_mul (‖f‖ / α))
    have hle := (hcoer (S₀ f - S i f)).trans_eq (P.energy_solutionMap_sub_eq_inner h₀ (hS i) f)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith [real_inner_le_norm f (P.inclusion (S₀ f - S i f))]
  have hnorm : Tendsto (fun i ↦ ‖S₀ f - S i f‖) l (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev] using hnorm

variable [CompleteSpace V] [CompleteSpace H]

/-- **Norm convergence of solution maps.** For a coercive pair on Hilbert spaces, the solution
maps `Sᵢ` on arbitrary subspaces `Lᵢ` converge to the solution map `S₀` on `V` in the operator
norm of `H →L[ℝ] V` if and only if the solution operators converge pointwise in `H`:
`j (Sᵢ f) → j (S₀ f)` for every `f`. -/
theorem tendsto_iff_forall_tendsto_inclusion_apply (P : CompactFormPair ℝ V H) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} {S : ι → H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (hS : ∀ i, P.IsSolutionMap (L i) (S i)) :
    Tendsto S l (𝓝 S₀) ↔
      ∀ f, Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f))) := by
  refine ⟨fun h f ↦ ((P.inclusion.comp (ContinuousLinearMap.apply ℝ V f)).continuous.tendsto
    S₀).comp h, fun hpt ↦ ?_⟩
  have hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form) :=
    InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive P.form hα
      fun u ↦ (hcoer u).trans_eq (energy_def P u)
  -- `A i` is the orthogonal projection onto the complement of the closure of `L i`; it measures
  -- the distance to `L i` and kills `L i`.
  let A : ι → V →L[ℝ] V := fun i ↦ (L i).topologicalClosureᗮ.starProjection
  have hA : ∀ i, ‖A i‖ ≤ 1 := fun i ↦ Submodule.starProjection_norm_le _
  have hAS : ∀ f, Tendsto (fun i ↦ A i (S₀ f)) l (𝓝 0) := fun f ↦ by
    have hconv := tendsto_iff_norm_sub_tendsto_zero.mp
      (P.tendsto_apply_of_tendsto_inclusion_apply hα hcoer h₀ hS (hpt f))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (by simpa [norm_sub_rev] using hconv)
    have hzero : A i (S i f) = 0 := Submodule.starProjection_orthogonal_apply_eq_zero
      ((L i).le_topologicalClosure ((hS i).apply_mem f))
    calc ‖A i (S₀ f)‖ = ‖A i (S₀ f - S i f)‖ := by rw [map_sub, hzero, sub_zero]
      _ ≤ ‖S₀ f - S i f‖ := Submodule.norm_starProjection_apply_le _ _
  -- The `A i` are uniformly bounded and tend to zero on the dense range of `S₀`.
  have hAall : ∀ u, Tendsto (fun i ↦ A i u) l (𝓝 0) := fun u ↦ by
    simpa using ContinuousLinearMap.tendsto_apply_of_dense (h₀.denseRange hB) (g := 0)
      (Eventually.of_forall hA) (by rintro _ ⟨f, rfl⟩; simpa using hAS f) u
  have hcomp := ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator hA hAall S₀
    (h₀.isCompactOperator hB)
  have hbound : ∀ i, ‖S i - S₀‖ ≤ √(‖P.form‖ / α) * ‖A i ∘L S₀‖ := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ by
      have hdist : infDist (S₀ f) (L i : Set V) ≤ ‖A i (S₀ f)‖ := by
        rw [← infDist_closure, ← Submodule.topologicalClosure_coe]
        refine (infDist_le_dist_of_mem
          ((L i).topologicalClosure.starProjection_apply_mem (S₀ f))).trans_eq ?_
        simp only [A, dist_eq_norm, Submodule.starProjection_orthogonal', sub_apply,
          one_apply_eq_self]
      calc ‖(S i - S₀) f‖ = ‖S₀ f - S i f‖ := by
            rw [sub_apply, norm_sub_rev]
        _ ≤ √(‖P.form‖ / α) * infDist (S₀ f) (L i : Set V) :=
            P.norm_solutionMap_sub_le_infDist hα hcoer h₀ (hS i) f
        _ ≤ √(‖P.form‖ / α) * (‖A i ∘L S₀‖ * ‖f‖) := by
            gcongr
            exact hdist.trans ((A i ∘L S₀).le_opNorm f)
        _ = √(‖P.form‖ / α) * ‖A i ∘L S₀‖ * ‖f‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hcomp).const_mul √(‖P.form‖ / α))

/-- **Pointwise convergence of the solution operators is norm convergence** (Boffi, Proposition
7.6). For a coercive pair on Hilbert spaces with solution maps `S₀` on `V` and `Sᵢ` on arbitrary
subspaces `Lᵢ`, if `Tᵢ f → T f` in `H` for every `f`, where `T = j ∘ S₀` and `Tᵢ = j ∘ Sᵢ`,
then `‖T - Tᵢ‖ → 0`. -/
theorem tendsto_norm_of_tendsto_apply (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} {S₀ : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hpt : ∀ f, Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f)))) :
    Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0) := by
  have h := (((ContinuousLinearMap.compL ℝ H V H) P.inclusion).continuous.tendsto S₀).comp
    ((P.tendsto_iff_forall_tendsto_inclusion_apply hα hcoer h₀ hS).mpr hpt)
  simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp h

end CompactFormPair

end TauCeti
