/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.LocalUniformBound
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Normed.Operator.CompactFamily
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Division by the gradient near a nondegenerate critical point

Let `Φ p` be a family of real functions on a finite-dimensional space with a common nondegenerate
critical point `x₀`, for `p` in a compact set of parameters. Near `x₀` the displacement `x - x₀`
is a combination `∑ᵢ ∂ᵢ(Φ p)(x) vᵢ(p, x)` of the partial derivatives of `Φ p`, with regular
coefficients `vᵢ` (`ContDiff.exists_sum_fderiv_smul_eq_smul_sub`): Hadamard's factorization writes
`D(Φ p)(x) = M(p, x)(x - x₀)`, and `M(p, x)` is invertible near `x₀`. So every function vanishing
at `x₀` is, near `x₀`, a combination of the partial derivatives of `Φ p`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Section 7.7.
-/

public section

open Metric Module Set
open scoped ContDiff

variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [Fintype ι]

/-- **Division by the gradient.** Let `x₀` be a common nondegenerate critical point of the functions
`Φ p`, for `p` in a compact set `T`, where `Φ` is jointly `C^(n + 2)`, and let `b` be a basis. On
every small enough ball around `x₀` there are `C^n` fields `v i p` with
`∑ i, ∂ᵢ(Φ p)(x) • v i p x = x - x₀`. They extend by a cutoff `ψ` to the whole space, vanish off a
slightly larger ball, and have derivatives bounded uniformly in `p ∈ T`. -/
theorem ContDiff.exists_sum_fderiv_smul_eq_smul_sub (b : Basis ι ℝ E) {n : ℕ∞} {Φ : P → E → ℝ}
    (hΦ : ContDiff ℝ (n + 1 + 1) fun q : P × E ↦ Φ q.1 q.2) {T : Set P} (hT : IsCompact T)
    {x₀ : E} (hcrit : ∀ p ∈ T, fderiv ℝ (Φ p) x₀ = 0)
    (hinv : ∀ p ∈ T, (fderiv ℝ (fderiv ℝ (Φ p)) x₀).IsInvertible) :
    ∃ ρ > 0, ∀ r < ρ, ∃ r' < ρ, ∃ (v : ι → P → E → E) (ψ : E → ℝ),
      (∀ i, ∀ p ∈ T, ContDiff ℝ n (v i p)) ∧ (∀ i p, ∀ x ∉ closedBall x₀ r', v i p x = 0) ∧
      (∀ i, ∀ m : ℕ, m ≤ n →
        ∃ B, 0 ≤ B ∧ ∀ p ∈ T, ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (v i p) x‖ ≤ B) ∧
      (∀ x ∈ closedBall x₀ r, ψ x = 1) ∧
      ∀ p ∈ T, ∀ x, ∑ i, fderiv ℝ (Φ p) x (b i) • v i p x = ψ x • (x - x₀) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  obtain ⟨M, hM, hMx₀, hgrad⟩ := hΦ.exists_contDiff_fderiv_sub_eq_apply x₀
  obtain ⟨U, hU, V, hV, _, _, hUV⟩ := hT.exists_mem_nhdsSet_isInvertible_norm_inverse_le M x₀
    (fun _ _ ↦ hM.continuous.continuousAt) fun p hp ↦ by rw [hMx₀ p]; exact hinv p hp
  obtain ⟨u, hu, hTu, huU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  have hinvM (p) (hp : p ∈ u) (x) (hx : x ∈ ball x₀ ρ) : (M (p, x)).IsInvertible :=
    (hUV p (huU hp) x (hρV hx)).1
  refine ⟨ρ, hρ, fun r hr ↦ ?_⟩
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  obtain ⟨ψ, hψ, -, hψ1, -, hψr'⟩ :=
    (isCompact_closedBall x₀ r).exists_contDiff_cutoff_eventuallyEq_one isOpen_ball
      (closedBall_subset_ball hrr')
  -- The fields are the cut-off inverse of `M` applied to the coordinate functionals.
  let v : ι → P → E → E := fun i p x ↦
    ψ x • (M (p, x)).inverse (LinearMap.toContinuousLinearMap (b.coord i))
  have hv (i) : ContDiffOn ℝ n (Function.uncurry (v i)) (u ×ˢ univ) := by
    refine TauCeti.contDiffOn_smul_of_tsupport_subset (χ := fun q : P × E ↦ ψ q.2)
      (f := fun q ↦ (M q).inverse (LinearMap.toContinuousLinearMap (b.coord i)))
      (U := univ ×ˢ ball x₀ r')
      ((hψ.of_le (mod_cast le_top)).comp contDiff_snd).contDiffOn (fun q hq ↦ ?_)
      (isOpen_univ.prod isOpen_ball)
      ((tsupport_comp_subset_preimage ψ continuous_snd).trans fun _ h ↦ ⟨mem_univ _, hψr' h⟩)
    have hinvq : ContDiffAt ℝ n (fun q ↦ (M q).inverse) q :=
      (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse
        (hinvM q.1 hq.1.1 q.2 (ball_subset_ball hr'.le hq.2.2))).comp q hM.contDiffAt
    exact (hinvq.clm_apply contDiffAt_const).contDiffWithinAt
  have hψ0 (x) (hx : x ∉ ball x₀ r') : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψr' h)
  have hv0 (i p) (x) (hx : x ∉ closedBall x₀ r') : v i p x = 0 := by
    simp only [v, hψ0 x fun h ↦ hx (ball_subset_closedBall h), zero_smul]
  refine ⟨r', hr', v, ψ, fun i p hp ↦ contDiffOn_univ.1 ((hv i).curry_right (hTu hp)), hv0,
    fun i m hm ↦ ?_, fun x hx ↦ (hψ1 x hx).self_of_nhds, fun p hp x ↦ ?_⟩
  · exact ((hv i).of_le (mod_cast hm)).exists_nonneg_bound_iteratedFDeriv_uncurry_of_forall_notMem
      (hu.prod isOpen_univ) hT (isCompact_closedBall x₀ r') (prod_mono hTu (subset_univ _))
      fun p _ ↦ hv0 i p
  · by_cases hx : x ∈ ball x₀ r'
    · have hMinv : (M (p, x)).inverse (fderiv ℝ (Φ p) x) = x - x₀ :=
        (hinvM p (hTu hp) x (ball_subset_ball hr'.le hx)).inverse_apply_eq.2
          (by rw [← hgrad p x, hcrit p hp, sub_zero])
      rw [← hMinv, ← b.sum_apply_smul_coord_toContinuousLinearMap (fderiv ℝ (Φ p) x), map_sum,
        Finset.smul_sum, b.sum_apply_smul_coord_toContinuousLinearMap]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; exact smul_comm _ _ _
    · simp only [v, hψ0 x hx, zero_smul, smul_zero, Finset.sum_const_zero]
