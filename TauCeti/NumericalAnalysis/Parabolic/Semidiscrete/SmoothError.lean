/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.WeakLaplacian
public import TauCeti.NumericalAnalysis.Parabolic.EllipticInverse
public import TauCeti.NumericalAnalysis.Parabolic.Semidiscrete.InverseError

/-!
# Semidiscrete heat error for initial data in `H² ∩ H¹₀`

Let `Ω` be a bounded open set of positive dimension with adjoint `H²` regularity, and let the
trial spaces `S h`, `0 < h < 1`, be finite-dimensional with approximation order two. Let the
initial value `v ∈ H¹₀(Ω)` also lie in `H²(Ω)`. Let `u` be the exact homogeneous heat solution
with initial value `v`, and `uₕ` the Galerkin solution on `S h` starting at the `L²` projection
of `v`. Then the error is bounded by `C h² |v|_{H²}` at all nonnegative times, uniformly in `t`.

By Green's identity, `v` is the weak solution of `-Δv = g` with `g = -Δv ∈ L²(Ω)`, so the exact
evolution starts in the range of the elliptic inverse `T`. The abstract smooth-data bound
`TauCeti.norm_semidiscrete_sub_le_sqrt_six_mul` gives the error bound `√6 ‖Tₕ - T‖ ‖Δv‖`, and
`‖Tₕ - T‖ ≤ K h²` by `TauCeti.exists_norm_sub_ellipticInverse_le`. Finally `‖Δv‖ ≤ d |v|_{H²}`.

This complements `TauCeti.exists_nonsmooth_error_le`, where the data are only square integrable
and the bound carries the factor `1 / (t + h²)`.

## Main statements

* `TauCeti.exists_smooth_error_le`: the error bound `C' h² |v|_{H²}` for `t ≥ 0`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.1, p. 41, with `r = 2`, and Lemma 3.1, p. 38, identifying the domain of the Dirichlet
  Laplacian with `H² ∩ H¹₀`.
-/

public section

open Bornology Filter MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace Topology

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

omit [NeZero d] in
/-- A function `v ∈ H¹₀(Ω)` with the same value as `ws ∈ H²(Ω)` is the weak solution of
`-Δv = -Δws`: it is the value at `-Δws` of the solution map of the Dirichlet Laplacian form pair
on `H¹₀(Ω)`. -/
private theorem eq_apply_neg_laplacianL (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hU : (dirichletLaplacianFormPair hΩ).IsSolutionMap ⊤ U) {v : W1p0 volume Ω 2}
    {ws : Wkp volume Ω 2 2} (hws : Wkp.value 2 ws = W1p.value (v : W1p volume Ω 2)) :
    v = U (-Wkp.value 0 (Wkp.laplacianL 0 ws)) := by
  have hws1 : Wkp.firstOrder 1 ws = (v : W1p volume Ω 2) :=
    W1p.value_injective (by rw [Wkp.value_firstOrder, hws])
  refine hU.eq_apply_of_mem Submodule.mem_top fun w _ ↦ ?_
  rw [dirichletLaplacianFormPair_form, dirichletLaplacianFormPair_inclusion,
    dirichletFormH1L0_apply_eq_inner, ← hws1, inner_gradient_firstOrder_eq_neg_inner_laplacianL,
    W1p0.valueL_apply, inner_neg_left]

/-- **Semidiscrete heat error for smooth initial data.** On a bounded open set of positive
dimension with adjoint `H²` regularity, a trial family of approximation order two that is
finite-dimensional for `0 < h < 1` gives the error bound `C' h² |v|_{H²}` for `0 < h < 1` and
every `t ≥ 0`. Here the initial value `v ∈ H¹₀(Ω)` has the same value as some `ws ∈ H²(Ω)`, the
exact homogeneous heat solution `u` has `u 0 = v` and is continuous at `0` in `L²(Ω)`, and the
Galerkin solution starts at the `L²` projection of `v` onto the trial space. -/
theorem exists_smooth_error_le (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω 2 C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (v : W1p0 volume Ω 2) (ws : Wkp volume Ω 2 2),
      Wkp.value 2 ws = W1p.value (v : W1p volume Ω 2) →
      ∀ u uh : ℝ → W1p0 volume Ω 2,
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u → u 0 = v →
      Tendsto (W1p0.valueL ∘ u) (𝓝[>] 0) (𝓝 (W1p0.valueL v)) →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 0 uh →
      PDE.IsPivotProjection (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) : _ →ₗ[ℝ] _) (S h)
        (W1p0.valueL v) (uh 0) →
      ∀ t ≥ 0, ‖W1p0.valueL (uh t - u t)‖ ≤ C' * h ^ 2 * Wkp.seminorm 2 2 le_rfl ws := by
  obtain ⟨K, hK, hKbound⟩ := exists_norm_sub_ellipticInverse_le hΩ hreg hS
  let P := dirichletLaplacianFormPair hΩ
  have hB : IsCoercive P.form := by
    simpa only [P, dirichletLaplacianFormPair_form] using isCoercive_dirichletFormH1L0 hΩ
  obtain ⟨α, hα, hcoer⟩ := id hB
  have hc (w : W1p0 volume Ω 2) : α * ‖w‖ ^ 2 ≤ P.energy w := by
    simpa only [CompactFormPair.energy_def, RCLike.re_to_real, pow_two, mul_assoc] using hcoer w
  have hpos (z : W1p0 volume Ω 2) : 0 ≤ P.energy z := (mul_nonneg hα.le (sq_nonneg _)).trans (hc z)
  refine ⟨√6 * K * d, by positivity, fun h hh v ws hws u uh hu hu0 hv huh hπ t ht ↦ ?_⟩
  let := hfin h hh
  obtain ⟨Uh, hUh, -⟩ := P.existsUnique_isSolutionMap hα (fun w _ ↦ hc w)
    (Submodule.isClosed_of_finiteDimensional (S h))
  let U := hB.formSolutionMap P.inclusion
  have hU : P.IsSolutionMap ⊤ U := P.isSolutionMap_top_formSolutionMap hB
  have hinc : P.inclusion = W1p0.valueL := dirichletLaplacianFormPair_inclusion hΩ
  have hform : P.form = dirichletFormH1L0 Ω := dirichletLaplacianFormPair_form hΩ
  -- `v` is the weak solution of `-Δv = g` with `g = -Δv`, so `v = U g`.
  let g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    -Wkp.value 0 (Wkp.laplacianL 0 ws)
  have hvU : v = U g := eq_apply_neg_laplacianL hΩ hU hws
  have hg : ‖g‖ ≤ d * Wkp.seminorm 2 2 le_rfl ws := by
    rw [norm_neg, Wkp.seminorm_succ_self_apply]
    simpa only [finrank_euclideanSpace_fin] using Wkp.norm_value_laplacianL_zero_le ws
  -- The exact pivot curve is `x = j ∘ u`, continuous on `[0, ∞)` and solving `T x' + x = 0`.
  have hu' : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u := by simpa only [hinc, hform]
  have huh' : IsSemidiscreteSolution P.inclusion P.form (S h) 0 uh := by simpa only [hinc, hform]
  obtain ⟨hxc, hxd, hxe⟩ := hu'.continuousOn_and_apply_deriv_add_eq hU
    (by simpa only [hinc] using hv)
  simp only [Pi.zero_apply, map_zero] at hxe
  have hx : Function.update (P.inclusion ∘ u) 0 (W1p0.valueL v) = P.inclusion ∘ u := by
    rw [← hu0, ← hinc]
    exact Function.update_eq_self 0 _
  rw [hx] at hxc hxd hxe
  have hπ' : PDE.IsPivotProjection (P.inclusion : W1p0 volume Ω 2 →ₗ[ℝ] _) (S h)
      ((P.inclusion ∘ u) 0) (uh 0) := by
    simpa only [Function.comp_apply, hu0, hinc] using hπ
  have hx0 : (P.inclusion ∘ u) 0 = P.inclusion.comp U g := by
    rw [Function.comp_apply, hu0, ContinuousLinearMap.comp_apply, ← hvU]
  have hmain := norm_semidiscrete_sub_le_sqrt_six_mul hU hUh hpos hxc hxd hxe hx0 huh' hπ' ht
  rw [Function.comp_apply, ← map_sub, hinc] at hmain
  calc
    _ ≤ √6 * ‖W1p0.valueL.comp Uh - W1p0.valueL.comp U‖ * ‖g‖ := by simpa only [hinc] using hmain
    _ ≤ √6 * (K * h ^ 2) * (d * Wkp.seminorm 2 2 le_rfl ws) := by
      gcongr
      exact hKbound h hh hU hUh
    _ = _ := by ring

end TauCeti
