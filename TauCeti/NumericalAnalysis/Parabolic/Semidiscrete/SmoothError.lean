/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.LaplacianForm
public import TauCeti.NumericalAnalysis.Parabolic.EllipticInverse
public import TauCeti.NumericalAnalysis.Parabolic.Semidiscrete.InverseError

/-!
# Semidiscrete heat error for initial data in `H² ∩ H¹₀`

Let `Ω` be a bounded open set with adjoint `H²` regularity, and let the trial spaces `S h`,
`0 < h < 1`, have approximation order two; they need not be finite-dimensional or closed. Let the
initial value `v ∈ H¹₀(Ω)` also lie in `H²(Ω)`. Let `u` be the exact homogeneous heat solution
with initial value `v`, and `uₕ` the Galerkin solution on `S h` starting at the `L²` projection
of `v`. Then the error is bounded by `C h² |v|_{H²}` at all nonnegative times, uniformly in `t`.
The constant `C` depends on the trial spaces only through their approximation constant.

By Green's identity, `v` is the weak solution of `-Δv = g` with `g = -Δv ∈ L²(Ω)`
(`TauCeti.CompactFormPair.IsSolutionMap.eq_apply_neg_laplacianL`), so the exact evolution starts
in the range of the elliptic inverse `T`. The abstract smooth-data bound
`TauCeti.norm_semidiscrete_sub_le_sqrt_six_mul` gives the error bound `√6 ‖Tₕ - T‖ ‖Δv‖`, and
`‖Tₕ - T‖ ≤ K h²` by `TauCeti.exists_norm_sub_ellipticInverse_le`. Finally `‖Δv‖ ≤ d |v|_{H²}`.

The discrete elliptic inverse `Tₕ` is that of the closure of `S h`: a semidiscrete solution and a
pivot projection on a trial space are also ones on its closure. In dimension zero the Dirichlet
form vanishes, and adjoint `H²` regularity makes it definite, so there is nothing to estimate.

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

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Semidiscrete heat error for smooth initial data.** On a bounded open set with adjoint `H²`
regularity, a trial family of approximation order two gives the error bound `C' h² |v|_{H²}` for
`0 < h < 1` and every `t ≥ 0`. The constant `C'` is the same for all trial families of
approximation order two with constant `C`. Here the initial value `v ∈ H¹₀(Ω)` has the same value
as some `ws ∈ H²(Ω)`, the exact homogeneous heat solution `u` has `u 0 = v` and is continuous at
`0` in `L²(Ω)`, and the Galerkin solution starts at the `L²` projection of `v` onto the trial
space. -/
theorem exists_smooth_error_le (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ℝ) {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ S : ℝ → Submodule ℝ (W1p0 volume Ω 2), HasApproximationOrder Ω 2 C S →
      ∀ h ∈ Ioo (0 : ℝ) 1, ∀ (v : W1p0 volume Ω 2) (ws : Wkp volume Ω 2 2),
      Wkp.value 2 ws = W1p.value (v : W1p volume Ω 2) →
      ∀ u uh : ℝ → W1p0 volume Ω 2,
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u → u 0 = v →
      Tendsto (W1p0.valueL ∘ u) (𝓝[>] 0) (𝓝 (W1p0.valueL v)) →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 0 uh →
      PDE.IsPivotProjection (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) : _ →ₗ[ℝ] _) (S h)
        (W1p0.valueL v) (uh 0) →
      ∀ t ≥ 0, ‖W1p0.valueL (uh t - u t)‖ ≤ C' * h ^ 2 * Wkp.seminorm 2 2 le_rfl ws := by
  obtain rfl | hd := eq_or_ne d 0
  · -- In dimension zero the Dirichlet form vanishes, and regularity makes it definite.
    refine ⟨0, le_rfl, fun S _ h _ v ws _ u uh _ _ _ _ _ t _ ↦ ?_⟩
    have h0 : uh t - u t = 0 :=
      (dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity hreg _).1 (by
        rw [dirichletFormH1L0_apply, energyFormH1_one_zero_zero_apply]
        simp)
    simp [h0]
  have : NeZero d := ⟨hd⟩
  obtain ⟨K, hK, hKbound⟩ := exists_norm_sub_ellipticInverse_le hΩ C hreg
  let P := dirichletLaplacianFormPair hΩ
  obtain ⟨U, hU⟩ := exists_isSolutionMap_dirichletLaplacianFormPair hΩ (L := ⊤) isClosed_univ
  refine ⟨√6 * K * d, by positivity, fun S hS h hh v ws hws u uh hu hu0 hv huh hπ t ht ↦ ?_⟩
  subst hu0
  -- The estimate for the trial space follows from the one for its closure.
  obtain ⟨Uh, hUh⟩ := exists_isSolutionMap_dirichletLaplacianFormPair hΩ
    (S h).isClosed_topologicalClosure
  have hinc : P.inclusion = W1p0.valueL := dirichletLaplacianFormPair_inclusion hΩ
  have hform : P.form = dirichletFormH1L0 Ω := dirichletLaplacianFormPair_form hΩ
  -- `u 0` is the weak solution of `-Δv = g` with `g = -Δ(u 0)`, so `u 0 = U g`.
  let g := -Wkp.value 0 (Wkp.laplacianL 0 ws)
  have hg : ‖g‖ ≤ d * Wkp.seminorm 2 2 le_rfl ws := by
    rw [norm_neg, Wkp.seminorm_succ_self_apply]
    simpa only [finrank_euclideanSpace_fin] using Wkp.norm_value_laplacianL_zero_le ws
  -- The exact pivot curve is `x = j ∘ u`, continuous on `[0, ∞)` and solving `T x' + x = 0`.
  obtain ⟨hxc, hxd, hxe⟩ := IsStrongSolution.continuousOn_and_apply_deriv_add_eq
    (P := P) (v := (P.inclusion ∘ u) 0) (by simpa only [hinc, hform] using hu) hU
    (by rw [hinc]; exact hv)
  rw [Function.update_eq_self] at hxc hxd hxe
  simp only [Pi.zero_apply, map_zero] at hxe
  have hmain := norm_semidiscrete_sub_le_sqrt_six_mul (P := P) (uh := uh) hU hUh
    (dirichletLaplacianFormPair_energy_nonneg hΩ) hxc hxd hxe
    (congrArg P.inclusion (hU.eq_apply_neg_laplacianL hws))
    (by simpa only [hinc, hform] using huh.topologicalClosure)
    (by simpa only [hinc, Function.comp_apply] using hπ.topologicalClosure) ht
  rw [Function.comp_apply, ← map_sub, hinc] at hmain
  calc
    _ ≤ √6 * (K * h ^ 2) * (d * Wkp.seminorm 2 2 le_rfl ws) := by
      refine hmain.trans ?_
      gcongr
      exact hKbound _ (hS.mono_submodule fun h _ ↦ (S h).le_topologicalClosure) h hh hU hUh
    _ = _ := by ring

end TauCeti
