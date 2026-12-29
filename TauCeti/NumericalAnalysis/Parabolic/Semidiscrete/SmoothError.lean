/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.EllipticInverse
public import TauCeti.NumericalAnalysis.Parabolic.Semidiscrete.InverseError
import TauCeti.Analysis.PDE.WeakLaplacian

/-!
# Semidiscrete heat error for smooth initial data

Let `Ω` be a bounded open set with adjoint `H²` regularity, and let the trial spaces `S h`,
`0 < h < 1`, have approximation order two. Let `u` be the exact homogeneous heat solution with
initial value `v ∈ H²(Ω) ∩ H¹₀(Ω)`, and `uₕ` the Galerkin solution on `S h` starting at the `L²`
projection of `v`. Then `‖uₕ(t) - u(t)‖ ≤ C h² |v|_{H²}` in `L²(Ω)`, uniformly in `t ≥ 0`: for
initial data in the domain of the Dirichlet Laplacian there is no loss as `t → 0`, in contrast with
the bound `C h² / t ‖v‖` for data in `L²(Ω)`.

The initial value is `T g`, where `T` is the inverse of the Dirichlet Laplacian and `g = -Δv`, so
`‖u'(t)‖ ≤ ‖Δv‖` and `t ‖u''(t)‖ ≤ ‖Δv‖`. These bounds and `‖Tₕ - T‖ ≤ K h²` control the defect
`(T - Tₕ) u'` in the error equation. The setup of the form pair and the elliptic inverses `T` and
`Tₕ` is adapted from the proof of the nonsmooth-data estimate `TauCeti.exists_nonsmooth_error_le`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.1, p. 41, with `r = 2`, and Lemmas 3.3–3.4, pp. 41–42.
-/

public section

open Bornology MeasureTheory Set TopologicalSpace TauCeti.PDE

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Smooth-data semidiscrete error for the heat equation.** On a bounded open set with adjoint
`H²` regularity, a trial family of approximation order two satisfies
`‖uₕ(t) - u(t)‖ ≤ C' h² |v|_{H²}` in `L²(Ω)` for `0 < h < 1` and every `t ≥ 0`. Here `u` is the
exact homogeneous heat solution at positive times, continuous in `L²(Ω)` at time zero, with initial
value `v = u 0 ∈ H¹₀(Ω)` that has a representative `w ∈ H²(Ω)`, and the Galerkin solution `uₕ`
starts at the `L²` projection of `v` onto the trial space. -/
theorem exists_smooth_error_le (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω 2 C S) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (w : Wkp volume Ω 2 2) (u uh : ℝ → W1p0 volume Ω 2),
      Wkp.value 2 w = W1p.value (u 0 : W1p volume Ω 2) →
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u →
      ContinuousWithinAt (W1p0.valueL ∘ u) (Ioi 0) 0 →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 0 uh →
      PDE.IsPivotProjection (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) : _ →ₗ[ℝ] _) (S h)
        (W1p0.valueL (u 0)) (uh 0) →
      ∀ t ≥ 0, ‖W1p0.valueL (uh t - u t)‖ ≤ C' * h ^ 2 * Wkp.seminorm 2 2 le_rfl w := by
  obtain rfl | hd := eq_or_ne d 0
  · -- In dimension zero the Dirichlet form vanishes, and regularity makes it definite.
    refine ⟨0, le_rfl, fun h _ w u uh _ _ _ _ _ t _ ↦ ?_⟩
    have h0 : uh t - u t = 0 :=
      (dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity hreg _).1 (by
        rw [dirichletFormH1L0_apply, energyFormH1_one_zero_zero_apply]
        simp)
    simp [h0]
  have : NeZero d := ⟨hd⟩
  -- The estimate for the trial spaces follows from the one for their closures.
  obtain ⟨K, hK, hKbound⟩ := exists_norm_sub_ellipticInverse_le hΩ hreg
    (hS.mono_submodule fun h _ ↦ (S h).le_topologicalClosure)
  let P := dirichletLaplacianFormPair hΩ
  obtain ⟨U, hU : P.IsSolutionMap ⊤ U, -⟩ :=
    existsUnique_isSolutionMap_dirichletLaplacianFormPair hΩ (S := ⊤) isClosed_univ
  refine ⟨3 * K * d, by positivity, fun h hh w u uh hw hu huc huh hπ t ht ↦ ?_⟩
  obtain ⟨Uh, hUh : P.IsSolutionMap _ Uh, -⟩ :=
    existsUnique_isSolutionMap_dirichletLaplacianFormPair hΩ (S h).isClosed_topologicalClosure
  have hinc : P.inclusion = W1p0.valueL := dirichletLaplacianFormPair_inclusion hΩ
  have hform : P.form = dirichletFormH1L0 Ω := dirichletLaplacianFormPair_form hΩ
  have hpos (z : W1p0 volume Ω 2) : 0 ≤ P.energy z := by
    simpa only [CompactFormPair.energy_def, RCLike.re_to_real, hform] using
      dirichletFormH1L0_self_nonneg z
  -- The initial value is the elliptic inverse of `-Δw`.
  let g := -Wkp.value 0 (Wkp.laplacianL 0 w)
  have hu0 : u 0 = U g := hU.eq_apply_of_mem Submodule.mem_top fun v _ ↦ by
    rw [hform, hinc, dirichletFormH1L0_apply_eq_inner, W1p0.valueL_apply, inner_neg_left,
      ← inner_gradient_firstOrder_eq_neg_inner_laplacianL,
      W1p.value_injective ((Wkp.value_firstOrder 1 w).trans hw)]
  have hg : ‖g‖ ≤ d * Wkp.seminorm 2 2 le_rfl w := by
    rw [norm_neg, Wkp.seminorm_succ_self_apply 1]
    simpa only [finrank_euclideanSpace_fin] using Wkp.norm_value_laplacianL_zero_le w
  obtain ⟨hxc, hxd, hxe⟩ := IsStrongSolution.continuousOn_and_apply_deriv_add_eq
    (P := P) (v := (P.inclusion ∘ u) 0) (by simpa only [hinc, hform] using hu) hU
    (by rw [hinc]; exact huc)
  rw [Function.update_eq_self] at hxc hxd hxe
  simp only [Pi.zero_apply, map_zero] at hxe
  have herr := norm_semidiscrete_sub_le_of_eq_apply hU hUh hpos hxc hxd hxe
    (congrArg P.inclusion hu0) (by simpa only [hinc, hform] using huh.topologicalClosure)
    (by simpa only [hinc, Function.comp_apply] using hπ.topologicalClosure) ht
  rw [Function.comp_apply, ← map_sub, hinc] at herr
  calc
    _ ≤ 3 * (K * h ^ 2) * (d * Wkp.seminorm 2 2 le_rfl w) :=
      herr.trans (by gcongr; exact hKbound h hh hU hUh)
    _ = _ := by ring

end TauCeti
