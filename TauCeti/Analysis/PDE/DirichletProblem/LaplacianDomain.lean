/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.LaplacianForm
public import TauCeti.Analysis.PDE.WeakLaplacian

/-!
# `H² ∩ H¹₀` lies in the range of the Dirichlet solution map

Let `U` be the solution map of the Dirichlet Laplacian form pair on `H¹₀(Ω)`, so that `U f` is the
weak solution of `-Δu = f`. If `v ∈ H¹₀(Ω)` also lies in `H²(Ω)`, then Green's identity
`∫_Ω ∇v · ∇w = -∫_Ω Δv w` for `w ∈ H¹₀(Ω)` shows that `v` is the weak solution of `-Δv = g` with
`g = -Δv ∈ L²(Ω)`, that is, `v = U(-Δv)`. Thus `H² ∩ H¹₀` lies in the domain of the Dirichlet
Laplacian.

## Main statements

* `TauCeti.CompactFormPair.IsSolutionMap.eq_apply_neg_laplacianL`: `v = U(-Δv)` for
  `v ∈ H² ∩ H¹₀`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.1, p. 38, identifying the domain of the Dirichlet Laplacian with `H² ∩ H¹₀`.
-/

public section

open Bornology MeasureTheory TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- A function `v ∈ H¹₀(Ω)` with the same value as `ws ∈ H²(Ω)` is the weak solution of
`-Δv = -Δws`: it is the value at `-Δws` of the solution map of the Dirichlet Laplacian form pair
on `H¹₀(Ω)`. -/
theorem CompactFormPair.IsSolutionMap.eq_apply_neg_laplacianL
    {hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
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

end TauCeti
