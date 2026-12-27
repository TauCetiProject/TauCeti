/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Sobolev conformity of piecewise Lipschitz functions on a mesh

A function on Euclidean space that is Lipschitz on every closed cell of a simplicial mesh, with a
common constant, lies in the Sobolev space `W^{1,p}` of the open mesh domain for every
`1 ≤ p ≤ ∞`, and its weak gradient is its classical gradient. Continuity across the faces shared
by two cells is built in, because the function is a single function on the union of the closed
cells. If the function also vanishes on the frontier of the mesh region and `p < ∞`, it lies in
`W^{1,p}_0`.

Functions that are `C¹` on each closed cell, in particular functions agreeing on each closed cell
with a polynomial, have such a common Lipschitz constant. So continuous piecewise polynomials on a
mesh, the functions of the Lagrange finite element spaces, are conforming in `W^{1,p}`, which is
what lets them serve as discrete spaces of a conforming Galerkin method for second-order elliptic
problems.

## Main results

* `TauCeti.SimplicialMesh.exists_lipschitzOnWith_of_contDiffOn`: a function that is `C^n`, for
  some `n ≠ 0`, on each closed cell has a common Lipschitz constant on the closed cells.
* `TauCeti.SimplicialMesh.exists_W1p_of_lipschitzOnWith`: a function with a common Lipschitz
  constant on the closed cells is the value of an element of `W^{1,p}` of the open domain, whose
  weak gradient is its classical gradient.
* `TauCeti.SimplicialMesh.exists_W1p0_of_lipschitzOnWith`: for `p < ∞`, if it also vanishes on
  the frontier of the mesh region, it is the value of an element of `W^{1,p}_0`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3, (3.3.17).
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal Gradient

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- A function that is `C^n`, for some `n ≠ 0`, on each closed cell of a mesh is Lipschitz on every
closed cell with one common constant. -/
theorem exists_lipschitzOnWith_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F} {n : WithTop ℕ∞}
    (hf : ∀ i, ContDiffOn ℝ n f (M.cell i).closedInterior) (hn : n ≠ 0) :
    ∃ K, ∀ i, LipschitzOnWith K f (M.cell i).closedInterior := by
  choose K hK using fun i => (hf i).exists_lipschitzOnWith hn
    (M.cell i).convex_closedInterior (M.cell i).isCompact_closedInterior
  exact ⟨Finset.univ.sup K, fun i => (hK i).weaken (Finset.le_sup (Finset.mem_univ i))⟩

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The value of an element of `W^{1,p}` of the open mesh domain is integrable on every closed
cell. -/
theorem integrableOn_value_closedInterior (u : W1p volume M.domainOpens p) (i : Fin M.numCells) :
    IntegrableOn (W1p.value u) (M.cell i).closedInterior :=
  have : IsFiniteMeasure (volume.restrict (M.cell i).closedInterior) :=
    isFiniteMeasure_restrict.2 (M.cell i).isCompact_closedInterior.measure_lt_top.ne
  have hle := (Measure.restrict_mono_set volume (M.closedInterior_subset_domain i)).trans_eq
    M.restrict_domainOpens.symm
  ((Lp.memLp (W1p.value u)).mono_measure hle).integrable Fact.out

/-- **Conformity in `W^{1,p}`.** A function that is `K`-Lipschitz on each closed cell of a mesh is
the value of an element of `W^{1,p}` of the open mesh domain, for every `1 ≤ p ≤ ∞`, and its weak
gradient is its classical gradient almost everywhere. -/
theorem exists_W1p_of_lipschitzOnWith (hf : ∀ i, LipschitzOnWith K f (M.cell i).closedInterior) :
    ∃ u : W1p volume M.domainOpens p, W1p.value u =ᵐ[volume.restrict M.domainOpens] f ∧
      W1p.gradient u =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  refine W1p.exists_value_gradient_ae_eq_of_finite_closed_cover _
    (fun i => (M.cell i).isClosed_closedInterior) hf
    (M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain) fun x hx =>
      mem_iUnion.2 (M.mem_domain.1 (M.domainOpens_subset_domain hx))

/-- **Conformity in `W^{1,p}_0`.** For `1 ≤ p < ∞`, a function that is `K`-Lipschitz on each
closed cell of a mesh and vanishes on the frontier of the mesh region is the value of an element of
`W^{1,p}_0` of the open mesh domain, and its weak gradient is its classical gradient almost
everywhere. -/
theorem exists_W1p0_of_lipschitzOnWith (hp : p ≠ ∞)
    (hf : ∀ i, LipschitzOnWith K f (M.cell i).closedInterior)
    (h0 : EqOn f 0 (frontier M.domain)) :
    ∃ u : W1p0 volume M.domainOpens p,
      W1p.value (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f ∧
        W1p.gradient (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  obtain ⟨u, hu, hgrad⟩ := M.exists_W1p_of_lipschitzOnWith (p := p) hf
  have hcont : ContinuousOn f (closure (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [closure_domainOpens]
    exact M.continuousOn_domain fun i => (hf i).continuousOn
  refine ⟨⟨u, W1p.mem_w1p0Submodule_of_continuousOn_closure hp
    (M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain) hcont (fun x hx => ?_) hu⟩,
    hu, hgrad⟩
  rw [coe_domainOpens] at hx
  exact h0 (frontier_interior_subset hx)

end SimplicialMesh

end TauCeti
