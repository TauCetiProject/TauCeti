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
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.ContDiff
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

* `TopologicalSpace.Opens.submoduleW1pOf` realizes a space of representatives as a Sobolev
  subspace on an open set, independently of the choice of finite element.
* `TauCeti.SimplicialMesh.exists_lipschitzOnWith_of_contDiffOn`: a function that is `C^n`, for
  some `n ≠ 0`, on each closed cell has a common Lipschitz constant on the closed cells.
* `TauCeti.SimplicialMesh.gradient_ae_eq_of_value_ae_eq`: the weak gradient on a cell of a function
  that is `C¹` there.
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

namespace TopologicalSpace.Opens

open TauCeti TopologicalSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S T : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}

variable (Ω p S) in
/-- The subspace of `W^{1,p}(Ω)` whose elements agree almost everywhere on `Ω` with
a function in `S`. This realizes a space of finite element representatives in Sobolev space. -/
noncomputable def submoduleW1pOf : Submodule ℝ (W1p volume Ω p) where
  carrier := {u | ∃ v ∈ S, W1p.value u =ᵐ[volume.restrict (Ω : Set _)] v}
  zero_mem' := ⟨0, zero_mem _, W1p.value_zero_ae⟩
  add_mem' := by
    rintro u w ⟨v, hv, huv⟩ ⟨v', hv', hwv⟩
    exact ⟨v + v', add_mem hv hv', W1p.value_add_ae_of_ae_eq huv hwv⟩
  smul_mem' := by
    rintro c u ⟨v, hv, huv⟩
    exact ⟨c • v, Submodule.smul_mem _ c hv, W1p.value_smul_ae_of_ae_eq c huv⟩

/-- Membership in the Sobolev space represented by `S` amounts to having a representative in
`S` almost everywhere on `Ω`. -/
theorem mem_submoduleW1pOf_iff {u : W1p volume Ω p} :
    u ∈ Ω.submoduleW1pOf p S ↔ ∃ v ∈ S, W1p.value u =ᵐ[volume.restrict (Ω : Set _)] v :=
  Iff.rfl

/-- Enlarging the space of representatives enlarges the corresponding Sobolev subspace. -/
theorem submoduleW1pOf_mono (h : S ≤ T) : Ω.submoduleW1pOf p S ≤ Ω.submoduleW1pOf p T :=
  fun _ ⟨v, hv, huv⟩ ↦ ⟨v, h hv, huv⟩

end TopologicalSpace.Opens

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

/-- If a Sobolev function on the domain of a mesh agrees almost everywhere on a cell with a
function `g` that is `C¹` on the open cell, then its weak gradient on that cell is `∇g`. -/
theorem gradient_ae_eq_of_value_ae_eq (i : Fin M.numCells)
    {u : W1p volume M.domainOpens p} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 1 g (M.cell i).cellOpen)
    (hu : W1p.value u =ᵐ[volume.restrict (M.cell i).closedInterior] g) :
    W1p.gradient u =ᵐ[volume.restrict (M.cell i).closedInterior] ∇ g := by
  have hle := M.cellOpen_le_domainOpens i
  have hK : volume.restrict (M.cell i).closedInterior =
      volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Affine.Simplex.coe_cellOpen]
    exact (M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume
  rw [hK] at hu ⊢
  exact (W1p.gradient_restrictL_ae hle u).symm.trans (W1p.gradient_ae_eq_of_contDiffOn _
    hg ((W1p.value_restrictL_ae hle u).trans hu))

/-- The value of an element of `W^{1,p}` of the open mesh domain is integrable on every closed
cell. -/
theorem integrableOn_value_closedInterior (u : W1p volume M.domainOpens p) (i : Fin M.numCells) :
    IntegrableOn (W1p.value u) (M.cell i).closedInterior :=
  have : IsFiniteMeasure (volume.restrict (M.cell i).closedInterior) :=
    isFiniteMeasure_restrict.2 (M.cell i).isCompact_closedInterior.measure_lt_top.ne
  ((Lp.memLp (W1p.value u)).mono_measure (M.restrict_closedInterior_le i)).integrable Fact.out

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
