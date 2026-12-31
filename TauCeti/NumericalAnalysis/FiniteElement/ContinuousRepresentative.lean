/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Boundary
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet

/-!
# Continuity up to the boundary on a mesh with connected stars

The region `Ω` covered by a simplicial mesh need not be a Lipschitz domain, and a function
continuous on the open region whose restriction to each cell extends continuously to the closed
cell need not extend continuously to the closed region: on two triangles that meet only at a vertex
it may have two different limits there. This file shows that the extensions of the cells, with
values in a Hausdorff space, do fit together when the stars of the mesh are connected
(`TauCeti.SimplicialMesh.HasConnectedStars.exists_continuousOn_domain_eqOn`): they agree across
shared facets, whose relative interiors lie in the open region
(`TauCeti.SimplicialMesh.SharesFacet.eqOn_closedInterior_inter`), and any two cells containing a
point are joined by a chain of cells containing it and sharing facets.

Let `d < r p`, or `p = 1` and `d ≤ r` (`1 ≤ p ≤ ∞`). On a convex cell the continuous representative
of a function of class `W^{r,p}` extends continuously to the closed cell
(`TauCeti.SimplicialMesh.exists_continuousOn_closedInterior_eqOn_cellOpen`), so on such a mesh every
element of `W^{r,p}(Ω)` has a representative continuous on the closed region
(`TauCeti.SimplicialMesh.HasConnectedStars.exists_continuousOn_domain_value_ae_eq`). It therefore
has values at all nodes of a finite element, including those on the boundary.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} {M : SimplicialMesh d}

/-- If `f` is continuous on the open mesh domain and agrees on the open cell `i` with a function `g`
continuous on the closed cell, then `f` and `g` agree at all points of the closed cell that are
interior to the mesh region. -/
theorem eqOn_closedInterior_inter_domainOpens {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : EuclideanSpace ℝ (Fin d) → X} {i : Fin M.numCells} (hf : ContinuousOn f M.domainOpens)
    (hg : ContinuousOn g (M.cell i).closedInterior) (hfg : EqOn f g (M.cell i).cellOpen) :
    EqOn f g ((M.cell i).closedInterior ∩ M.domainOpens) := by
  refine hfg.of_subset_closure (hf.mono inter_subset_right) (hg.mono inter_subset_left)
    (subset_inter (M.cell i).cellOpen_subset_closedInterior (M.cellOpen_le_domainOpens i)) ?_
  rw [(M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))]
  exact inter_subset_left

/-- Let `f` be continuous on the open mesh domain and agree on two open cells sharing a facet with
functions `g` and `g'` continuous on the respective closed cells. Then `g` and `g'` agree on the
intersection of the closed cells, including its points on the frontier of the mesh region. -/
theorem SharesFacet.eqOn_closedInterior_inter {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g g' : EuclideanSpace ℝ (Fin d) → X} {i i' : Fin M.numCells} (h : M.SharesFacet i i')
    (hf : ContinuousOn f M.domainOpens) (hg : ContinuousOn g (M.cell i).closedInterior)
    (hg' : ContinuousOn g' (M.cell i').closedInterior) (hfg : EqOn f g (M.cell i).cellOpen)
    (hfg' : EqOn f g' (M.cell i').cellOpen) :
    EqOn g g' ((M.cell i).closedInterior ∩ (M.cell i').closedInterior) := by
  have hE : EqOn g g' ((M.cell i).closedInterior ∩ (M.cell i').closedInterior ∩ M.domainOpens) :=
    fun y hy => (eqOn_closedInterior_inter_domainOpens hf hg hfg ⟨hy.1.1, hy.2⟩).symm.trans
      (eqOn_closedInterior_inter_domainOpens hf hg' hfg' ⟨hy.1.2, hy.2⟩)
  exact hE.of_subset_closure (hg.mono inter_subset_left) (hg'.mono inter_subset_right)
    inter_subset_left h.closedInterior_inter_subset_closure

/-- **Gluing continuous extensions.** On a mesh with connected stars, let `f` be continuous on the
open mesh domain with values in a Hausdorff space, and let the restriction of `f` to each open cell
extend to a function `g i` continuous on the closed cell. Then `f` extends to a function continuous
on the closed mesh region. -/
theorem HasConnectedStars.exists_continuousOn_domain_eqOn (hM : M.HasConnectedStars)
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : EuclideanSpace ℝ (Fin d) → X}
    (hf : ContinuousOn f M.domainOpens) {g : Fin M.numCells → EuclideanSpace ℝ (Fin d) → X}
    (hg : ∀ i, ContinuousOn (g i) (M.cell i).closedInterior)
    (hfg : ∀ i, EqOn f (g i) (M.cell i).cellOpen) :
    ∃ F : EuclideanSpace ℝ (Fin d) → X, ContinuousOn F M.domain ∧ EqOn F f M.domainOpens := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨f, continuous_of_discreteTopology.continuousOn, eqOn_refl _ _⟩
  have : NeZero d := ⟨hd⟩
  -- On a closed cell, `f` and `g i` agree at the interior points of the region.
  have hin (i : Fin M.numCells) : EqOn f (g i) ((M.cell i).closedInterior ∩ M.domainOpens) :=
    eqOn_closedInterior_inter_domainOpens hf (hg i) (hfg i)
  -- The functions `g i` and `g j` agree on a shared facet, hence throughout each star.
  have hglue {i j : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)}
      (hi : x ∈ (M.cell i).closedInterior) (hj : x ∈ (M.cell j).closedInterior) :
      g i x = g j x :=
    hM.eq_of_eq_of_sharesFacet (f := fun i => g i x) (fun a b hab ha hb =>
      hab.eqOn_closedInterior_inter hf (hg a) (hg b) (hfg a) (hfg b) ⟨ha, hb⟩) hi hj
  let F : EuclideanSpace ℝ (Fin d) → X := fun x =>
    if h : ∃ i, x ∈ (M.cell i).closedInterior then g h.choose x else f x
  have hF (i : Fin M.numCells) : EqOn F (g i) (M.cell i).closedInterior := fun x hx => by
    have h : ∃ i, x ∈ (M.cell i).closedInterior := ⟨i, hx⟩
    simp only [F, dite_eq_left h]
    exact hglue h.choose_spec hx
  refine ⟨F, M.continuousOn_domain fun i => (hg i).congr (hF i), fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := M.mem_domain.1 (M.domainOpens_subset_domain hx)
  exact (hF i hi).trans (hin i ⟨hi, hx⟩).symm

/-- **Continuity up to the boundary of a cell.** Let `d < k p`, or `p = 1` and `d ≤ k`
(`1 ≤ p ≤ ∞`). The precise representative of a function of `W^{k,p}` of the open mesh domain extends
continuously from each open cell to the closed cell. -/
theorem exists_continuousOn_closedInterior_eqOn_cellOpen (M : SimplicialMesh d)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    (hsob : (d : ℝ≥0∞) < k * p ∨ (p = 1 ∧ d ≤ k))
    (u : Wkp volume M.domainOpens p k) (i : Fin M.numCells) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (M.cell i).closedInterior ∧
      EqOn (MeasureTheory.preciseRepresentative volume (Wkp.value k u)) g (M.cell i).cellOpen := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨_, continuous_of_discreteTopology.continuousOn, eqOn_refl _ _⟩
  have : NeZero d := ⟨hd⟩
  have hspan := M.affineSpan_cell_eq_top i
  have hle := M.cellOpen_le_domainOpens i
  obtain ⟨g, hg, hgf⟩ := Wkp.exists_continuousOn_closure_eqOn_preciseRepresentative
    (by simpa only [(M.cell i).coe_cellOpen] using (M.cell i).isBounded_interior_closedInterior)
    (M.cell i).inradius_pos
    (fun z hz => (M.cell i).convex_cellOpen.starConvex ((M.cell i).ball_subset_cellOpen hspan hz))
    (by simpa only [Fintype.card_fin] using hsob) (Wkp.restrictL hle k u)
  rw [(M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty hspan)] at hg
  -- The precise representative is local, so restriction to the open cell does not change it there.
  exact ⟨g, hg, fun x hx => (MeasureTheory.preciseRepresentative_congr_ae_nhds
    ((M.cell i).cellOpen.isOpen.mem_nhds hx) (Wkp.value_restrictL_ae hle k u).symm).trans
      (hgf hx).symm⟩

/-- **Continuity up to the boundary above the critical exponent.** On a mesh with connected stars,
let `d < r p`, or `p = 1` and `d ≤ r` (`1 ≤ p ≤ ∞`). Then every element of `W^{r,p}` of the open
mesh domain is represented by a function continuous on the closed mesh region. On two triangles
meeting only at a vertex this fails for the function equal to `0` on one and to `1` on the other. -/
theorem HasConnectedStars.exists_continuousOn_domain_value_ae_eq (hM : M.HasConnectedStars)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} (hsob : (d : ℝ≥0∞) < r * p ∨ (p = 1 ∧ d ≤ r))
    (u : Wkp volume M.domainOpens p r) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f M.domain ∧
      Wkp.value r u =ᵐ[volume.restrict M.domainOpens] f := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨Wkp.value r u, continuous_of_discreteTopology.continuousOn, .rfl⟩
  have : NeZero d := ⟨hd⟩
  have hsob' : (Fintype.card (Fin d) : ℝ≥0∞) < r * p ∨ (p = 1 ∧ Fintype.card (Fin d) ≤ r) := by
    simpa only [Fintype.card_fin] using hsob
  set f : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.preciseRepresentative volume (Wkp.value r u)
  have hf : ContinuousOn f M.domainOpens :=
    Wkp.continuousOn_preciseRepresentative_of_card_lt_mul hsob' u
  choose g hg hfg using M.exists_continuousOn_closedInterior_eqOn_cellOpen hsob u
  obtain ⟨F, hF, hFf⟩ := hM.exists_continuousOn_domain_eqOn hf hg hfg
  exact ⟨F, hF, (Wkp.ae_eq_preciseRepresentative r u).trans
    (hFf.symm.aeEq_restrict M.domainOpens.isOpen.measurableSet)⟩

end TauCeti.SimplicialMesh
