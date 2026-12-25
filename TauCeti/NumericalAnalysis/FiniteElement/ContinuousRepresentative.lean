/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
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
shared facets, whose relative interiors lie in the open region, and any two cells containing a
point are joined by a chain of cells containing it and sharing facets.

Let `d < r p`, or `p = 1` and `d ≤ r` (`1 ≤ p ≤ ∞`). On a convex cell the continuous representative
of a function of class `W^{r,p}` extends continuously to the closed cell
(`TauCeti.Wkp.exists_continuousOn_closure_eqOn_preciseRepresentative`), so on such a mesh every
element of `W^{r,p}(Ω)` has a representative continuous on the closed region
(`TauCeti.SimplicialMesh.HasConnectedStars.exists_continuousOn_domain_value_ae_eq`). It therefore
has values at all nodes of a finite element, including those on the boundary.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} {M : SimplicialMesh d}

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
  have hin (i : Fin M.numCells) :
      EqOn f (g i) ((M.cell i).closedInterior ∩ M.domainOpens) := by
    refine (hfg i).of_subset_closure (hf.mono inter_subset_right) ((hg i).mono inter_subset_left)
      (subset_inter (M.cell i).cellOpen_subset_closedInterior (M.cellOpen_le_domainOpens i)) ?_
    rw [(M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))]
    exact inter_subset_left
  -- Hence `g i` and `g j` agree on a shared facet, and throughout each star.
  have hglue {i j : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)}
      (hi : x ∈ (M.cell i).closedInterior) (hj : x ∈ (M.cell j).closedInterior) :
      g i x = g j x := by
    refine hM.eq_of_eq_of_sharesFacet (f := fun i => g i x) (fun a b hab ha hb => ?_) hi hj
    have hE : EqOn (g a) (g b)
        ((M.cell a).closedInterior ∩ (M.cell b).closedInterior ∩ M.domainOpens) :=
      fun y hy => (hin a ⟨hy.1.1, hy.2⟩).symm.trans (hin b ⟨hy.1.2, hy.2⟩)
    exact hE.of_subset_closure ((hg a).mono inter_subset_left) ((hg b).mono inter_subset_right)
      inter_subset_left hab.closedInterior_inter_subset_closure ⟨ha, hb⟩
  let F : EuclideanSpace ℝ (Fin d) → X := fun x =>
    if h : ∃ i, x ∈ (M.cell i).closedInterior then g h.choose x else f x
  have hF (i : Fin M.numCells) : EqOn F (g i) (M.cell i).closedInterior := fun x hx => by
    have h : ∃ i, x ∈ (M.cell i).closedInterior := ⟨i, hx⟩
    simp only [F, dite_eq_left h]
    exact hglue h.choose_spec hx
  refine ⟨F, M.continuousOn_domain fun i => (hg i).congr (hF i), fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := M.mem_domain.1 (M.domainOpens_subset_domain hx)
  exact (hF i hi).trans (hin i ⟨hi, hx⟩).symm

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
  -- The open cells are convex, so the representative extends continuously to each closed cell.
  have hcell (i : Fin M.numCells) : ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn g (M.cell i).closedInterior ∧ EqOn f g (M.cell i).cellOpen := by
    set K := M.cell i
    have hspan := M.affineSpan_cell_eq_top i
    have hle := M.cellOpen_le_domainOpens i
    obtain ⟨g, hg, hgf⟩ := Wkp.exists_continuousOn_closure_eqOn_preciseRepresentative
      (x₀ := K.incenter) (ρ := K.inradius)
      (by simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior) K.inradius_pos
      (fun y hy => K.convex_cellOpen.starConvex (K.ball_subset_cellOpen hspan hy))
      hsob' (Wkp.restrictL hle r u)
    rw [K.closure_cellOpen (K.cellOpen_nonempty hspan)] at hg
    refine ⟨g, hg, fun x hx => .trans ?_ (hgf hx).symm⟩
    exact (MeasureTheory.preciseRepresentative_congr_ae_nhds (K.cellOpen.isOpen.mem_nhds hx)
      (Wkp.value_restrictL_ae hle r u)).symm
  choose g hg hfg using hcell
  obtain ⟨F, hF, hFf⟩ := hM.exists_continuousOn_domain_eqOn hf hg hfg
  exact ⟨F, hF, (Wkp.ae_eq_preciseRepresentative r u).trans
    (hFf.symm.aeEq_restrict M.domainOpens.isOpen.measurableSet)⟩

end TauCeti.SimplicialMesh
