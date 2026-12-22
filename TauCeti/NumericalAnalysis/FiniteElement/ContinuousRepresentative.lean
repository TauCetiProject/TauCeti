/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.Cell

/-!
# Continuity up to the boundary on a mesh with connected stars

The region `Ω` covered by a simplicial mesh need not be a Lipschitz domain, and a function
continuous on the open region whose restriction to each cell extends continuously to the closed
cell need not extend continuously to the closed region: on two triangles that meet only at a vertex
it may have two different limits there. This file shows that the extensions of the cells do fit
together when the stars of the mesh are connected
(`TauCeti.SimplicialMesh.HasConnectedStars.exists_continuousOn_domain_eqOn`): they agree across
shared facets, whose relative interiors lie in the open region, and any two cells containing a
point are joined by a chain of cells containing it and sharing facets.

On a convex cell a function of class `W^{1,∞}` is Lipschitz up to the boundary, so on such a mesh
every element of `W^{1,∞}(Ω)` has a representative continuous on the closed region
(`TauCeti.SimplicialMesh.HasConnectedStars.exists_continuousOn_domain_value_ae_eq`). It therefore
has values at all nodes of a finite element, including those on the boundary.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} {M : SimplicialMesh d}

/-- **Gluing continuous extensions.** On a mesh with connected stars, let `f` be continuous on the
open mesh domain, and let the restriction of `f` to each open cell extend to a function `g i`
continuous on the closed cell. Then `f` extends to a function continuous on the closed mesh
region. -/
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
    rintro x ⟨hx, hxΩ⟩
    have hcl : x ∈ closure ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) := by
      rwa [(M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))]
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h₁ : Filter.Tendsto f (𝓝[(M.cell i).cellOpen] x) (𝓝 (f x)) :=
      (hf.continuousAt (M.domainOpens.isOpen.mem_nhds hxΩ)).tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : Filter.Tendsto (g i) (𝓝[(M.cell i).cellOpen] x) (𝓝 (g i x)) :=
      (hg i x hx).mono_left (nhdsWithin_mono x (M.cell i).cellOpen_subset_closedInterior)
    exact tendsto_nhds_unique h₁ (h₂.congr' ((hfg i).eventuallyEq_nhdsWithin.symm))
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
  refine ⟨F, ?_, fun x hx => ?_⟩
  · rw [M.domain_eq_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => (M.cell i).isClosed_closedInterior) fun i => (hg i).congr (hF i)
  · obtain ⟨i, hi⟩ := M.mem_domain.1 (M.domainOpens_subset_domain hx)
    exact (hF i hi).trans (hin i ⟨hi, hx⟩).symm

/-- **Continuity up to the boundary of `W^{1,∞}` functions.** On a mesh with connected stars, every
element of `W^{1,∞}` of the open mesh domain is represented by a function continuous on the closed
mesh region. On two triangles meeting only at a vertex this fails for the function equal to `0` on
one and to `1` on the other. -/
theorem HasConnectedStars.exists_continuousOn_domain_value_ae_eq (hM : M.HasConnectedStars)
    (u : W1p volume M.domainOpens ∞) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f M.domain ∧
      W1p.value u =ᵐ[volume.restrict M.domainOpens] f := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨W1p.value u, continuous_of_discreteTopology.continuousOn, .rfl⟩
  have : NeZero d := ⟨hd⟩
  set f : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.preciseRepresentative volume (W1p.value u)
  have hf : ContinuousOn f (M.domainOpens : Set _) :=
    (W1p.locallyLipschitzOn_preciseRepresentative u).continuousOn
  have hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] f := W1p.ae_eq_preciseRepresentative u
  -- On each cell the restriction is Lipschitz up to the boundary, since the cell is convex.
  have hcell (i : Fin M.numCells) : ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn g (M.cell i).closedInterior ∧ EqOn f g (M.cell i).cellOpen := by
    have hle := M.cellOpen_le_domainOpens i
    set w := W1p.restrictL hle u
    have hgrad : ∀ᵐ x ∂volume.restrict ((M.cell i).cellOpen : Set _),
        ‖W1p.gradient w x‖ ≤ ‖W1p.gradient w‖₊ := Lp.ae_norm_le_norm_top _
    obtain ⟨g, hg, hwg⟩ := W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le
      (M.cell i).convex_cellOpen w hgrad
    rw [(M.cell i).closure_cellOpen
      ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))] at hg
    refine ⟨g, hg.continuousOn, ?_⟩
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (M.cell i).cellOpen.isOpen
      (hf.mono hle) (hg.continuousOn.mono (M.cell i).cellOpen_subset_closedInterior)
    have hfu : f =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] W1p.value u :=
      Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hle hu)
    exact (hfu.trans (W1p.value_restrictL_ae hle u).symm).trans hwg
  choose g hg hfg using hcell
  obtain ⟨F, hF, hFf⟩ := hM.exists_continuousOn_domain_eqOn hf hg hfg
  exact ⟨F, hF, hu.trans (hFf.symm.aeEq_restrict M.domainOpens.isOpen.measurableSet)⟩

end TauCeti.SimplicialMesh
