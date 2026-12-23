/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Boundary
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
import TauCeti.NumericalAnalysis.FiniteElement.Cell

/-!
# Continuous representatives with zero boundary values on a mesh

Let `Ω` be the open region covered by a simplicial mesh. If `u ∈ W^{1,p}_0(Ω)`, `1 ≤ p ≤ ∞`, also
belongs to `W^{r,p}(Ω)` with `r` above the critical order, `d < r p`, or `p = 1` and `d ≤ r`, then
`u` has a representative that is continuous on the closed mesh region and vanishes on its frontier
(`TauCeti.SimplicialMesh.exists_continuousOn_domain_eqOn_zero_frontier`). So the nodal interpolant
of `u` is defined and has zero boundary values. No regularity of the region is assumed.
Zero boundary values are needed even for continuity up to the frontier: if two parts of `Ω` touch
only at a vertex, a function in `W^{r,p}(Ω)` can be a different constant on each of them.

The representative is the precise representative of `u` in `Ω`, extended by zero. In each open
cell it agrees with a function `g` continuous on the closed cell. By continuity they agree at the
points of the closed cell in `Ω`, and at the frontier points it has to be shown that `g` vanishes
(`TauCeti.SimplicialMesh.continuousOn_indicator_domainOpens`). On a facet in the frontier this is
the vanishing of the trace of `u`. The extensions of two cells sharing a facet agree on it, because
the points of a shared facet inside `Ω` are dense in it. Finally, a cell containing a frontier point
`x` is joined to a cell with a boundary facet through `x` by a chain of cells containing `x` and
sharing facets (`TauCeti.SimplicialMesh.exists_reflTransGen_isBoundaryFacet_of_mem_frontier`), so
the extensions of all cells containing `x` vanish at `x`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Sections 1.6 and 4.4.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ}

/-- **Gluing continuous extensions with zero boundary values.** Let `f` be continuous on the open
mesh domain, and let the restriction of `f` to each open cell extend to a function `g i` continuous
on the closed cell that vanishes on the facets of the cell contained in the frontier of the region.
Then the extension of `f` by zero is continuous on the closed mesh region. -/
theorem continuousOn_indicator_domainOpens [NeZero d] {M : SimplicialMesh d}
    {X : Type*} [TopologicalSpace X] [T2Space X] [Zero X]
    {f : EuclideanSpace ℝ (Fin d) → X} (hf : ContinuousOn f M.domainOpens)
    {g : Fin M.numCells → EuclideanSpace ℝ (Fin d) → X}
    (hg : ∀ i, ContinuousOn (g i) (M.cell i).closedInterior)
    (hfg : ∀ i, EqOn f (g i) (M.cell i).cellOpen)
    (hg0 : ∀ i j, ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain →
      EqOn (g i) 0 ((M.cell i).faceOpposite j).closedInterior) :
    ContinuousOn ((M.domainOpens : Set (EuclideanSpace ℝ (Fin d))).indicator f) M.domain := by
  classical
  -- By continuity `g i` represents `f` at all points of the closed cell inside the region.
  have hgf (i : Fin M.numCells) : EqOn f (g i) ((M.cell i).closedInterior ∩ M.domainOpens) := by
    refine (hfg i).of_subset_closure (hf.mono inter_subset_right) ((hg i).mono inter_subset_left)
      (subset_inter (M.cell i).cellOpen_subset_closedInterior (M.cellOpen_le_domainOpens i)) ?_
    rw [(M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))]
    exact inter_subset_left
  -- Zeros pass from a cell to its neighbour: the common facet is not a boundary facet, so its
  -- points inside the region, where both extensions are `f`, are dense in it.
  have hstep {a b : Fin M.numCells} (hab : M.SharesFacet a b) {x : EuclideanSpace ℝ (Fin d)}
      (hxa : x ∈ (M.cell a).closedInterior) (hxb : x ∈ (M.cell b).closedInterior)
      (h0 : g b x = 0) : g a x = 0 := by
    have hcard := (M.sharesFacet_iff_card_inter a b).1 hab
    rw [← ncard_coe_finset, Finset.coe_inter, M.coe_cellVertices, M.coe_cellVertices] at hcard
    obtain ⟨j, hj⟩ :=
      (M.cell a).exists_range_faceOpposite_points_eq_of_ncard_eq inter_subset_left hcard
    have hF : (M.cell a).closedInterior ∩ (M.cell b).closedInterior =
        ((M.cell a).faceOpposite j).closedInterior := by
      rw [M.conforming a b, ← hj, Affine.Simplex.convexHull_eq_closedInterior]
    have hnb : ¬M.IsBoundaryFacet a j := fun hb =>
      M.isBoundaryFacet_iff.1 hb b hab.ne.symm (hj ▸ inter_subset_right)
    have hinside : EqOn (g a) (g b)
        (((M.cell a).faceOpposite j).closedInterior ∩ M.domainOpens) := fun y ⟨hy, hyΩ⟩ =>
      (hgf a ⟨(hF.ge hy).1, hyΩ⟩).symm.trans (hgf b ⟨(hF.ge hy).2, hyΩ⟩)
    have heq := hinside.of_subset_closure ((hg a).mono (hF.ge.trans inter_subset_left))
      ((hg b).mono (hF.ge.trans inter_subset_right)) inter_subset_left
      (M.closedInterior_faceOpposite_subset_closure_inter_domainOpens hnb)
    exact (heq (hF.le ⟨hxa, hxb⟩)).trans h0
  refine M.continuousOn_domain fun i => (hg i).congr fun x hx => ?_
  by_cases hxΩ : x ∈ (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))
  · rw [indicator_of_mem hxΩ, hgf i ⟨hx, hxΩ⟩]
  -- A frontier point is joined to a boundary facet, on which the extension is zero.
  have hfr : x ∈ frontier M.domain := by
    rw [M.isClosed_domain.frontier_eq, ← coe_domainOpens]
    exact ⟨M.closedInterior_subset_domain i hx, hxΩ⟩
  obtain ⟨a, j, hchain, hb, hxa⟩ := M.exists_reflTransGen_isBoundaryFacet_of_mem_frontier hfr hx
  rw [indicator_of_notMem hxΩ]
  symm
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact hg0 a j hb.closedInterior_subset_frontier hxa
  | head h _ ih => exact hstep h.1 h.2.1 h.2.2 (ih h.2.2)

/-- Above the critical order, the precise representative of a function of `W^{k,p}` of the open mesh
domain extends continuously from each open cell to the closed cell. -/
private theorem exists_continuousOn_closedInterior_eqOn_cellOpen (M : SimplicialMesh d)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    (hkp : (Fintype.card (Fin d) : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card (Fin d) ≤ k))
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
    hkp (Wkp.restrictL hle k u)
  rw [(M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty hspan)] at hg
  refine ⟨g, hg, Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (M.cell i).cellOpen.isOpen
    ((Wkp.continuousOn_preciseRepresentative_of_card_lt_mul hkp u).mono hle)
    (hg.mono (M.cell i).cellOpen_subset_closedInterior)⟩
  have h₁ := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle)
    (Wkp.ae_eq_preciseRepresentative k u)
  exact (Filter.EventuallyEq.symm h₁).trans <| (Wkp.value_restrictL_ae hle k u).symm.trans <|
    (Wkp.ae_eq_preciseRepresentative k _).trans <|
      hgf.symm.aeEq_restrict (M.cell i).cellOpen.isOpen.measurableSet

/-- A function continuous on a closed cell and representing there a function of `W^{1,p}_0` of the
open mesh domain vanishes on the facets of the cell contained in the frontier of the region: it
represents the trace on such a facet, and a continuous function vanishing almost everywhere on a
simplex is zero on it. -/
private theorem eqOn_zero_faceOpposite_of_mem_w1p0Submodule {n : ℕ} (M : SimplicialMesh (n + 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {u : W1p volume M.domainOpens p}
    (hu : u ∈ w1p0Submodule volume M.domainOpens p) {i : Fin M.numCells}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ContinuousOn g (M.cell i).closedInterior)
    (hug : W1p.value u =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] g) {j : Fin (n + 2)}
    (hj : ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain) :
    EqOn g 0 ((M.cell i).faceOpposite j).closedInterior := by
  have hle := M.cellOpen_le_domainOpens i
  have htr := (M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j
    (by rwa [(M.cell i).closure_cellOpen
      ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))])
    ((W1p.value_restrictL_ae hle u).trans hug)
  rw [(M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule finrank_euclideanSpace_fin
    hp j hle (by rwa [M.coe_domainOpens, M.frontier_interior_domain]) hu] at htr
  refine ((M.cell i).faceOpposite j).eqOn_closedInterior_of_ae_eq_hausdorffMeasure
    (hg.mono ((M.cell i).closedInterior_faceOpposite_subset_closedInterior j))
    continuousOn_const ?_
  rw [Filter.EventuallyEq, ← Measure.ae_restrict_euclideanHausdorffMeasure]
  exact htr.symm.trans (Lp.coeFn_zero _ _ _)

/-- `TauCeti.SimplicialMesh.exists_continuousOn_domain_eqOn_zero_frontier` for finite exponents,
where facet traces are available. -/
private theorem exists_continuousOn_domain_eqOn_zero_frontier_of_ne_top (M : SimplicialMesh d)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℕ}
    (hsob : (d : ℝ≥0∞) < (s + 1 : ℕ) * p ∨ (p = 1 ∧ d ≤ s + 1))
    {u : Wkp volume M.domainOpens p (s + 1)}
    (hu : Wkp.firstOrder s u ∈ w1p0Submodule volume M.domainOpens p) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f M.domain ∧
      EqOn f 0 (frontier M.domain) ∧
      ⇑(Wkp.value (s + 1) u) =ᵐ[volume.restrict M.domainOpens] f := by
  cases d with
  | zero =>
    refine ⟨Wkp.value (s + 1) u, continuous_of_discreteTopology.continuousOn, ?_, .rfl⟩
    rw [(isClopen_discrete M.domain).frontier_eq]
    exact eqOn_empty _ _
  | succ n =>
    have hkp : (Fintype.card (Fin (n + 1)) : ℝ≥0∞) < (s + 1 : ℕ) * p ∨
        (p = 1 ∧ Fintype.card (Fin (n + 1)) ≤ s + 1) := by simpa only [Fintype.card_fin] using hsob
    have huf := Wkp.ae_eq_preciseRepresentative (s + 1) u
    choose g hg hfg using M.exists_continuousOn_closedInterior_eqOn_cellOpen hkp u
    refine ⟨_, continuousOn_indicator_domainOpens
      (Wkp.continuousOn_preciseRepresentative_of_card_lt_mul hkp u) hg hfg fun i j hij =>
        M.eqOn_zero_faceOpposite_of_mem_w1p0Submodule hp hu (hg i) ?_ hij,
      fun x hx => indicator_of_notMem ?_ _, huf.trans
        (indicator_ae_eq_restrict M.domainOpens.isOpen.measurableSet.nullMeasurableSet).symm⟩
    · rw [Wkp.value_firstOrder]
      have h := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)) huf
      exact Filter.EventuallyEq.trans h
        ((hfg i).aeEq_restrict (M.cell i).cellOpen.isOpen.measurableSet)
    · rw [M.coe_domainOpens]
      exact fun hxi => (disjoint_interior_frontier.notMem_of_mem_left hxi) hx

/-- **Zero boundary values of continuous representatives.** Let `1 ≤ p ≤ ∞` and `d < (s + 1) p`, or
`p = 1` and `d ≤ s + 1`. A function of `W^{s+1,p}` of the open mesh domain whose first-order part
lies in `W^{1,p}_0` is represented by a function continuous on the closed mesh region that vanishes
on its frontier. -/
theorem exists_continuousOn_domain_eqOn_zero_frontier (M : SimplicialMesh d) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : ℕ} (hsob : (d : ℝ≥0∞) < (s + 1 : ℕ) * p ∨ (p = 1 ∧ d ≤ s + 1))
    {u : Wkp volume M.domainOpens p (s + 1)}
    (hu : Wkp.firstOrder s u ∈ w1p0Submodule volume M.domainOpens p) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f M.domain ∧
      EqOn f 0 (frontier M.domain) ∧
      ⇑(Wkp.value (s + 1) u) =ᵐ[volume.restrict M.domainOpens] f := by
  by_cases hp : p = ∞
  swap
  · exact M.exists_continuousOn_domain_eqOn_zero_frontier_of_ne_top hp hsob hu
  -- The domain has finite measure, so the exponent `∞` can be lowered to `d + 1`.
  subst hp
  have : IsFiniteMeasure (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top M.isCompact_domain.measure_lt_top.ne
      (measure_mono M.domainOpens_subset_domain))
  have : Fact ((1 : ℝ≥0∞) ≤ (d + 1 : ℕ)) := ⟨by exact_mod_cast d.succ_pos⟩
  have hval := Wkp.value_ofExponentLEL_ae (p := (d + 1 : ℕ)) le_top (s + 1) u
  have hfirst : Wkp.firstOrder s (Wkp.ofExponentLEL (p := (d + 1 : ℕ)) le_top (s + 1) u) =
      W1p.ofExponentLE le_top (Wkp.firstOrder s u) := by
    refine W1p.ext_value_ae ?_
    rwa [Wkp.value_firstOrder, W1p.coeFn_value_ofExponentLE, Wkp.value_firstOrder]
  obtain ⟨f, hf, hf0, huf⟩ := M.exists_continuousOn_domain_eqOn_zero_frontier_of_ne_top
    (ENNReal.natCast_ne_top (d + 1))
    (.inl (by exact_mod_cast (by nlinarith : d < (s + 1) * (d + 1))))
    (hfirst ▸ W1p.ofExponentLE_mem_w1p0Submodule le_top hu)
  exact ⟨f, hf, hf0, hval.symm.trans huf⟩

end TauCeti.SimplicialMesh
