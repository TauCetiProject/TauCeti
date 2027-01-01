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
import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Boundary
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
import TauCeti.NumericalAnalysis.FiniteElement.ContinuousRepresentative

/-!
# Continuous representatives with zero boundary values on a mesh

Let `Ω` be the open region covered by a simplicial mesh. A representative of `u ∈ W^{1,p}_0(Ω)`,
`1 ≤ p ≤ ∞`, that is continuous on the closed mesh region vanishes on its frontier
(`TauCeti.SimplicialMesh.eqOn_zero_frontier_of_continuousOn_of_value_ae_eq`), because the frontier
is covered by boundary facets and the trace of `u` vanishes on them. The existence of such a
representative requires more regularity.

If `u ∈ W^{1,p}_0(Ω)`, `1 ≤ p ≤ ∞`, also belongs to `W^{r,p}(Ω)` with `r` above the critical
order, `d < r p`, or `p = 1` and `d ≤ r`, then `u` has a representative that is continuous on the
closed mesh region and vanishes on its frontier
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
* [Tau Ceti PR #66631](https://github.com/TauCetiProject/TauCeti/pull/66631), whose gluing theorem
  `TauCeti.SimplicialMesh.HasConnectedStars.exists_continuousOn_domain_eqOn` for meshes with
  connected stars compares the extensions of the cells across shared facets.
  `TauCeti.SimplicialMesh.continuousOn_indicator_domainOpens` compares them in the same way, but
  does not assume connected stars: there the extensions agree along chains joining any two cells of
  a star, here they vanish along a chain to a boundary facet, by the zero boundary values.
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
  -- By continuity `g i` represents `f` at all points of the closed cell inside the region.
  have hgf (i : Fin M.numCells) : EqOn f (g i) ((M.cell i).closedInterior ∩ M.domainOpens) :=
    eqOn_closedInterior_inter_domainOpens hf (hg i) (hfg i)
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
  | @head b c h _ ih =>
    -- Zeros pass from a cell to its neighbour, because the extensions agree on the common facet.
    exact (h.1.eqOn_closedInterior_inter hf (hg b) (hg c) (hfg b) (hfg c) h.2).trans (ih h.2.2)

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

/-- **Zero boundary values of a continuous representative.** Let `1 ≤ p ≤ ∞`. If a function of
`W^{1,p}_0` of the open mesh domain is represented by a function `g` continuous on the closed mesh
region, then `g` vanishes on the frontier of the region. No regularity of the region is assumed. -/
theorem eqOn_zero_frontier_of_continuousOn_of_value_ae_eq (M : SimplicialMesh d) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : W1p volume M.domainOpens p} (hu : u ∈ w1p0Submodule volume M.domainOpens p)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g M.domain)
    (hug : W1p.value u =ᵐ[volume.restrict M.domainOpens] g) : EqOn g 0 (frontier M.domain) := by
  cases d with
  | zero =>
    rw [(isClopen_discrete M.domain).frontier_eq]
    exact eqOn_empty _ _
  | succ n =>
    -- The domain has finite measure, so the exponent can be lowered to `1`.
    have hu₁ := W1p.ofExponentLE_mem_w1p0Submodule (Fact.out : 1 ≤ p) hu
    rw [← W1p.coeFn_value_ofExponentLE (Fact.out : 1 ≤ p)] at hug
    intro x hx
    obtain ⟨i, j, hxj, hj⟩ := M.mem_frontier_domain_iff.1 hx
    exact M.eqOn_zero_faceOpposite_of_mem_w1p0Submodule ENNReal.one_ne_top hu₁
      (hg.mono (M.closedInterior_subset_domain i))
      (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)) hug) hj hxj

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
    choose g hg hfg using M.exists_continuousOn_closedInterior_eqOn_cellOpen hsob u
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
  have : Fact ((1 : ℝ≥0∞) ≤ (d + 1 : ℕ)) := ⟨by exact_mod_cast d.succ_pos⟩
  have hval := Wkp.value_ofExponentLEL_ae (p := (d + 1 : ℕ)) le_top (s + 1) u
  obtain ⟨f, hf, hf0, huf⟩ := M.exists_continuousOn_domain_eqOn_zero_frontier_of_ne_top
    (ENNReal.natCast_ne_top (d + 1))
    (.inl (by exact_mod_cast (by nlinarith : d < (s + 1) * (d + 1))))
    (Wkp.firstOrder_ofExponentLEL_mem_w1p0Submodule le_top hu)
  exact ⟨f, hf, hf0, hval.symm.trans huf⟩

end TauCeti.SimplicialMesh
