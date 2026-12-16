/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
public import TauCeti.NumericalAnalysis.FiniteElement.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Sobolev conformity of Lagrange finite element spaces

A function of the Lagrange space `TauCeti.SimplicialMesh.lagrangeSpace` of a simplicial mesh is a
polynomial on each closed cell, hence Lipschitz on each closed cell with a common constant. By the
conformity of piecewise Lipschitz functions it is therefore, for every `1 ≤ p ≤ ∞`, the value of
an element of `W^{1,p}` of the open mesh domain, whose weak gradient is its classical gradient,
and, if it vanishes on the frontier of the mesh region and `p < ∞`, of an element of `W^{1,p}_0`.
Conversely, for `p < ∞` a Lagrange function that is the value of an element of `W^{1,p}_0`
vanishes on the frontier: that frontier is the union of the closed boundary facets of the cells
(`TauCeti.SimplicialMesh.frontier_domain_eq_iUnion`), and on such a facet the Sobolev trace of the
zero-boundary function, which vanishes, is the restriction of the cell polynomial.
This is what makes the Lagrange spaces the discrete spaces of a conforming Galerkin method for
second-order elliptic problems.

The Sobolev functions on an open set `Ω` represented by Lagrange functions form the submodule
`TauCeti.SimplicialMesh.lagrangeSubmoduleW1p` of `W^{1,p}(Ω)`, and those of `W^{1,p}_0(Ω)` form
`TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`. Both are finite-dimensional, so the Galerkin
problem in them is a square linear system. Since a Lagrange function is determined by its values
almost everywhere on the open mesh domain
(`TauCeti.SimplicialMesh.eq_of_ae_eq_of_mem_lagrangeSpace`), its Sobolev version gives a linear
equivalence between the Lagrange space and `lagrangeSubmoduleW1p`.

## Main results

* `TauCeti.SimplicialMesh.exists_W1p_of_mem_lagrangeSpace`: a Lagrange function is the value of
  an element of `W^{1,p}` of the open mesh domain, with its classical gradient as weak gradient.
* `TauCeti.SimplicialMesh.exists_W1p0_of_mem_lagrangeSpace`: for `p < ∞`, a Lagrange function
  vanishing on the frontier of the mesh region is the value of an element of `W^{1,p}_0`.
* `TauCeti.SimplicialMesh.eqOn_zero_frontier_of_mem_w1p0Submodule`: conversely, for `p < ∞`, a
  Lagrange function that is the value of an element of `W^{1,p}_0` vanishes on the frontier, so
  that the Sobolev version of a Lagrange function lies in `W^{1,p}_0` iff the function vanishes
  on the frontier (`TauCeti.SimplicialMesh.coe_lagrangeEquivW1p_mem_w1p0Submodule_iff`).
* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`, `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`:
  the Lagrange finite element functions in `W^{1,p}(Ω)` and in `W^{1,p}_0(Ω)`, both
  finite-dimensional.
* `TauCeti.SimplicialMesh.lagrangeEquivW1p`: the linear equivalence between the Lagrange space
  and `lagrangeSubmoduleW1p` of the open mesh domain, so that at positive degree the dimension of
  `lagrangeSubmoduleW1p` is the number of global nodes
  (`TauCeti.SimplicialMesh.finrank_lagrangeSubmoduleW1p`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3, (3.3.17).
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal Gradient Topology

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A Lagrange function is Lipschitz on every closed cell of the mesh with one common constant. -/
theorem exists_lipschitzOnWith_of_mem_lagrangeSpace (hf : f ∈ M.lagrangeSpace k) :
    ∃ K, ∀ i, LipschitzOnWith K f (M.cell i).closedInterior := by
  refine M.exists_lipschitzOnWith_of_contDiffOn (n := 1) (fun i => ?_) one_ne_zero
  obtain ⟨q, hq, hfq⟩ := (M.mem_lagrangeSpace_iff.mp hf).2 i
  exact (contDiff_of_mem_polynomialsDegLE hq).contDiffOn.congr hfq

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Conformity of the Lagrange space in `W^{1,p}`.** A Lagrange function is the value of an
element of `W^{1,p}` of the open mesh domain, for every `1 ≤ p ≤ ∞`, and its weak gradient is its
classical gradient almost everywhere. Ern–Guermond I, Theorem 18.8; Brenner–Scott (3.3.17). -/
theorem exists_W1p_of_mem_lagrangeSpace (hf : f ∈ M.lagrangeSpace k) :
    ∃ u : W1p volume M.domainOpens p, W1p.value u =ᵐ[volume.restrict M.domainOpens] f ∧
      W1p.gradient u =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  obtain ⟨K, hK⟩ := M.exists_lipschitzOnWith_of_mem_lagrangeSpace hf
  exact M.exists_W1p_of_lipschitzOnWith hK

/-- **Conformity of the Lagrange space in `W^{1,p}_0`.** For `1 ≤ p < ∞`, a Lagrange function that
vanishes on the frontier of the mesh region is the value of an element of `W^{1,p}_0` of the open
mesh domain, and its weak gradient is its classical gradient almost everywhere. -/
theorem exists_W1p0_of_mem_lagrangeSpace (hp : p ≠ ∞) (hf : f ∈ M.lagrangeSpace k)
    (h0 : EqOn f 0 (frontier M.domain)) :
    ∃ u : W1p0 volume M.domainOpens p,
      W1p.value (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f ∧
        W1p.gradient (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] ∇ f := by
  obtain ⟨K, hK⟩ := M.exists_lipschitzOnWith_of_mem_lagrangeSpace hf
  exact M.exists_W1p0_of_lipschitzOnWith hp hK h0

variable (k Ω p)

/-- The Lagrange finite element functions in `W^{1,p}(Ω)`: the Sobolev functions on `Ω` whose
value is almost everywhere on `Ω` a function of the Lagrange space of degree `k` of the mesh. -/
def lagrangeSubmoduleW1p : Submodule ℝ (W1p volume Ω p) where
  carrier := {u | ∃ v ∈ M.lagrangeSpace k, W1p.value u =ᵐ[volume.restrict (Ω : Set _)] v}
  zero_mem' := ⟨0, zero_mem _, W1p.value_zero_ae⟩
  add_mem' := by
    rintro u w ⟨v, hv, huv⟩ ⟨v', hv', hwv⟩
    exact ⟨v + v', add_mem hv hv', W1p.value_add_ae_of_ae_eq huv hwv⟩
  smul_mem' := by
    rintro c u ⟨v, hv, huv⟩
    exact ⟨c • v, Submodule.smul_mem _ c hv, W1p.value_smul_ae_of_ae_eq c huv⟩

/-- The Lagrange finite element functions in `W^{1,p}_0(Ω)`: the elements of `W^{1,p}_0(Ω)`
lying in `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`. -/
def lagrangeSubmoduleW1p0 : Submodule ℝ (W1p0 volume Ω p) :=
  (M.lagrangeSubmoduleW1p k Ω p).comap (W1p0 volume Ω p).subtype

variable {k Ω p}

/-- Membership in `lagrangeSubmoduleW1p`: the value is almost everywhere on `Ω` a Lagrange
function. -/
theorem mem_lagrangeSubmoduleW1p_iff {u : W1p volume Ω p} :
    u ∈ M.lagrangeSubmoduleW1p k Ω p ↔
      ∃ v ∈ M.lagrangeSpace k, W1p.value u =ᵐ[volume.restrict (Ω : Set _)] v :=
  Iff.rfl

/-- Membership in `lagrangeSubmoduleW1p0`: the underlying element of `W^{1,p}(Ω)` lies in
`lagrangeSubmoduleW1p`. -/
@[simp]
theorem mem_lagrangeSubmoduleW1p0_iff {u : W1p0 volume Ω p} :
    u ∈ M.lagrangeSubmoduleW1p0 k Ω p ↔
      (u : W1p volume Ω p) ∈ M.lagrangeSubmoduleW1p k Ω p :=
  Iff.rfl

/-- The Lagrange finite element functions in `W^{1,p}(Ω)` form a finite-dimensional space, for
every open set `Ω`. -/
instance finiteDimensional_lagrangeSubmoduleW1p :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p k Ω p) := by
  -- The pairs `(v, u)` of a Lagrange function and a Sobolev function with value `v` on `Ω` form
  -- a space that injects into the Lagrange space, because the value determines a Sobolev
  -- function, and that projects onto `lagrangeSubmoduleW1p`.
  let G : Submodule ℝ (M.lagrangeSpace k × W1p volume Ω p) :=
    { carrier := {x | W1p.value x.2 =ᵐ[volume.restrict (Ω : Set _)] (x.1 : _ → ℝ)}
      zero_mem' := W1p.value_zero_ae
      add_mem' := fun hx hy => W1p.value_add_ae_of_ae_eq hx hy
      smul_mem' := fun c _ hx => W1p.value_smul_ae_of_ae_eq c hx }
  have hinj : Function.Injective ((LinearMap.fst ℝ _ _).comp G.subtype) := fun x y hxy => by
    have h1 : x.val.1 = y.val.1 := by simpa using hxy
    refine Subtype.ext (Prod.ext h1 (W1p.ext_value_ae ?_))
    have hx : W1p.value x.val.2 =ᵐ[volume.restrict (Ω : Set _)] (x.val.1 : _ → ℝ) := x.property
    have hy : W1p.value y.val.2 =ᵐ[volume.restrict (Ω : Set _)] (y.val.1 : _ → ℝ) := y.property
    rw [h1] at hx
    exact hx.trans hy.symm
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective _ hinj
  refine Submodule.finiteDimensional_of_le (S₂ := G.map (LinearMap.snd ℝ _ _)) ?_
  rintro u ⟨v, hv, huv⟩
  exact ⟨(⟨v, hv⟩, u), huv, rfl⟩

/-- The Lagrange finite element functions in `W^{1,p}_0(Ω)` form a finite-dimensional space, for
every open set `Ω`. -/
instance finiteDimensional_lagrangeSubmoduleW1p0 :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p0 k Ω p) :=
  FiniteDimensional.of_injective (V₂ := M.lagrangeSubmoduleW1p k Ω p)
    ((W1p0 volume Ω p).subtype.restrict fun _ hu => M.mem_lagrangeSubmoduleW1p0_iff.mp hu)
    -- The restricted map keeps the underlying element of `W^{1,p}(Ω)`.
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext_iff.mp h :))

variable (p) in
/-- The Sobolev version of a Lagrange function: an element of `W^{1,p}` of the open mesh domain
whose value is almost everywhere the function; bundled as
`TauCeti.SimplicialMesh.lagrangeEquivW1p`. -/
private def lagrangeW1p (v : M.lagrangeSpace k) : W1p volume M.domainOpens p :=
  (M.exists_W1p_of_mem_lagrangeSpace v.property).choose

private theorem value_lagrangeW1p_ae (v : M.lagrangeSpace k) :
    W1p.value (M.lagrangeW1p p v) =ᵐ[volume.restrict M.domainOpens] v :=
  (M.exists_W1p_of_mem_lagrangeSpace v.property).choose_spec.1

private theorem gradient_lagrangeW1p_ae (v : M.lagrangeSpace k) :
    W1p.gradient (M.lagrangeW1p p v) =ᵐ[volume.restrict M.domainOpens] ∇ (v : _ → ℝ) :=
  (M.exists_W1p_of_mem_lagrangeSpace v.property).choose_spec.2

variable (k p) in
/-- `TauCeti.SimplicialMesh.lagrangeW1p` as a linear map into `lagrangeSubmoduleW1p` of the open
mesh domain. -/
private def lagrangeToW1p :
    M.lagrangeSpace k →ₗ[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p where
  toFun v := ⟨M.lagrangeW1p p v, v, v.property, M.value_lagrangeW1p_ae v⟩
  map_add' v w := Subtype.ext <| W1p.ext_value_ae <| (M.value_lagrangeW1p_ae (v + w)).trans
    (W1p.value_add_ae_of_ae_eq (M.value_lagrangeW1p_ae v) (M.value_lagrangeW1p_ae w)).symm
  map_smul' c v := Subtype.ext <| W1p.ext_value_ae <| (M.value_lagrangeW1p_ae (c • v)).trans
    (W1p.value_smul_ae_of_ae_eq c (M.value_lagrangeW1p_ae v)).symm

/-- The underlying Sobolev function of `TauCeti.SimplicialMesh.lagrangeToW1p` is
`TauCeti.SimplicialMesh.lagrangeW1p`. -/
private theorem coe_lagrangeToW1p (v : M.lagrangeSpace k) :
    (M.lagrangeToW1p k p v : W1p volume M.domainOpens p) = M.lagrangeW1p p v :=
  rfl

private theorem lagrangeToW1p_bijective : Function.Bijective (M.lagrangeToW1p k p) := by
  refine ⟨fun v w h => Subtype.ext (M.eq_of_ae_eq_of_mem_lagrangeSpace (μ := volume) v.property
    w.property ?_),
    fun u => ?_⟩
  · have hvw := congrArg Subtype.val h
    rw [coe_lagrangeToW1p, coe_lagrangeToW1p] at hvw
    have hv := M.value_lagrangeW1p_ae (p := p) v
    rw [hvw] at hv
    exact hv.symm.trans (M.value_lagrangeW1p_ae w)
  · obtain ⟨v, hv, huv⟩ := u.property
    exact ⟨⟨v, hv⟩,
      Subtype.ext (W1p.ext_value_ae ((M.value_lagrangeW1p_ae ⟨v, hv⟩).trans huv.symm))⟩

variable (k p) in
/-- **The Sobolev version of a Lagrange function**, as a linear equivalence between the Lagrange
space and the Lagrange finite element functions in `W^{1,p}` of the open mesh domain: it sends a
Lagrange function `v` to the unique element of `W^{1,p}` whose value is almost everywhere `v`. -/
def lagrangeEquivW1p : M.lagrangeSpace k ≃ₗ[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p :=
  LinearEquiv.ofBijective (M.lagrangeToW1p k p) M.lagrangeToW1p_bijective

/-- The value of the Sobolev version of a Lagrange function is the function, almost everywhere on
the open mesh domain. -/
theorem value_lagrangeEquivW1p_ae (v : M.lagrangeSpace k) :
    W1p.value (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)
      =ᵐ[volume.restrict M.domainOpens] v := by
  rw [lagrangeEquivW1p, LinearEquiv.ofBijective_apply, coe_lagrangeToW1p]
  exact M.value_lagrangeW1p_ae v

/-- The weak gradient of the Sobolev version of a Lagrange function is its classical gradient,
almost everywhere on the open mesh domain. -/
theorem gradient_lagrangeEquivW1p_ae (v : M.lagrangeSpace k) :
    W1p.gradient (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)
      =ᵐ[volume.restrict M.domainOpens] ∇ (v : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [lagrangeEquivW1p, LinearEquiv.ofBijective_apply, coe_lagrangeToW1p]
  exact M.gradient_lagrangeW1p_ae v

/-- The Sobolev version of a Lagrange function `v` is the element of `W^{1,p}` of the open mesh
domain whose value is almost everywhere `v`. -/
theorem coe_lagrangeEquivW1p_eq_iff (v : M.lagrangeSpace k) (u : W1p volume M.domainOpens p) :
    (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u ↔
      W1p.value u =ᵐ[volume.restrict M.domainOpens] v := by
  refine ⟨fun h => h ▸ M.value_lagrangeEquivW1p_ae v, fun h => ?_⟩
  exact W1p.ext_value_ae ((M.value_lagrangeEquivW1p_ae v).trans h.symm)

/-- The Sobolev version of a Lagrange function does not depend on the degree at which it is
taken. -/
theorem coe_lagrangeEquivW1p_of_le {l : ℕ} (hkl : k ≤ l) (v : M.lagrangeSpace k) :
    (M.lagrangeEquivW1p l p ⟨v, M.lagrangeSpace_mono hkl v.property⟩ :
        W1p volume M.domainOpens p) = M.lagrangeEquivW1p k p v :=
  (M.coe_lagrangeEquivW1p_eq_iff _ _).2 (M.value_lagrangeEquivW1p_ae v)

/-- Restricting a Sobolev function represented by a Lagrange function to an open cell gives
the cell polynomial almost everywhere. -/
theorem value_restrictL_ae_cellPolynomial (v : M.lagrangeSpace k)
    {u : W1p volume M.domainOpens p} (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] v)
    (i : Fin M.numCells) :
    W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[
      volume.restrict ((M.cell i).cellOpen : Set _)] M.cellPolynomial k i v := by
  refine (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u).trans
    (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (M.cellOpen_le_domainOpens i)) hu) ?_)
  exact ((M.eqOn_cellPolynomial k v i).mono (M.cell i).cellOpen_subset_closedInterior).aeEq_restrict
    ((M.cell i).cellOpen).isOpen.measurableSet

/-- On each closed cell of a mesh, the value and weak gradient of a Sobolev Lagrange function
on the open mesh domain agree almost everywhere with a polynomial of degree at most `k` and its
classical gradient, respectively, for `1 ≤ p ≤ ∞`. -/
theorem exists_cellPolynomial_ae_eq_value_gradient
    {u : W1p volume M.domainOpens p} (hu : u ∈ M.lagrangeSubmoduleW1p k M.domainOpens p)
    (i : Fin M.numCells) :
    ∃ q ∈ polynomialsDegLE (Fin d) k,
      W1p.value u =ᵐ[volume.restrict (M.cell i).closedInterior] q ∧
        W1p.gradient u =ᵐ[volume.restrict (M.cell i).closedInterior] ∇ q := by
  obtain ⟨v, hv, huv⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp hu
  have hg := M.gradient_lagrangeEquivW1p_ae (p := p) ⟨v, hv⟩
  rw [(M.coe_lagrangeEquivW1p_eq_iff ⟨v, hv⟩ u).2 huv] at hg
  let q := M.cellPolynomial k i ⟨v, hv⟩
  have hvq := M.eqOn_cellPolynomial k ⟨v, hv⟩ i
  refine ⟨q, q.property, ?_⟩
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume]
  have hv' : W1p.value u =ᵐ[volume.restrict (interior (M.cell i).closedInterior)] v :=
    ae_restrict_of_ae_restrict_of_subset (M.interior_closedInterior_subset_domainOpens i) huv
  have hg' : W1p.gradient u =ᵐ[volume.restrict (interior (M.cell i).closedInterior)] ∇ v :=
    ae_restrict_of_ae_restrict_of_subset (M.interior_closedInterior_subset_domainOpens i) hg
  refine ⟨hv'.trans ((hvq.mono interior_subset).aeEq_restrict isOpen_interior.measurableSet),
    hg'.trans (ae_restrict_of_forall_mem isOpen_interior.measurableSet fun x hx => ?_)⟩
  exact (hvq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)).gradient_eq

/-- For `p < ∞`, the Sobolev version of a Lagrange function vanishing on the frontier of the mesh
region lies in `W^{1,p}_0` of the open mesh domain. -/
theorem coe_lagrangeEquivW1p_mem_w1p0Submodule (hp : p ≠ ∞) (v : M.lagrangeSpace k)
    (h0 : EqOn (v : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain)) :
    (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
      w1p0Submodule volume M.domainOpens p := by
  obtain ⟨u, hu, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace hp v.property h0
  rw [(M.coe_lagrangeEquivW1p_eq_iff v _).2 hu]
  exact u.property

/-- **Zero boundary values of Lagrange functions.** For `1 ≤ p < ∞`, a Lagrange function that is
the value of an element of `W^{1,p}_0` of the open mesh domain vanishes on the frontier of the
mesh region. This is the converse of `TauCeti.SimplicialMesh.exists_W1p0_of_mem_lagrangeSpace`. -/
theorem eqOn_zero_frontier_of_mem_w1p0Submodule (hp : p ≠ ∞) (hf : f ∈ M.lagrangeSpace k)
    {u : W1p volume M.domainOpens p} (hu : u ∈ w1p0Submodule volume M.domainOpens p)
    (huf : W1p.value u =ᵐ[volume.restrict M.domainOpens] f) :
    EqOn f 0 (frontier M.domain) := by
  intro x hx
  cases d with
  | zero =>
    -- In dimension zero the ambient space is a point, and frontiers are empty.
    have hne : M.domain.Nonempty := closure_nonempty_iff.mp ⟨x, frontier_subset_closure hx⟩
    rw [Subsingleton.eq_univ_of_nonempty hne, frontier_univ] at hx
    exact absurd hx (notMem_empty x)
  | succ n =>
  -- The point lies in a closed boundary facet of a cell, where the cell polynomial of `f` is
  -- the trace of `u`, which vanishes because `u` has zero boundary values.
  obtain ⟨i, j, hb, hxF⟩ := M.exists_isBoundaryFacet_of_mem_frontier hx
  obtain ⟨q, hq, hfq⟩ := (M.mem_lagrangeSpace_iff.mp hf).2 i
  have hF : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  have hK := M.cellOpen_le_domainOpens i
  have hface : ((M.cell i).faceOpposite j).closedInterior ⊆
      frontier (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [M.coe_domainOpens, M.frontier_interior_domain]
    exact hb.closedInterior_subset_frontier
  have hqc : Continuous q := (contDiff_of_mem_polynomialsDegLE (n := 0) hq).continuous
  have hs : ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ M.domainOpens :=
    SetLike.coe_subset_coe.mpr hK
  have hvalue : W1p.value (W1p.restrictL hK u) =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)]
      q := by
    have hu' : W1p.value u =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f :=
      ae_restrict_of_ae_restrict_of_subset hs huf
    refine (W1p.value_restrictL_ae hK u).trans (hu'.trans ?_)
    refine (hfq.mono ?_).aeEq_restrict (M.cell i).cellOpen.isOpen.measurableSet
    rw [Affine.Simplex.coe_cellOpen]
    exact interior_subset
  have htrace := (M.cell i).facetTrace_ae_eq_of_continuousOn hF hp j hqc.continuousOn hvalue
  rw [(M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule hF hp j hK hface hu] at htrace
  have hq0 := htrace.symm.trans (Lp.coeFn_zero _ _ _)
  rw [hF, Measure.ae_restrict_euclideanHausdorffMeasure] at hq0
  have hqF := ((M.cell i).faceOpposite j).eqOn_closedInterior_of_ae_eq_hausdorffMeasure
    hqc.continuousOn continuousOn_const hq0
  rw [hfq ((M.cell i).closedInterior_faceOpposite_subset_closedInterior j hxF)]
  exact hqF hxF

/-- For `1 ≤ p < ∞`, the Sobolev version of a Lagrange function lies in `W^{1,p}_0` of the open
mesh domain iff the function vanishes on the frontier of the mesh region. -/
theorem coe_lagrangeEquivW1p_mem_w1p0Submodule_iff (hp : p ≠ ∞) (v : M.lagrangeSpace k) :
    (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
        w1p0Submodule volume M.domainOpens p ↔
      EqOn (v : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain) :=
  ⟨fun h => M.eqOn_zero_frontier_of_mem_w1p0Submodule hp v.property h
    (M.value_lagrangeEquivW1p_ae v), M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp v⟩

/-- At positive degree the dimension of the Lagrange finite element functions in `W^{1,p}` of the
open mesh domain is the number of distinct global nodes. -/
theorem finrank_lagrangeSubmoduleW1p (hk : 0 < k) :
    Module.finrank ℝ (M.lagrangeSubmoduleW1p k M.domainOpens p) = Nat.card (M.globalNodes k) :=
  (M.lagrangeEquivW1p k p).finrank_eq.symm.trans (M.finrank_lagrangeSpace k hk)

end SimplicialMesh

end TauCeti
