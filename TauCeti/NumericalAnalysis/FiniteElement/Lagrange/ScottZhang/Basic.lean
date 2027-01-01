/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Facet
import TauCeti.Analysis.Sobolev.Wkp.Polynomial

/-!
# The averaged Lagrange projection

For positive degree and finite Sobolev exponent, each global Lagrange node admits a
continuous linear degree of freedom on the Sobolev space of the mesh domain.
The degree of freedom is a polynomial moment over an incident cell or, whenever
possible, an incident facet. Facets lying in the frontier of the mesh region have
priority. This choice ensures that zero-boundary functions have zero coefficients
at the nodes on all such facets. The weight of the moment reproduces the nodal values of
polynomials (`TauCeti.SimplicialMesh.IsScottZhangNodeFunctional.exists_moment`), so each functional
reproduces polynomials on one incident cell
(`TauCeti.SimplicialMesh.IsScottZhangNodeFunctional.exists_apply_eq_of_value_restrictL_ae_eq`). In
dimension one the facets are points, and a functional at a point of a facet evaluates the continuous
representative of its argument there
(`TauCeti.SimplicialMesh.IsScottZhangNodeFunctional.apply_eq_of_mem_faceOpposite`).

Global Lagrange unisolvence and Sobolev conformity assemble the nodal coefficients
into a bounded linear projection onto the discrete Sobolev space. Its restriction
to a cell depends only on the input on the closed-cell patch of that cell. It
preserves the zero-boundary Sobolev subspace.

The facet or cell of a node off the frontier can be taken in a prescribed set `U` of cells whenever
a cell of `U` contains the node
(`TauCeti.SimplicialMesh.exists_scottZhangNodeFunctional_apply_eq`). The projection then
reproduces, on every cell of `U`, each zero-boundary function that is a polynomial on the cells of
`U`, whatever it is elsewhere (`TauCeti.SimplicialMesh.exists_scottZhangProjection`). For a
Lagrange function of a refinement of the mesh and `U` the unrefined cells, the interpolation error
is thus supported on the refined cells.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8, (4.8.7)–(4.8.8).
-/

public section

noncomputable section

open Affine MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k : ℕ} (M : SimplicialMesh (n + 1))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A Scott–Zhang nodal functional is a polynomial moment representing evaluation at a
node. It is supported on an incident facet (using the cell's Sobolev trace), or on an open
cell containing the node if no facet contains it. Facets contained in the frontier of the
mesh region have priority over other facets. -/
inductive IsScottZhangNodeFunctional (hp : p ≠ ⊤) (a : M.globalNodes k) :
    StrongDual ℝ (W1p volume M.domainOpens p) → Prop
  | facet (i : Fin M.numCells) (j : Fin (n + 2))
      (ha : a.val ∈ ((M.cell i).faceOpposite j).closedInterior)
      (hb : (∃ i' : Fin M.numCells, ∃ j' : Fin (n + 2),
        a.val ∈ ((M.cell i').faceOpposite j').closedInterior ∧
        ((M.cell i').faceOpposite j').closedInterior ⊆ frontier M.domain) →
        ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain)
      (g : polynomialsDegLE (Fin (n + 1)) k)
      (T : StrongDual ℝ (W1p volume (M.cell i).cellOpen p))
      (hT : ∀ u, T u = ∫ x in ((M.cell i).faceOpposite j).closedInterior,
        g.val x * (M.cell i).facetTrace finrank_euclideanSpace_fin hp j u x ∂μHE[n])
      (hrep : ∀ (f : polynomialsDegLE (Fin (n + 1)) k) (u : W1p volume (M.cell i).cellOpen p),
        W1p.value u =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f → T u = f.val a) :
      IsScottZhangNodeFunctional hp a (T.comp (W1p.restrictL (M.cellOpen_le_domainOpens i)))
  | cell (i : Fin M.numCells) (ha : a.val ∈ (M.cell i).closedInterior)
      (hface : ∀ i' : Fin M.numCells, ∀ j : Fin (n + 2),
        a.val ∉ ((M.cell i').faceOpposite j).closedInterior)
      (g : polynomialsDegLE (Fin (n + 1)) k)
      (T : StrongDual ℝ (Lp ℝ p (volume.restrict ((M.cell i).cellOpen : Set _))))
      (hT : ∀ u, T u = ∫ x in ((M.cell i).cellOpen : Set _), g.val x * u x)
      (hrep : ∀ (f : polynomialsDegLE (Fin (n + 1)) k)
        (u : Lp ℝ p (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))))),
        u =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f → T u = f.val a) :
      IsScottZhangNodeFunctional hp a
        ((T.comp W1p.value).comp (W1p.restrictL (M.cellOpen_le_domainOpens i)))

/-- At positive degree and finite Sobolev exponent, each global node admits a
Scott–Zhang moment functional. -/
theorem exists_scottZhangNodeFunctional (hk : 0 < k) (hp : p ≠ ⊤)
    (a : M.globalNodes k) :
    ∃ L : StrongDual ℝ (W1p volume M.domainOpens p), M.IsScottZhangNodeFunctional hp a L := by
  classical
  by_cases hface : ∃ i : Fin M.numCells, ∃ j : Fin (n + 2),
    a.val ∈ ((M.cell i).faceOpposite j).closedInterior
  · have hchoose : ∃ i : Fin M.numCells, ∃ j : Fin (n + 2),
        a.val ∈ ((M.cell i).faceOpposite j).closedInterior ∧
        ((∃ i' : Fin M.numCells, ∃ j' : Fin (n + 2),
          a.val ∈ ((M.cell i').faceOpposite j').closedInterior ∧
          ((M.cell i').faceOpposite j').closedInterior ⊆ frontier M.domain) →
          ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain) := by
      by_cases hb : ∃ i : Fin M.numCells, ∃ j : Fin (n + 2),
        a.val ∈ ((M.cell i).faceOpposite j).closedInterior ∧
        ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain
      · obtain ⟨i, j, ha, hj⟩ := hb
        exact ⟨i, j, ha, fun _ ↦ hj⟩
      · obtain ⟨i, j, ha⟩ := hface
        exact ⟨i, j, ha, fun h ↦ (hb h).elim⟩
    obtain ⟨i, j, ha, hj⟩ := hchoose
    obtain ⟨g, hg, T, hT, hrep, -⟩ := (M.cell i).exists_polynomial_facet_moment_functional
      (μ := volume) finrank_euclideanSpace_fin hp j k ha
    exact ⟨_, .facet i j ha hj ⟨g, hg⟩ T hT fun f u hu ↦ hrep f.val f.property u hu⟩
  · obtain ⟨i, α, hα⟩ := (M.mem_globalNodes k).mp a.property
    have ha : a.val ∈ (M.cell i).closedInterior := hα ▸ (M.cell i).node_mem_closedInterior hk α
    obtain ⟨g, hg, T, hT, hrep⟩ :=
      (M.cell i).exists_polynomial_cell_moment_functional finrank_euclideanSpace_fin k ha p
    exact ⟨_, .cell i ha (fun i' j hj ↦ hface ⟨i', j, hj⟩) ⟨g, hg⟩ T hT
      fun f u hu ↦ hrep f.val f.property u hu⟩

/-- **Scott–Zhang functionals preferring a set of cells.** Let `U` be a set of cells. Every global
node `a` admits a Scott–Zhang functional such that, if `a` lies in some cell of `U` but not on the
frontier of the mesh region, there is a cell `i ∈ U` containing `a` on which the functional
reproduces polynomials: it evaluates at `a` every Sobolev function that is a polynomial of degree
at most `k` on the cell `i`. -/
theorem exists_scottZhangNodeFunctional_apply_eq (hk : 0 < k) (hp : p ≠ ⊤)
    (a : M.globalNodes k) (U : Set (Fin M.numCells)) :
    ∃ L : StrongDual ℝ (W1p volume M.domainOpens p), M.IsScottZhangNodeFunctional hp a L ∧
      (a.val ∈ frontier M.domain ∨ ((∃ i ∈ U, a.val ∈ (M.cell i).closedInterior) →
        ∃ i ∈ U, a.val ∈ (M.cell i).closedInterior ∧
          ∀ (u : W1p volume M.domainOpens p) (q : polynomialsDegLE (Fin (n + 1)) k),
            W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[
              volume.restrict ((M.cell i).cellOpen : Set _)] q → L u = q.val a)) := by
  obtain ⟨L₀, hL₀⟩ := M.exists_scottZhangNodeFunctional hk hp a
  by_cases hfr : a.val ∈ frontier M.domain
  · exact ⟨L₀, hL₀, .inl hfr⟩
  by_cases hU : ∃ i ∈ U, a.val ∈ (M.cell i).closedInterior
  swap
  · exact ⟨L₀, hL₀, .inr fun h ↦ (hU h).elim⟩
  obtain ⟨i, hiU, hai⟩ := hU
  by_cases hface : ∃ i' : Fin M.numCells, ∃ j : Fin (n + 2),
      a.val ∈ ((M.cell i').faceOpposite j).closedInterior
  · -- A facet containing `a` meets the cell `i` in a facet of `i`, which also contains `a`.
    obtain ⟨j, haj⟩ : ∃ j, a.val ∈ ((M.cell i).faceOpposite j).closedInterior := by
      obtain ⟨i', j', ha'⟩ := hface
      rcases eq_or_ne i i' with rfl | hii'
      · exact ⟨j', ha'⟩
      · obtain ⟨j, hj⟩ := M.exists_closedInterior_inter_subset_faceOpposite hii'
        exact ⟨j, hj ⟨hai, (M.cell i').closedInterior_faceOpposite_subset_closedInterior j' ha'⟩⟩
    obtain ⟨g, hg, T, hT, hrep, -⟩ := (M.cell i).exists_polynomial_facet_moment_functional
      (μ := volume) finrank_euclideanSpace_fin hp j k haj
    -- No facet in the frontier contains `a`, so the facet of `i` is an admissible choice.
    refine ⟨_, .facet i j haj (fun ⟨_, _, ha, hsub⟩ ↦ (hfr (hsub ha)).elim) ⟨g, hg⟩ T hT
      fun f u hu ↦ hrep f.val f.property u hu, .inr fun _ ↦ ⟨i, hiU, hai, fun u q hq ↦ ?_⟩⟩
    rw [ContinuousLinearMap.comp_apply]
    exact hrep q.val q.property _ hq
  · obtain ⟨g, hg, T, hT, hrep⟩ :=
      (M.cell i).exists_polynomial_cell_moment_functional finrank_euclideanSpace_fin k hai p
    refine ⟨_, .cell i hai (fun i' j hj ↦ hface ⟨i', j, hj⟩) ⟨g, hg⟩ T hT
      fun f u hu ↦ hrep f.val f.property u hu, .inr fun _ ↦ ⟨i, hiU, hai, fun u q hq ↦ ?_⟩⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact hrep q.val q.property _ hq

variable {M} {hp : p ≠ ⊤} {a : M.globalNodes k}
  {L : StrongDual ℝ (W1p volume M.domainOpens p)}

/-- **Scott–Zhang functionals as reproducing moments.** A Scott–Zhang nodal functional at a node `a`
integrates a polynomial weight `g` of degree at most `k`, reproducing evaluation at `a` on such
polynomials, either against the trace on a facet containing `a`, or, if no facet contains `a`,
against the function on a cell containing `a`. -/
theorem IsScottZhangNodeFunctional.exists_moment (hL : M.IsScottZhangNodeFunctional hp a L) :
    (∃ i j, a.val ∈ ((M.cell i).faceOpposite j).closedInterior ∧
      ∃ g ∈ polynomialsDegLE (Fin (n + 1)) k,
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k,
          ∫ x in ((M.cell i).faceOpposite j).closedInterior, g x * f x ∂μHE[n] = f a) ∧
        ∀ u, L u = ∫ x in ((M.cell i).faceOpposite j).closedInterior, g x *
          (M.cell i).facetTrace finrank_euclideanSpace_fin hp j
            (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x ∂μHE[n]) ∨
    ∃ i, a.val ∈ (M.cell i).closedInterior ∧
      (∀ i' j, a.val ∉ ((M.cell i').faceOpposite j).closedInterior) ∧
      ∃ g ∈ polynomialsDegLE (Fin (n + 1)) k,
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k,
          ∫ x in ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            g x * f x = f a) ∧
        ∀ u, L u = ∫ x in ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          g x * W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x := by
  have hbdd (i : Fin M.numCells) :
      Bornology.IsBounded ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    simpa only [Simplex.coe_cellOpen] using (M.cell i).isBounded_interior_closedInterior
  cases hL with
  | facet i j ha _ g T hT hrep =>
    have hrep' := (a.val.integral_moment_eq_eval_iff
      (R := fun (w : W1p volume (M.cell i).cellOpen p) (f : polynomialsDegLE (Fin (n + 1)) k) ↦
        W1p.value w =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f)
      g.val hT
      (fun _ f hf ↦ (M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j
        (contDiff_of_mem_polynomialsDegLE (n := 0) f.property).continuous.continuousOn hf)
      (fun f ↦ ⟨Wkp.firstOrder 0 (Wkp.polynomialL (hbdd i) 1 k f), by
        simpa only [Wkp.value_firstOrder] using
          Wkp.value_polynomialL_ae (hbdd i) 1 k f⟩)).mpr hrep
    exact .inl ⟨i, j, ha, g, g.property, fun f hf ↦ hrep' ⟨f, hf⟩, fun u ↦ hT _⟩
  | cell i ha hface g T hT hrep =>
    exact .inr ⟨i, ha, hface, g, g.property,
      (M.cell i).integral_cellOpen_mul_eq_eval_of_moment hT hrep, fun u ↦ hT _⟩

/-- **Local polynomial reproduction.** A Scott–Zhang nodal functional has an incident cell such that
it evaluates at its node every Sobolev function represented on that cell by a polynomial of degree
at most `k`. -/
theorem IsScottZhangNodeFunctional.exists_apply_eq_of_value_restrictL_ae_eq
    (h : M.IsScottZhangNodeFunctional hp a L) :
    ∃ i, a.val ∈ (M.cell i).closedInterior ∧
      ∀ (u : W1p volume M.domainOpens p) (q : polynomialsDegLE (Fin (n + 1)) k),
        W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[
          volume.restrict ((M.cell i).cellOpen : Set _)] q → L u = q.val a := by
  cases h with
  | facet i j ha _ _ T _ hrep =>
    exact ⟨i, (M.cell i).closedInterior_faceOpposite_subset_closedInterior j ha,
      fun _ q hq ↦ hrep q _ hq⟩
  | cell i ha _ _ T _ hrep => exact ⟨i, ha, fun _ q hq ↦ hrep q _ hq⟩

/-- A Scott–Zhang nodal functional recovers the nodal value of any Sobolev function
represented by a Lagrange function. -/
theorem IsScottZhangNodeFunctional.apply_eq_of_value_ae_eq (h : M.IsScottZhangNodeFunctional hp a L)
    (v : M.lagrangeSpace k) {u : W1p volume M.domainOpens p}
    (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] v) : L u = v.val a := by
  obtain ⟨i, ha, hi⟩ := h.exists_apply_eq_of_value_restrictL_ae_eq
  rw [hi u _ (M.value_restrictL_ae_cellPolynomial v hu i)]
  exact (M.eqOn_cellPolynomial k v i ha).symm

/-- A Scott–Zhang nodal functional evaluates at its node every Sobolev function represented by a
polynomial of degree at most `k`. -/
theorem IsScottZhangNodeFunctional.apply_eq_of_value_ae_eq_polynomial
    (h : M.IsScottZhangNodeFunctional hp a L) (q : polynomialsDegLE (Fin (n + 1)) k)
    {u : W1p volume M.domainOpens p}
    (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] q) : L u = q.val a := by
  obtain ⟨i, -, hi⟩ := h.exists_apply_eq_of_value_restrictL_ae_eq
  exact hi u q ((W1p.value_restrictL_ae _ u).trans (ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (M.cellOpen_le_domainOpens i)) hu))

/-- In dimension one the facets are points, so a Scott–Zhang functional at a point of a facet is
evaluation of the representative continuous on the closed mesh region. -/
theorem IsScottZhangNodeFunctional.apply_eq_of_mem_faceOpposite {M : SimplicialMesh (0 + 1)}
    {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)}
    (hL : M.IsScottZhangNodeFunctional hp a L)
    (hface : ∃ i j, a.val ∈ ((M.cell i).faceOpposite j).closedInterior)
    {u : W1p volume M.domainOpens p} {f : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ}
    (hf : ContinuousOn f M.domain) (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] f) :
    L u = f a := by
  cases hL with
  | cell i _ hface' =>
    obtain ⟨i, j, h⟩ := hface
    exact absurd h (hface' i j)
  | facet i j ha _ g T hT hrep =>
    let K := M.cell i
    let F := (K.faceOpposite j).closedInterior
    have hK : Bornology.IsBounded (K.cellOpen : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
      simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior
    have hF : F.Subsingleton := by
      rw [show F = {(K.faceOpposite j).points 0} from
        Simplex.closedInterior_eq_singleton (K.faceOpposite j)]
      exact subsingleton_singleton
    -- The constant `c = f a` has the same trace on the facet `F = {a}` as `u`.
    let c : polynomialsDegLE (Fin (0 + 1)) k := ⟨fun _ ↦ f a, const_mem_polynomialsDegLE _ k (f a)⟩
    let P : W1p volume K.cellOpen p := Wkp.polynomialL hK 1 k c
    have hP : W1p.value P =ᵐ[volume.restrict (K.cellOpen : Set _)] c := by
      rw [← Wkp.value_one]
      exact Wkp.value_polynomialL_ae hK 1 k c
    set w := W1p.restrictL (M.cellOpen_le_domainOpens i) u
    have hw : W1p.value w =ᵐ[volume.restrict (K.cellOpen : Set _)] f :=
      (W1p.value_restrictL_ae _ u).trans (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)) hu)
    have hcl : closure (K.cellOpen : Set (EuclideanSpace ℝ (Fin (0 + 1)))) ⊆ M.domain := by
      rw [K.closure_cellOpen (K.cellOpen_nonempty (M.affineSpan_cell_eq_top i))]
      exact M.closedInterior_subset_domain i
    have hT' : T w = T P := by
      rw [hT, hT]
      refine integral_congr_ae ?_
      filter_upwards [K.facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j
          (hf.mono hcl) hw,
        K.facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j continuousOn_const hP,
        ae_restrict_mem (K.faceOpposite j).isClosed_closedInterior.measurableSet] with x h₁ h₂ hx
      rw [h₁, h₂, hF hx ha]
    rw [ContinuousLinearMap.comp_apply, hT', hrep c P hP]

/-- A Scott–Zhang nodal functional vanishes on a zero-boundary Sobolev function
if the node belongs to the mesh region's frontier. -/
theorem IsScottZhangNodeFunctional.apply_eq_zero_of_mem_w1p0Submodule
    (h : M.IsScottZhangNodeFunctional hp a L) {u : W1p volume M.domainOpens p}
    (hu : u ∈ w1p0Submodule volume M.domainOpens p)
    (hb : a.val ∈ frontier M.domain) : L u = 0 := by
  have hb' := M.mem_frontier_domain_iff.mp hb
  cases h with
  | facet i j _ hboundary g T hT _ =>
    rw [ContinuousLinearMap.comp_apply, hT,
      (M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule
        finrank_euclideanSpace_fin hp j (M.cellOpen_le_domainOpens i)
        (by simpa only [M.coe_domainOpens, M.frontier_interior_domain] using hboundary hb') hu]
    have hμ : (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[n] := by
      simp
    rw [← hμ]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := p)
      (μ := μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1].restrict
        ((M.cell i).faceOpposite j).closedInterior)] with x hx
    rw [hx]
    simp
  | cell _ _ hface _ _ _ _ =>
    obtain ⟨i, j, ha, -⟩ := hb'
    exact (hface i j ha).elim

/-- A Scott–Zhang nodal functional depends only on the restrictions of the input to
the cells containing the node. -/
theorem IsScottZhangNodeFunctional.apply_eq_of_restrictL_eq
    (h : M.IsScottZhangNodeFunctional hp a L) {u v : W1p volume M.domainOpens p}
    (heq : ∀ i, a.val ∈ (M.cell i).closedInterior →
      W1p.restrictL (M.cellOpen_le_domainOpens i) u =
        W1p.restrictL (M.cellOpen_le_domainOpens i) v) : L u = L v := by
  cases h with
  | facet i j ha _ _ T _ _ =>
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      heq i ((M.cell i).closedInterior_faceOpposite_subset_closedInterior j ha)]
  | cell i ha _ _ T _ _ =>
    simp only [ContinuousLinearMap.comp_apply, heq i ha]

variable (M)

/-- For positive degree and finite Sobolev exponent there exists a continuous linear
projection from the first-order Sobolev space of a mesh domain onto its conforming
Lagrange subspace. The nodal values of the output are Scott–Zhang moment functionals
of the input. The output on each cell depends only on the input restrictions to cells
meeting it. For zero-boundary input, the continuous Lagrange representative of the
output vanishes on the full frontier of the mesh region, and the output belongs to
the zero-boundary Sobolev subspace.

The projection can moreover be chosen to reproduce, on the cells of a prescribed set `U`, every
zero-boundary input represented by a function `f` that vanishes on the frontier and is a
polynomial of degree at most `k` on each cell of `U`: the output is `f` on those cells. This is
the case for a Lagrange function of a refined mesh when `U` consists of the cells left unrefined,
even though the input need not lie in the Lagrange space of `M`. -/
theorem exists_scottZhangProjection (hk : 0 < k) (hp : p ≠ ⊤) (U : Set (Fin M.numCells)) :
    ∃ (I : W1p volume M.domainOpens p →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p)
      (L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p)),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) ∧
      (∀ u (a : M.globalNodes k), ((M.lagrangeEquivW1p k p).symm (I u)).val a = L a u) ∧
      (∀ v : M.lagrangeSubmoduleW1p k M.domainOpens p, I v = v) ∧
      (∀ u v : W1p volume M.domainOpens p, ∀ i : Fin M.numCells,
        (∀ j : Fin M.numCells, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          W1p.restrictL (M.cellOpen_le_domainOpens j) u =
            W1p.restrictL (M.cellOpen_le_domainOpens j) v) →
        EqOn ((M.lagrangeEquivW1p k p).symm (I u)).val
          ((M.lagrangeEquivW1p k p).symm (I v)).val (M.cell i).closedInterior) ∧
      (∀ u ∈ w1p0Submodule volume M.domainOpens p,
        EqOn ((M.lagrangeEquivW1p k p).symm (I u)).val 0 (frontier M.domain) ∧
        (I u : W1p volume M.domainOpens p) ∈ w1p0Submodule volume M.domainOpens p) ∧
      ∀ u ∈ w1p0Submodule volume M.domainOpens p, ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        W1p.value u =ᵐ[volume.restrict M.domainOpens] f → EqOn f 0 (frontier M.domain) →
        (∀ i ∈ U, ∃ q ∈ polynomialsDegLE (Fin (n + 1)) k, EqOn f q (M.cell i).closedInterior) →
        ∀ i ∈ U, EqOn ((M.lagrangeEquivW1p k p).symm (I u)).val f (M.cell i).closedInterior := by
  choose L hL hLU using fun a ↦ M.exists_scottZhangNodeFunctional_apply_eq hk hp a U
  obtain ⟨I, hI, hfix⟩ := M.exists_lagrangeProjection_of_nodalFunctionals (p := p) hk id L
    fun a v ↦ (hL a).apply_eq_of_value_ae_eq v (M.value_lagrangeEquivW1p_ae v)
  refine ⟨I, L, hL, hI, hfix, ?_, ?_, ?_⟩
  · intro u v i heq
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    refine M.eqOn_convexHull_of_eqOn_globalNodes hk
      ((M.lagrangeEquivW1p k p).symm (I u)).property
      ((M.lagrangeEquivW1p k p).symm (I v)).property i subset_rfl ?_
    intro x hx
    rw [Affine.Simplex.convexHull_eq_closedInterior] at hx
    exact (hI u ⟨x, hx.1⟩).trans
      (((hL ⟨x, hx.1⟩).apply_eq_of_restrictL_eq fun j hj ↦
        heq j ⟨x, hx.2, hj⟩).trans (hI v ⟨x, hx.1⟩).symm)
  · intro u hu
    have hzero : EqOn ((M.lagrangeEquivW1p k p).symm (I u)).val 0 (frontier M.domain) := by
      apply (M.eqOn_frontier_iff_eqOn_globalNodes hk
        ((M.lagrangeEquivW1p k p).symm (I u)).property (zero_mem _)).mpr
      intro x hx
      exact (hI u ⟨x, hx.1⟩).trans
        ((hL ⟨x, hx.1⟩).apply_eq_zero_of_mem_w1p0Submodule hu hx.2)
    exact ⟨hzero, by simpa only [LinearEquiv.apply_symm_apply] using
      M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp ((M.lagrangeEquivW1p k p).symm (I u)) hzero⟩
  · intro u hu f hf hf0 hpoly i hi
    set v := (M.lagrangeEquivW1p k p).symm (I u)
    obtain ⟨q, hq, hfq⟩ := hpoly i hi
    -- On the cell `i` both sides are polynomials, so it suffices to compare them at the nodes.
    refine ((M.eqOn_cellPolynomial k v i).trans ?_).trans hfq.symm
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    refine (M.cell i).eqOn_convexHull_of_eqOn_nodes (M.affineSpan_cell_eq_top i) hk
      (M.cellPolynomial k i v).property hq subset_rfl ?_
    rintro _ ⟨⟨α, rfl⟩, hx⟩
    rw [Affine.Simplex.convexHull_eq_closedInterior] at hx
    have hxg := M.range_node_subset_globalNodes k i ⟨α, rfl⟩
    rw [← M.eqOn_cellPolynomial k v i hx, ← hfq hx, hI u ⟨_, hxg⟩]
    rcases hLU ⟨_, hxg⟩ with hfr | hrep
    · rw [(hL ⟨_, hxg⟩).apply_eq_zero_of_mem_w1p0Submodule hu hfr, hf0 hfr, Pi.zero_apply]
    · obtain ⟨i', hi', hxi', hrep⟩ := hrep ⟨i, hi, hx⟩
      obtain ⟨q', hq', hfq'⟩ := hpoly i' hi'
      refine (hrep u ⟨q', hq'⟩ ?_).trans (hfq' hxi').symm
      filter_upwards [W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i') u,
        ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (M.cellOpen_le_domainOpens i')) hf,
        ae_restrict_mem (M.cell i').cellOpen.isOpen.measurableSet] with x h₁ h₂ hx'
      rw [Simplex.coe_cellOpen] at hx'
      rw [h₁, h₂, hfq' (interior_subset hx')]

end TauCeti.SimplicialMesh
