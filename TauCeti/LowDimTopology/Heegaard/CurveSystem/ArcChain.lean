/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.CyclesOver
public import TauCeti.AlgebraicTopology.Singular.AddCircle.PositiveArc
public import TauCeti.LowDimTopology.Heegaard.CurveSystem
import TauCeti.GroupTheory.Perm.SummationByParts

/-!
# Singular chains carried by a marked system of circles

Let `S` be a system of `n` disjoint circles in a space `X`, parametrized by `ℝ / pℤ`, and let `P`
be a finite set of marked points on the circles. The marked points cut the circles that carry them
into arcs, one from each marked point `x` to the next marked point `S.next hP x` on its circle. An
integer function `c` on `P` is thus a `1`-chain made of arcs, with coefficient `c x` on the arc
starting at `x`; this file turns it into the singular `1`-chain `S.arcChain hc hP c` of `X` and
computes with it in the first singular homology of `X`.

The class `S.circuitClass hc i` of the `i`-th circle in `H₁(X; ℤ)` is the image of the circuit class
of `ℝ / pℤ`. Two facts relate arcs and circles.

* The arcs of one circle add up to the circle: if every circle carries a marked point, the chain
  with coefficient `a i` on all arcs of the `i`-th circle represents `∑ i, a i • [S i]`
  (`TauCeti.CircleSystem.H₁AddEquivHomology_mk_arcChain`).
* Only the boundary of an arc chain matters modulo the circles: if the boundary of `c` is
  `∑ k, ([y k] - [x k])`, and `γ k` is any path from `x k` to `y k` inside one of the circles, then
  `S.arcChain hc hP c - ∑ k, γ k` is a cycle whose class is a combination of the `[S i]`
  (`TauCeti.CircleSystem.exists_arcChain_sub_sum_pathChain`). A path inside a circle may wind any
  number of times, in either direction, and this ambiguity is a multiple of the class of the circle.
  The same holds for chains on marked points relabelled by an equivalence that intertwines the
  successors (`TauCeti.CircleSystem.exists_arcChain_comp_symm_sub_sum_pathChain`), as for the points
  of a Heegaard diagram drawn by circles.

For the attaching circles of a Heegaard diagram, marked at the intersection points of the two
families, these are the computations behind the class `ε(x, y)` of two generators.

## Main definitions

* `TauCeti.CircleSystem.arc`: the arc from a marked point to the next one.
* `TauCeti.CircleSystem.arcChain`: the singular `1`-chain of an integer function on the arcs.
* `TauCeti.CircleSystem.circuitClass`: the class of a circle in `H₁(X; ℤ)`.

## Main results

* `TauCeti.CircleSystem.arc_notMem` and `TauCeti.CircleSystem.arc_eq_arc_iff`: the arcs meet the
  marked points only in their ends, and their interiors are disjoint and embedded.
* `TauCeti.CircleSystem.iUnion_range_arc`: if every circle carries a marked point, the arcs cover
  the circles.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Set TauCeti.HurewiczOne unitInterval

namespace TauCeti

namespace CircleSystem

variable {n : ℕ} {p : ℝ} {X : Type} [TopologicalSpace X]
  (S : CircleSystem n (AddCircle p) X) (hc : ∀ i, Continuous (S.curve i)) {P : Set X} [Finite P]
  (hP : P ⊆ S.support)

/-- The parametrization of the `i`-th circle, as a continuous map. -/
def curveMap (i : Fin n) : C(AddCircle p, X) :=
  ⟨S.curve i, hc i⟩

@[simp]
theorem curveMap_apply (i : Fin n) (θ : AddCircle p) : S.curveMap hc i θ = S.curve i θ :=
  (rfl)

/-- The class in `H₁(X; ℤ)` of the `i`-th circle, run once in the direction of its
parametrization. -/
def circuitClass (i : Fin n) : ((singularChains ℤ).obj (TopCat.of X)).homology 1 :=
  singularHomologyMap ℤ 1 (S.curveMap hc i) (AddCircle.fundamentalClass p)

theorem circuitClass_def (i : Fin n) : S.circuitClass hc i =
    singularHomologyMap ℤ 1 (S.curveMap hc i) (AddCircle.fundamentalClass p) :=
  (rfl)

/-! ### The arcs between marked points -/

variable [Fact (0 < p)]

/-- The arc of a marked system of circles from a marked point to the next marked point on its
circle, in the positive direction. If the point is the only marked point of its circle, the arc runs
once around the circle. -/
def arc (x : P) : C(I, X) :=
  (S.curveMap hc (S.markedEquiv hP x).1).comp
    (AddCircle.positiveArc ((S.markedEquiv hP x).2 : AddCircle p)
      ((S.markedParams P (S.markedEquiv hP x).1).cyclicSucc
        (S.markedEquiv hP x).2)).toContinuousMap

/-- The arc starting at the marked point with parameter `θ` on the `i`-th circle is the image under
the parametrization of the positive arc from `θ` to its cyclic successor among the marked
parameters. -/
@[simp]
theorem arc_curve {i : Fin n} {θ : AddCircle p} (h : S.curve i θ ∈ P) :
    S.arc hc hP ⟨S.curve i θ, h⟩ = (S.curveMap hc i).comp
      (AddCircle.positiveArc θ ((S.markedParams P i).cyclicSucc
        ⟨θ, S.mem_markedParams.2 h⟩)).toContinuousMap := by
  suffices ∀ y y' : Σ i, S.markedParams P i, y = y' →
      (S.curveMap hc y.1).comp (AddCircle.positiveArc (y.2 : AddCircle p)
        ((S.markedParams P y.1).cyclicSucc y.2)).toContinuousMap =
      (S.curveMap hc y'.1).comp (AddCircle.positiveArc (y'.2 : AddCircle p)
        ((S.markedParams P y'.1).cyclicSucc y'.2)).toContinuousMap from
    this _ _ (S.markedEquiv_curve hP h)
  rintro y _ rfl
  rfl

/-- The arc starting at a marked point starts there. -/
@[simp]
theorem arc_apply_zero (x : P) : S.arc hc hP x 0 = x := by
  obtain ⟨⟨i, θ, hθ⟩, rfl⟩ := (S.markedEquiv hP).symm.surjective x
  simp

/-- The arc starting at a marked point ends at the next marked point. -/
@[simp]
theorem arc_apply_one (x : P) : S.arc hc hP x 1 = S.next hP x := by
  obtain ⟨⟨i, θ, hθ⟩, rfl⟩ := (S.markedEquiv hP).symm.surjective x
  simp

/-- The arcs run along the circles. -/
theorem arc_mem_support (x : P) (t : I) : S.arc hc hP x t ∈ S.support := by
  obtain ⟨⟨i, θ, hθ⟩, rfl⟩ := (S.markedEquiv hP).symm.surjective x
  simp

/-- The interior of an arc contains no marked point. -/
theorem arc_notMem (x : P) {t : I} (ht₀ : 0 < t) (ht₁ : t < 1) : S.arc hc hP x t ∉ P := by
  obtain ⟨⟨i, θ⟩, rfl⟩ := (S.markedEquiv hP).symm.surjective x
  rw [markedEquiv_symm_apply, arc_curve]
  exact fun h ↦ AddCircle.positiveArc_cyclicSucc_notMem θ ht₀ ht₁ (S.mem_markedParams.2 h)

/-- **The arcs do not overlap.** An interior point of an arc lies on no other arc, and the arc
passes through it only once. -/
theorem arc_eq_arc_iff {x x' : P} {t t' : I} (ht₀ : 0 < t) (ht₁ : t < 1) :
    S.arc hc hP x' t' = S.arc hc hP x t ↔ x' = x ∧ t' = t := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨⟨i, θ⟩, rfl⟩ := (S.markedEquiv hP).symm.surjective x
  obtain ⟨⟨i', θ'⟩, rfl⟩ := (S.markedEquiv hP).symm.surjective x'
  rw [markedEquiv_symm_apply, markedEquiv_symm_apply, arc_curve, arc_curve] at h
  obtain rfl : i' = i := by
    by_contra hne
    exact disjoint_left.1 (S.pairwise_disjoint_range hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
  obtain ⟨rfl, rfl⟩ := (AddCircle.positiveArc_cyclicSucc_eq_iff ht₀ ht₁).1
    (S.curve_injective i' h)
  exact ⟨rfl, rfl⟩

/-- **The arcs cover the circles.** If every circle carries a marked point, the arcs make up all of
the circles. -/
theorem iUnion_range_arc (h : ∀ i, (S.markedParams P i).Nonempty) :
    ⋃ x, range (S.arc hc hP x) = S.support := by
  refine (iUnion_subset fun x ↦ range_subset_iff.2 (S.arc_mem_support hc hP x)).antisymm fun x hx ↦
    ?_
  obtain ⟨i, θ, rfl⟩ := S.mem_support.1 hx
  obtain ⟨φ, t, rfl⟩ := AddCircle.exists_positiveArc_cyclicSucc_eq (h i) θ
  exact mem_iUnion.2 ⟨⟨S.curve i φ, S.mem_markedParams.1 φ.property⟩, t, by
    rw [arc_curve, ContinuousMap.comp_apply, curveMap_apply, Path.coe_toContinuousMap]⟩

/-- The singular `1`-chain of an integer function on the marked points, read as a chain on the arcs:
the coefficient at `x` is that of the arc starting at `x`. -/
def arcChain : (P → ℤ) →+ ((singularChains ℤ).obj (TopCat.of X)).X 1 :=
  letI := Fintype.ofFinite P
  (Fintype.linearCombination ℤ fun x ↦
    pathChain ℤ (X := TopCat.of X) (S.arc hc hP x)).toAddMonoidHom

theorem arcChain_apply [Fintype P] (c : P → ℤ) :
    S.arcChain hc hP c = ∑ x, c x • pathChain ℤ (X := TopCat.of X) (S.arc hc hP x) := by
  rw [arcChain, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply]
  exact Finset.sum_congr (congrArg (@Finset.univ P) (Subsingleton.elim _ _)) fun x _ ↦
    int_smul_eq_zsmul _ _ _

/-- The arc chain of `c`, sorted by circles: on the `i`-th circle it is the image of a chain of
positive arcs of `ℝ / pℤ`. -/
theorem arcChain_eq_sum_map [∀ i, Fintype (S.markedParams P i)] (c : P → ℤ) :
    S.arcChain hc hP c = ∑ i, ((singularChains ℤ).map (TopCat.ofHom (S.curveMap hc i))).f 1
      (∑ θ : S.markedParams P i, c ⟨S.curve i θ, S.mem_markedParams.1 θ.property⟩ •
        pathChain ℤ (X := TopCat.of (AddCircle p)) (AddCircle.positiveArc (θ : AddCircle p)
          ((S.markedParams P i).cyclicSucc θ)).toContinuousMap) := by
  let := Fintype.ofFinite P
  rw [arcChain_apply, ← Equiv.sum_comp (S.markedEquiv hP).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [map_zsmul, singularChains_map_f_pathChain, ConcreteCategory.hom_ofHom, markedEquiv_symm_apply,
    arc_curve]

/-- **The boundary of an arc chain.** The coefficient at a marked point is that of the arc ending
there minus that of the arc starting there. -/
theorem singularChains_d_arcChain [Fintype P] (c : P → ℤ) :
    ((singularChains ℤ).obj (TopCat.of X)).d 1 0 (S.arcChain hc hP c) =
      ∑ x, (c ((S.next hP).symm x) - c x) • pointChain ℤ (X := TopCat.of X) (x : X) := by
  rw [arcChain_apply, map_sum]
  simp only [map_zsmul, singularChains_d_pathChain, arc_apply_zero, arc_apply_one, zsmul_sub,
    sub_zsmul, Finset.sum_sub_distrib, ← sub_eq_add_neg]
  congr 1
  exact (S.next hP).sum_comp' Finset.univ
    (fun y x ↦ c x • pointChain ℤ (X := TopCat.of X) (y : X)) (by simp)

/-- An arc chain with the same coefficient on the arc ending at each marked point as on the arc
starting there is a cycle. -/
theorem arcChain_mem_cycles₁ {c : P → ℤ} (h : ∀ x, c ((S.next hP).symm x) = c x) :
    S.arcChain hc hP c ∈ cycles₁ ℤ (TopCat.of X) := by
  let := Fintype.ofFinite P
  exact mem_cycles₁ (by simp [singularChains_d_arcChain, h])

/-! ### Arc chains made of whole circles -/

/-- An arc chain with the same coefficient `a i` on all the arcs of the `i`-th circle is a cycle. -/
theorem arcChain_mem_cycles₁_of_eq_index {c : P → ℤ} {a : Fin n → ℤ}
    (hca : ∀ x, c x = a (S.index ⟨x, hP x.property⟩)) :
    S.arcChain hc hP c ∈ cycles₁ ℤ (TopCat.of X) :=
  S.arcChain_mem_cycles₁ hc hP fun x ↦ by
    rw [hca, hca, ← S.index_next hP ((S.next hP).symm x)]
    simp

/-- **The arcs of a circle add up to the circle.** If every circle carries a marked point, the arc
chain with coefficient `a i` on all the arcs of the `i`-th circle represents `∑ i, a i • [S i]`. -/
theorem H₁AddEquivHomology_mk_arcChain (hne : ∀ i, (S.markedParams P i).Nonempty) {c : P → ℤ}
    {a : Fin n → ℤ} (hca : ∀ x, c x = a (S.index ⟨x, hP x.property⟩)) :
    H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, S.arcChain_mem_cycles₁_of_eq_index hc hP hca⟩) =
      ∑ i, a i • S.circuitClass hc i := by
  let (i : Fin n) : Fintype (S.markedParams P i) := Fintype.ofFinite _
  have key (i : Fin n) : S.circuitClass hc i = _ :=
    (congrArg _ (AddCircle.H₁AddEquivHomology_mk_sum_positiveArc (hne i)).symm).trans
      (homologyMap_H₁AddEquivHomology_mk (R := ℤ) (TopCat.ofHom (S.curveMap hc i)) _)
  simp only [key, ← map_zsmul, ← map_sum]
  refine congrArg _ (congrArg _ (Subtype.ext ((S.arcChain_eq_sum_map hc hP c).trans
    (Eq.trans ?_ (map_sum (cycles₁ ℤ (TopCat.of X)).toAddSubgroup.subtype _ _).symm))))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hca, index_curve]
  rw [Finset.sum_zsmul, map_zsmul, AddSubgroup.coe_subtype]
  -- The `ℤ`-action on the subgroup `cycles₁` is the restriction of the module action on the
  -- chains by definition, but through a different instance path, so `rw [AddSubgroup.coe_zsmul]`
  -- does not match.
  rfl

/-! ### Arc chains modulo the circles -/

/-- The subgroup of `H₁(X; ℤ)` generated by the classes of the circles. -/
private abbrev circuitSubgroup : AddSubgroup (((singularChains ℤ).obj (TopCat.of X)).homology 1) :=
  AddSubgroup.closure (range (S.circuitClass hc))

/-- The chain of the path from a point of a circle to the point with parameter `0`, modulo the
circles. -/
private def potential (i : Fin n) (θ : AddCircle p) :
    ((singularChains ℤ).obj (TopCat.of X)).X 1 ⧸
      cyclesOver ℤ (TopCat.of X) (S.circuitSubgroup hc) :=
  QuotientAddGroup.mk (pathChain ℤ (X := TopCat.of X)
    ((S.curveMap hc i).comp (AddCircle.positiveArc θ 0).toContinuousMap))

/-- Modulo the circles, the chain of a path in a circle only depends on its ends. -/
private theorem mk_pathChain_comp (i : Fin n) {θ φ : AddCircle p} (γ : Path θ φ) :
    (QuotientAddGroup.mk (pathChain ℤ (X := TopCat.of X)
      ((S.curveMap hc i).comp γ.toContinuousMap)) :
        ((singularChains ℤ).obj (TopCat.of X)).X 1 ⧸
          cyclesOver ℤ (TopCat.of X) (S.circuitSubgroup hc)) =
      S.potential hc i θ - S.potential hc i φ := by
  rw [potential, potential, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_iff_sub_mem]
  let z : ((singularChains ℤ).obj (TopCat.of (AddCircle p))).X 1 :=
    pathChain ℤ (X := TopCat.of (AddCircle p)) γ.toContinuousMap -
      (pathChain ℤ (X := TopCat.of (AddCircle p)) (AddCircle.positiveArc θ 0).toContinuousMap -
        pathChain ℤ (X := TopCat.of (AddCircle p)) (AddCircle.positiveArc φ 0).toContinuousMap)
  have hz : z ∈ cycles₁ ℤ (TopCat.of (AddCircle p)) := mem_cycles₁ (by
    simp only [z, map_sub, singularChains_d_pathChain, Path.coe_toContinuousMap, Path.source,
      Path.target]
    abel)
  have hmap := homologyMap_H₁AddEquivHomology_mk (R := ℤ) (TopCat.ofHom (S.curveMap hc i)) ⟨z, hz⟩
  have hmem := (S.curveMap hc i).singularHomologyMap_mem_zmultiples
    (H₁AddEquivHomology ℤ _ (H₁.mk ⟨z, hz⟩))
  have hfz : ((singularChains ℤ).map (TopCat.ofHom (S.curveMap hc i))).f 1 z =
      pathChain ℤ (X := TopCat.of X) ((S.curveMap hc i).comp γ.toContinuousMap) -
        (pathChain ℤ (X := TopCat.of X)
            ((S.curveMap hc i).comp (AddCircle.positiveArc θ 0).toContinuousMap) -
          pathChain ℤ (X := TopCat.of X)
            ((S.curveMap hc i).comp (AddCircle.positiveArc φ 0).toContinuousMap)) := by
    simp only [z, map_sub, singularChains_map_f_pathChain, ConcreteCategory.hom_ofHom]
  rw [← hfz]
  refine mem_cyclesOver_iff.2 ⟨map_mem_cycles₁ _ hz, hmap ▸ ?_⟩
  exact (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.subset_closure (mem_range_self i))) hmem

/-- The potential of a marked point: the chain of the path from it to the point with parameter `0`
on its circle, modulo the circles. -/
private def markedPotential (x : P) :
    ((singularChains ℤ).obj (TopCat.of X)).X 1 ⧸
      cyclesOver ℤ (TopCat.of X) (S.circuitSubgroup hc) :=
  S.potential hc (S.markedEquiv hP x).1 (S.markedEquiv hP x).2

omit [Finite P] in
private theorem markedPotential_curve {i : Fin n} {θ : AddCircle p} (h : S.curve i θ ∈ P) :
    S.markedPotential hc hP ⟨_, h⟩ = S.potential hc i θ := by
  rw [markedPotential, S.markedEquiv_curve hP h]

/-- Modulo the circles, an arc is the difference of the potentials of its ends. -/
private theorem mk_pathChain_arc (x : P) :
    (QuotientAddGroup.mk (pathChain ℤ (X := TopCat.of X) (S.arc hc hP x)) :
      ((singularChains ℤ).obj (TopCat.of X)).X 1 ⧸
        cyclesOver ℤ (TopCat.of X) (S.circuitSubgroup hc)) =
      S.markedPotential hc hP x - S.markedPotential hc hP (S.next hP x) := by
  obtain ⟨⟨i, θ, hθ⟩, rfl⟩ := (S.markedEquiv hP).symm.surjective x
  have hθ' := S.mem_markedParams.1 hθ
  have hnext : S.next hP ⟨S.curve i θ, hθ'⟩ =
      ⟨S.curve i ((S.markedParams P i).cyclicSucc ⟨θ, hθ⟩),
        S.mem_markedParams.1 (Subtype.property _)⟩ := Subtype.ext (S.coe_next_curve hP hθ')
  rw [markedEquiv_symm_apply, arc_curve, mk_pathChain_comp, hnext, markedPotential_curve,
    markedPotential_curve]

/-- **Only the boundary matters modulo the circles.** Let the boundary of the arc chain of `c` be
`∑ k, ([y k] - [x k])`, where `x k` and `y k` are the marked points with parameters `θ k` and `φ k`
on the circle `i k`, and let `γ k` be any path from `θ k` to `φ k` in `ℝ / pℤ`. Then the arc chain
of `c` minus the paths traced by the `γ k` is a cycle, and its class is a combination of the classes
of the circles. -/
theorem exists_arcChain_sub_sum_pathChain {κ : Type*} [Fintype κ] [DecidableEq P] {c : P → ℤ}
    (i : κ → Fin n) {θ φ : κ → AddCircle p} (hθ : ∀ k, S.curve (i k) (θ k) ∈ P)
    (hφ : ∀ k, S.curve (i k) (φ k) ∈ P) (γ : ∀ k, Path (θ k) (φ k))
    (hcb : ∀ x, c ((S.next hP).symm x) - c x =
      ∑ k, ((Pi.single ⟨_, hφ k⟩ 1 : P → ℤ) x - (Pi.single ⟨_, hθ k⟩ 1 : P → ℤ) x)) :
    ∃ h : S.arcChain hc hP c - ∑ k, pathChain ℤ (X := TopCat.of X)
        ((S.curveMap hc (i k)).comp (γ k).toContinuousMap) ∈ cycles₁ ℤ (TopCat.of X),
      H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, h⟩) ∈
        AddSubgroup.closure (range (S.circuitClass hc)) := by
  let := Fintype.ofFinite P
  rw [← mem_cyclesOver_iff, ← QuotientAddGroup.eq_iff_sub_mem, arcChain_apply,
    ← QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk'_apply, map_sum, map_sum]
  simp only [map_zsmul, QuotientAddGroup.mk'_apply, mk_pathChain_arc, mk_pathChain_comp]
  rw [Equiv.Perm.sum_zsmul_sub_comp_eq_sum_sub (S.markedPotential hc hP) (S.next hP) hcb]
  simp only [markedPotential_curve]

/-- **Only the boundary matters modulo the circles, for relabelled marked points.** Let the marked
points be labelled by `Q` through `e`, with the successor `τ` on the labels, and let the boundary of
a chain `c` on `Q`, with coefficient `c q` on the arc starting at `q`, be `∑ k, ([v k] - [u k])`,
where `u k` and `v k` label the points with parameters `θ k` and `φ k` on the circle `i k`. For any
paths `γ k` from `θ k` to `φ k` in `ℝ / pℤ`, the arc chain of `c` minus the paths traced by the
`γ k` is then a cycle with class in any subgroup `K` containing the classes of the circles. -/
theorem exists_arcChain_comp_symm_sub_sum_pathChain {Q κ : Type*} [Fintype κ] [DecidableEq Q]
    (e : Q ≃ P) (τ : Equiv.Perm Q) (he : ∀ q, e (τ q) = S.next hP (e q)) {c : Q → ℤ}
    (i : κ → Fin n) {θ φ : κ → AddCircle p} {u v : κ → Q}
    (hθ : ∀ k, S.curve (i k) (θ k) = e (u k)) (hφ : ∀ k, S.curve (i k) (φ k) = e (v k))
    (γ : ∀ k, Path (θ k) (φ k))
    (hcb : ∀ q, c (τ.symm q) - c q =
      ∑ k, ((Pi.single (v k) 1 : Q → ℤ) q - (Pi.single (u k) 1 : Q → ℤ) q))
    {K : AddSubgroup (((singularChains ℤ).obj (TopCat.of X)).homology 1)}
    (hK : AddSubgroup.closure (range (S.circuitClass hc)) ≤ K) :
    ∃ h : S.arcChain hc hP (c ∘ e.symm) - ∑ k, pathChain ℤ (X := TopCat.of X)
        ((S.curveMap hc (i k)).comp (γ k).toContinuousMap) ∈ cycles₁ ℤ (TopCat.of X),
      H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, h⟩) ∈ K := by
  classical
  have hτ (x : P) : e.symm ((S.next hP).symm x) = τ.symm (e.symm x) :=
    ((Function.Semiconj.inverse_left he e.left_inv e.right_inv).inverses_right
      (S.next hP).right_inv τ.left_inv).eq x
  obtain ⟨h, hmem⟩ := S.exists_arcChain_sub_sum_pathChain hc hP (c := c ∘ e.symm) i
    (fun k ↦ hθ k ▸ (e (u k)).property) (fun k ↦ hφ k ▸ (e (v k)).property) γ fun x ↦ by
      have hu (k : κ) : (⟨_, hθ k ▸ (e (u k)).property⟩ : P) = e (u k) := Subtype.ext (hθ k)
      have hv (k : κ) : (⟨_, hφ k ▸ (e (v k)).property⟩ : P) = e (v k) := Subtype.ext (hφ k)
      -- Relabel the indicator functions along `e`.
      have hsingle (q : Q) :
          (Pi.single (e q) 1 : P → ℤ) x = (Pi.single q 1 : Q → ℤ) (e.symm x) := by
        rw [← Function.comp_apply (f := Pi.single q 1), Pi.single_comp_equiv, Equiv.symm_symm]
      simp only [Function.comp_apply, hτ, hu, hv, hsingle]
      exact hcb (e.symm x)
  exact ⟨h, hK hmem⟩

end CircleSystem

end TauCeti
