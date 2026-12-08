/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Diagram
public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.EMetricSpace.EReal

/-!
# Matchings of persistence diagrams and the bottleneck distance

Two persistence diagrams are compared through the partial matchings of their points. A matching
pairs some points of one diagram with points of the other; its cost is the largest `ℓ^∞` distance
between matched points, or distance to the diagonal of an unmatched point. The bottleneck distance
is the infimum of the costs of all matchings (H. Edelsbrunner and J. Harer, *Computational
Topology: An Introduction*, AMS, 2010, p. 216). It takes values in `ℝ≥0∞`.

The points of a diagram live in the extended plane, so coordinates are compared with Mathlib's
extended distance on `EReal`, which is `|a - b|` at real arguments, `0` at equal arguments and
`⊤` otherwise: an essential class, with death `⊤`, can only be matched at finite cost with
another essential class, and is at distance `⊤` from the diagonal.

## Main definitions

* `TauCeti.pointDist p q`: the `ℓ^∞` distance between two points above the diagonal.
* `TauCeti.diagDist p`: the `ℓ^∞` distance `(d - b) / 2` of `p = (b, d)` to the diagonal.
* `TauCeti.Diagram.Pt D`: the points of the diagram `D`, repeated according to multiplicity.
* `TauCeti.Matching D E`: a partial matching between the points of `D` and of `E`, with
  `Matching.refl`, `Matching.symm` and `Matching.trans`.
* `TauCeti.Matching.cost`: the bottleneck cost of a matching.
* `TauCeti.bottleneckDist D E`: the bottleneck distance.

## Main results

* `TauCeti.pointDist_triangle`: the triangle inequality for `pointDist`.
* `TauCeti.diagDist_le_pointDist_add_diagDist`: the distance to the diagonal is `1`-Lipschitz.
* `TauCeti.Matching.cost_trans_le`: the cost of a composite is at most the sum of the costs.
* `TauCeti.bottleneckDist_self`, `TauCeti.bottleneckDist_comm`,
  `TauCeti.bottleneckDist_triangle`: the bottleneck distance vanishes on the diagonal, is
  symmetric and satisfies the triangle inequality.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

/-! ### Distances in the extended plane -/

/-- The `ℓ^∞` distance between points above the diagonal of the extended plane. -/
def pointDist (p q : OffDiag) : ℝ≥0∞ := max (edist p.val.1 q.val.1) (edist p.val.2 q.val.2)

/-- Unfolding `pointDist`. -/
theorem pointDist_def (p q : OffDiag) :
    pointDist p q = max (edist p.val.1 q.val.1) (edist p.val.2 q.val.2) := (rfl)

/-- A point is at distance `0` from itself. -/
@[simp]
theorem pointDist_self (p : OffDiag) : pointDist p p = 0 := by
  simp [pointDist_def]

/-- `pointDist` is symmetric. -/
theorem pointDist_comm (p q : OffDiag) : pointDist p q = pointDist q p := by
  rw [pointDist_def, pointDist_def, edist_comm p.val.1, edist_comm p.val.2]

/-- Two points at distance `0` are equal. -/
@[simp]
theorem pointDist_eq_zero {p q : OffDiag} : pointDist p q = 0 ↔ p = q := by
  rw [pointDist_def, ← bot_eq_zero, max_eq_bot, bot_eq_zero, edist_eq_zero, edist_eq_zero,
    Subtype.ext_iff, Prod.ext_iff]

/-- The triangle inequality for `pointDist`. -/
theorem pointDist_triangle (p q r : OffDiag) : pointDist p r ≤ pointDist p q + pointDist q r :=
  max_le
    ((edist_triangle _ q.val.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((edist_triangle _ q.val.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The `ℓ^∞` distance of the point `(b, d)` to the diagonal: `(d - b) / 2`, and `⊤` when a
coordinate is infinite. -/
def diagDist (p : OffDiag) : ℝ≥0∞ :=
  if p.val.1 = ⊥ ∨ p.val.2 = ⊤ then ⊤ else ENNReal.ofReal ((p.val.2.toReal - p.val.1.toReal) / 2)

/-- Unfolding `diagDist`. -/
theorem diagDist_def (p : OffDiag) : diagDist p =
    if p.val.1 = ⊥ ∨ p.val.2 = ⊤ then ⊤
    else ENNReal.ofReal ((p.val.2.toReal - p.val.1.toReal) / 2) :=
  (rfl)

/-- The distance to the diagonal of a point with real coordinates. -/
theorem diagDist_mk_coe_coe {b d : ℝ} (h : (b : EReal) < d) :
    diagDist ⟨(b, d), h⟩ = ENNReal.ofReal ((d - b) / 2) := by
  simp [diagDist_def]

/-- A point above the diagonal is at positive distance from the diagonal. -/
theorem diagDist_pos (p : OffDiag) : 0 < diagDist p := by
  have key : ∀ (b d : EReal) (h : b < d), 0 < diagDist ⟨(b, d), h⟩ := by
    intro b d
    induction b using EReal.rec <;> induction d using EReal.rec <;> intro h
    case coe.coe b d =>
      rw [diagDist_mk_coe_coe]
      exact ENNReal.ofReal_pos.2 (half_pos (sub_pos.2 (EReal.coe_lt_coe_iff.1 h)))
    all_goals first
      | exact absurd h not_lt_bot
      | exact absurd h not_top_lt
      | simp [diagDist_def]
  exact key p.val.1 p.val.2 p.property

/-- The distance to the diagonal is `1`-Lipschitz for `pointDist`. -/
theorem diagDist_le_pointDist_add_diagDist (p q : OffDiag) :
    diagDist p ≤ pointDist p q + diagDist q := by
  have key : ∀ (b d b' d' : EReal) (h : b < d) (h' : b' < d'),
      diagDist ⟨(b, d), h⟩ ≤ pointDist ⟨(b, d), h⟩ ⟨(b', d'), h'⟩ + diagDist ⟨(b', d'), h'⟩ := by
    intro b d b' d'
    induction b using EReal.rec <;> induction d using EReal.rec <;>
      induction b' using EReal.rec <;> induction d' using EReal.rec <;> intro h h'
    case coe.coe.coe.coe b d b' d' =>
      rw [EReal.coe_lt_coe_iff] at h'
      rw [diagDist_mk_coe_coe, diagDist_mk_coe_coe, pointDist_def, EReal.edist_coe,
        EReal.edist_coe, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        ← ENNReal.ofReal_max,
        ← ENNReal.ofReal_add (le_max_of_le_left (abs_nonneg _)) (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := le_max_left |b - b'| |d - d'|
      have h2 := le_max_right |b - b'| |d - d'|
      have h3 := neg_abs_le (b - b')
      have h4 := le_abs_self (d - d')
      linarith
    all_goals first
      | exact absurd h not_lt_bot
      | exact absurd h not_top_lt
      | exact absurd h' not_lt_bot
      | exact absurd h' not_top_lt
      | simp [diagDist_def, pointDist_def]
  exact key p.val.1 p.val.2 q.val.1 q.val.2 p.property q.property

/-! ### Matchings -/

/-- The points of a diagram, each repeated according to its multiplicity: the point `x` of
multiplicity `D x` gives the pairs `(x, i)` with `i < D x`. -/
@[expose] def Diagram.Pt (D : Diagram) : Type := {x : OffDiag × ℕ // (x.2 : ℕ∞) < D x.1}

/-- A partial matching between the points of two diagrams: a bijection between a set of points of
`D` and a set of points of `E`. The other points are unmatched. -/
structure Matching (D E : Diagram) where
  /-- The matched points of `D`. -/
  dom : Set D.Pt
  /-- The matched points of `E`. -/
  cod : Set E.Pt
  /-- The matching, a bijection between the matched points. -/
  toEquiv : dom ≃ cod

namespace Matching

variable {D E F : Diagram}

/-- The identity matching, which matches every point with itself. -/
@[expose] protected def refl (D : Diagram) : Matching D D where
  dom := Set.univ
  cod := Set.univ
  toEquiv := Equiv.refl _

/-- The inverse of a matching. -/
@[expose] protected def symm (M : Matching D E) : Matching E D where
  dom := M.cod
  cod := M.dom
  toEquiv := M.toEquiv.symm

/-- The composite of two matchings: a point is matched when it is matched by the first matching
and its image is matched by the second. -/
@[expose] protected def trans (M : Matching D E) (N : Matching E F) : Matching D F where
  dom := {x | ∃ h : x ∈ M.dom, (M.toEquiv ⟨x, h⟩ : E.Pt) ∈ N.dom}
  cod := {z | ∃ h : z ∈ N.cod, (N.toEquiv.symm ⟨z, h⟩ : E.Pt) ∈ M.cod}
  toEquiv :=
    { toFun x := ⟨N.toEquiv ⟨M.toEquiv ⟨x.val, x.property.choose⟩, x.property.choose_spec⟩,
        (N.toEquiv _).property, by simp⟩
      invFun z :=
        ⟨M.toEquiv.symm ⟨N.toEquiv.symm ⟨z.val, z.property.choose⟩, z.property.choose_spec⟩,
          (M.toEquiv.symm _).property, by simp⟩
      left_inv x := by simp
      right_inv z := by simp }

/-- Every point is matched by the identity matching. -/
@[simp]
theorem refl_dom (D : Diagram) : (Matching.refl D).dom = Set.univ := (rfl)

/-- Every point is matched by the identity matching. -/
@[simp]
theorem refl_cod (D : Diagram) : (Matching.refl D).cod = Set.univ := (rfl)

/-- The matched points of the inverse matching. -/
@[simp]
theorem symm_dom (M : Matching D E) : M.symm.dom = M.cod := (rfl)

/-- The matched points of the inverse matching. -/
@[simp]
theorem symm_cod (M : Matching D E) : M.symm.cod = M.dom := (rfl)

/-- The bijection of the inverse matching. -/
@[simp]
theorem symm_toEquiv (M : Matching D E) : M.symm.toEquiv = M.toEquiv.symm := (rfl)

/-- Inverting a matching twice gives the matching back. -/
@[simp]
theorem symm_symm (M : Matching D E) : M.symm.symm = M := (rfl)

/-- A point is matched by a composite when it is matched by the first matching and its image is
matched by the second. -/
theorem mem_trans_dom {M : Matching D E} {N : Matching E F} {x : D.Pt} :
    x ∈ (M.trans N).dom ↔ ∃ h : x ∈ M.dom, (M.toEquiv ⟨x, h⟩ : E.Pt) ∈ N.dom := Iff.rfl

/-- A point is matched by a composite when it is matched by the second matching and its preimage
is matched by the first. -/
theorem mem_trans_cod {M : Matching D E} {N : Matching E F} {z : F.Pt} :
    z ∈ (M.trans N).cod ↔ ∃ h : z ∈ N.cod, (N.toEquiv.symm ⟨z, h⟩ : E.Pt) ∈ M.cod := Iff.rfl

/-- The composite matching sends a point to the image under the second matching of its image
under the first. -/
theorem coe_trans_toEquiv_apply (M : Matching D E) (N : Matching E F) (x : (M.trans N).dom) :
    ((M.trans N).toEquiv x : F.Pt) =
      N.toEquiv ⟨M.toEquiv ⟨x, (mem_trans_dom.1 x.property).1⟩,
        (mem_trans_dom.1 x.property).2⟩ := (rfl)


/-- The bottleneck cost of a matching: the largest matched distance or distance of an unmatched
point to the diagonal. -/
def cost (M : Matching D E) : ℝ≥0∞ :=
  max (⨆ x : M.dom, pointDist x.val.val.1 (M.toEquiv x).val.val.1)
    (max (⨆ (x : D.Pt) (_ : x ∉ M.dom), diagDist x.val.1)
      (⨆ (y : E.Pt) (_ : y ∉ M.cod), diagDist y.val.1))

/-- Unfolding `Matching.cost`. -/
theorem cost_def (M : Matching D E) : M.cost =
    max (⨆ x : M.dom, pointDist x.val.val.1 (M.toEquiv x).val.val.1)
      (max (⨆ (x : D.Pt) (_ : x ∉ M.dom), diagDist x.val.1)
        (⨆ (y : E.Pt) (_ : y ∉ M.cod), diagDist y.val.1)) := (rfl)

/-- A matching has cost at most `c` when its matched pairs are at distance at most `c` and its
unmatched points are within `c` of the diagonal. -/
theorem cost_le_iff {M : Matching D E} {c : ℝ≥0∞} : M.cost ≤ c ↔
    (∀ x : M.dom, pointDist x.val.val.1 (M.toEquiv x).val.val.1 ≤ c) ∧
      (∀ x : D.Pt, x ∉ M.dom → diagDist x.val.1 ≤ c) ∧
        ∀ y : E.Pt, y ∉ M.cod → diagDist y.val.1 ≤ c := by
  simp only [cost_def, max_le_iff, iSup_le_iff]

/-- Matched points are at distance at most the cost of the matching. -/
theorem pointDist_le_cost (M : Matching D E) (x : M.dom) :
    pointDist x.val.val.1 (M.toEquiv x).val.val.1 ≤ M.cost := (cost_le_iff.1 le_rfl).1 x

/-- An unmatched point of the first diagram is within the cost of the diagonal. -/
theorem diagDist_le_cost_of_notMem_dom (M : Matching D E) {x : D.Pt} (hx : x ∉ M.dom) :
    diagDist x.val.1 ≤ M.cost := (cost_le_iff.1 le_rfl).2.1 x hx

/-- An unmatched point of the second diagram is within the cost of the diagonal. -/
theorem diagDist_le_cost_of_notMem_cod (M : Matching D E) {y : E.Pt} (hy : y ∉ M.cod) :
    diagDist y.val.1 ≤ M.cost := (cost_le_iff.1 le_rfl).2.2 y hy

/-- The identity matching has cost `0`. -/
@[simp]
theorem cost_refl (D : Diagram) : (Matching.refl D).cost = 0 := by
  rw [← nonpos_iff_eq_zero, cost_le_iff]
  refine ⟨fun x ↦ (pointDist_self _).le, fun x hx ↦ (hx (Set.mem_univ x)).elim,
    fun y hy ↦ (hy (Set.mem_univ y)).elim⟩

/-- The inverse of a matching costs at most as much as the matching. -/
theorem cost_symm_le (M : Matching D E) : M.symm.cost ≤ M.cost := by
  refine cost_le_iff.2 ⟨fun (y : M.cod) ↦ ?_, fun y hy ↦ M.diagDist_le_cost_of_notMem_cod hy,
    fun x hx ↦ M.diagDist_le_cost_of_notMem_dom hx⟩
  have h := M.pointDist_le_cost (M.toEquiv.symm y)
  rw [Equiv.apply_symm_apply, pointDist_comm] at h
  exact h

/-- A matching and its inverse have the same cost. -/
@[simp]
theorem cost_symm (M : Matching D E) : M.symm.cost = M.cost :=
  le_antisymm M.cost_symm_le M.symm.cost_symm_le

/-- The cost of a composite matching is at most the sum of the costs: a point matched in the
first step only is sent to the diagonal through its image. -/
theorem cost_trans_le (M : Matching D E) (N : Matching E F) :
    (M.trans N).cost ≤ M.cost + N.cost := by
  refine cost_le_iff.2 ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨x, h, h'⟩ := x
    exact (pointDist_triangle _ (M.toEquiv ⟨x, h⟩).val.val.1 _).trans
      (add_le_add (M.pointDist_le_cost ⟨x, h⟩) (N.pointDist_le_cost ⟨_, h'⟩))
  · by_cases h : x ∈ M.dom
    · have h' : (M.toEquiv ⟨x, h⟩ : E.Pt) ∉ N.dom := fun h' ↦ hx ⟨h, h'⟩
      exact (diagDist_le_pointDist_add_diagDist _ (M.toEquiv ⟨x, h⟩).val.val.1).trans
        (add_le_add (M.pointDist_le_cost ⟨x, h⟩) (N.diagDist_le_cost_of_notMem_dom h'))
    · exact (M.diagDist_le_cost_of_notMem_dom h).trans le_self_add
  · by_cases h : z ∈ N.cod
    · have h' : (N.toEquiv.symm ⟨z, h⟩ : E.Pt) ∉ M.cod := fun h' ↦ hz ⟨h, h'⟩
      have hN := N.pointDist_le_cost (N.toEquiv.symm ⟨z, h⟩)
      rw [Equiv.apply_symm_apply, pointDist_comm] at hN
      rw [add_comm]
      exact (diagDist_le_pointDist_add_diagDist _ (N.toEquiv.symm ⟨z, h⟩).val.val.1).trans
        (add_le_add hN (M.diagDist_le_cost_of_notMem_cod h'))
    · exact (N.diagDist_le_cost_of_notMem_cod h).trans le_add_self

end Matching

/-! ### The bottleneck distance -/

/-- The bottleneck distance between two persistence diagrams: the infimum of the costs of the
matchings between them. -/
def bottleneckDist (D E : Diagram) : ℝ≥0∞ := ⨅ M : Matching D E, M.cost

/-- Unfolding `bottleneckDist`. -/
theorem bottleneckDist_def (D E : Diagram) : bottleneckDist D E = ⨅ M : Matching D E, M.cost :=
  (rfl)

/-- The bottleneck distance is at most the cost of any matching. -/
theorem bottleneckDist_le_cost {D E : Diagram} (M : Matching D E) : bottleneckDist D E ≤ M.cost :=
  iInf_le _ M

/-- A diagram is at bottleneck distance `0` from itself. -/
@[simp]
theorem bottleneckDist_self (D : Diagram) : bottleneckDist D D = 0 :=
  nonpos_iff_eq_zero.1 ((bottleneckDist_le_cost (Matching.refl D)).trans_eq (Matching.cost_refl D))

/-- The bottleneck distance is symmetric. -/
theorem bottleneckDist_comm (D E : Diagram) : bottleneckDist D E = bottleneckDist E D := by
  refine le_antisymm (le_iInf fun M ↦ ?_) (le_iInf fun M ↦ ?_) <;>
    exact (bottleneckDist_le_cost M.symm).trans_eq M.cost_symm

/-- **Triangle inequality** for the bottleneck distance. -/
theorem bottleneckDist_triangle (D E F : Diagram) :
    bottleneckDist D F ≤ bottleneckDist D E + bottleneckDist E F := by
  rw [bottleneckDist_def D E, bottleneckDist_def E F, ENNReal.iInf_add]
  refine le_iInf fun M ↦ ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun N ↦ (bottleneckDist_le_cost (M.trans N)).trans (M.cost_trans_le N)

end TauCeti
