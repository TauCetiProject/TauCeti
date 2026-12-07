/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Diagram
public import Mathlib.Basic.PEquiv
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Matchings of persistence diagrams and the bottleneck distance

Points of the extended plane above the diagonal are compared in the `ℓ^∞` distance
`pointDist`, built from the distance `eRealDist` on `EReal`, which is `|a - b|` on real
arguments, `0` on equal arguments and `⊤` when the arguments differ and one of them is infinite.
So a bar with an infinite endpoint is at finite distance only from bars with the same infinite
endpoint. The `ℓ^∞` distance of `(b, d)` to the diagonal is `diagDist (b, d) = (d - b) / 2`, which
is `⊤` for an infinite coordinate.

A matching of two diagrams is a partial bijection between their points counted with multiplicity
(`TauCeti.Diagram.Pt`), that is a `PEquiv`. Its cost is the largest distance between matched
points and from unmatched points to the diagonal, and the bottleneck distance is the infimum of
the costs (Edelsbrunner–Harer, *Computational Topology*, §VIII.2, p. 216;
Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence Modules*, §3.4). Every
point may be sent to the diagonal, so the bottleneck distance between a diagram and the empty
diagram is the largest distance of its points to the diagonal.

The bottleneck distance is the distance on diagrams in which the isometry theorem and the
stability theorems of persistence are stated: for `q`-tame modules it equals the interleaving
distance of the modules (`TauCeti.interleavingDist`) between their diagrams.

## Main definitions

* `TauCeti.eRealDist a b`: the extended distance on `EReal`.
* `TauCeti.pointDist x y`: the `ℓ^∞` distance between points above the diagonal.
* `TauCeti.diagDist x`: the `ℓ^∞` distance of a point to the diagonal.
* `TauCeti.Matching D E`: a partial bijection between the points of the diagrams `D` and `E`.
* `TauCeti.Matching.cost M`: the bottleneck cost of a matching.
* `TauCeti.bottleneckDist D E`: the bottleneck distance between two diagrams.

## Main results

* `TauCeti.eRealDist_triangle`, `TauCeti.pointDist_triangle`: the triangle inequalities.
* `TauCeti.diagDist_le_pointDist_add`: the distance to the diagonal is `1`-Lipschitz.
* `TauCeti.Matching.cost_trans_le`: composing matchings adds at most their costs.
* `TauCeti.bottleneckDist_triangle`, `TauCeti.bottleneckDist_comm`,
  `TauCeti.bottleneckDist_self`: the bottleneck distance is an extended pseudometric on diagrams.
* `TauCeti.bottleneckDist_zero_right`: the bottleneck distance to the empty diagram is the
  supremum of the distances of the points to the diagonal.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

/-! ### The distance on the extended reals -/

/-- The extended distance on `EReal`: `0` on equal arguments, `⊤` when the arguments differ and
one of them is `⊥` or `⊤`, and `|a - b|` on real arguments. -/
def eRealDist (a b : EReal) : ℝ≥0∞ :=
  if a = b then 0
  else if a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥ then ⊤ else ENNReal.ofReal |a.toReal - b.toReal|

/-- Every extended real is at distance `0` from itself. -/
@[simp]
theorem eRealDist_self (a : EReal) : eRealDist a a = 0 := by
  simp [eRealDist]

/-- On real arguments the extended distance is `|x - y|`. -/
@[simp]
theorem eRealDist_coe_coe (x y : ℝ) : eRealDist x y = ENNReal.ofReal |x - y| := by
  by_cases h : x = y
  · simp [h]
  · simp [eRealDist, h]

/-- `⊤` is at infinite distance from every real. -/
@[simp]
theorem eRealDist_top_coe (x : ℝ) : eRealDist ⊤ x = ⊤ := by
  simp [eRealDist]

/-- Every real is at infinite distance from `⊤`. -/
@[simp]
theorem eRealDist_coe_top (x : ℝ) : eRealDist x ⊤ = ⊤ := by
  simp [eRealDist]

/-- `⊥` is at infinite distance from every real. -/
@[simp]
theorem eRealDist_bot_coe (x : ℝ) : eRealDist ⊥ x = ⊤ := by
  simp [eRealDist]

/-- Every real is at infinite distance from `⊥`. -/
@[simp]
theorem eRealDist_coe_bot (x : ℝ) : eRealDist x ⊥ = ⊤ := by
  simp [eRealDist]

/-- `⊤` and `⊥` are at infinite distance. -/
@[simp]
theorem eRealDist_top_bot : eRealDist ⊤ ⊥ = ⊤ := by
  simp [eRealDist]

/-- `⊥` and `⊤` are at infinite distance. -/
@[simp]
theorem eRealDist_bot_top : eRealDist ⊥ ⊤ = ⊤ := by
  simp [eRealDist]

/-- The extended distance on `EReal` is infinite exactly between distinct arguments one of which
is infinite. -/
theorem eRealDist_eq_top_iff {a b : EReal} :
    eRealDist a b = ⊤ ↔ a ≠ b ∧ (a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥) := by
  unfold eRealDist
  split_ifs <;> simp_all

/-- The extended distance on `EReal` is symmetric. -/
theorem eRealDist_comm (a b : EReal) : eRealDist a b = eRealDist b a := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp [abs_sub_comm]

/-- The extended distance on `EReal` vanishes exactly on equal arguments. -/
@[simp]
theorem eRealDist_eq_zero {a b : EReal} : eRealDist a b = 0 ↔ a = b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp [sub_eq_zero]

/-- **Triangle inequality** for the extended distance on `EReal`. -/
theorem eRealDist_triangle (a b c : EReal) : eRealDist a c ≤ eRealDist a b + eRealDist b c := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> induction c using EReal.rec
  case coe.coe.coe x y z =>
    simpa only [eRealDist_coe_coe, edist_dist, Real.dist_eq] using edist_triangle x y z
  all_goals simp

/-! ### Distances between points of the extended plane -/

/-- The `ℓ^∞` distance between points of the extended plane above the diagonal: the larger of
the distances between their first and between their second coordinates. -/
def pointDist (x y : OffDiag) : ℝ≥0∞ :=
  max (eRealDist x.val.1 y.val.1) (eRealDist x.val.2 y.val.2)

/-- Unfolding `TauCeti.pointDist`. -/
theorem pointDist_def (x y : OffDiag) :
    pointDist x y = max (eRealDist x.val.1 y.val.1) (eRealDist x.val.2 y.val.2) :=
  (rfl)

/-- Every point is at distance `0` from itself. -/
@[simp]
theorem pointDist_self (x : OffDiag) : pointDist x x = 0 := by
  simp [pointDist_def]

/-- The `ℓ^∞` distance is symmetric. -/
theorem pointDist_comm (x y : OffDiag) : pointDist x y = pointDist y x := by
  simp only [pointDist_def, eRealDist_comm x.val.1, eRealDist_comm x.val.2]

/-- The `ℓ^∞` distance vanishes exactly on equal points. -/
@[simp]
theorem pointDist_eq_zero {x y : OffDiag} : pointDist x y = 0 ↔ x = y := by
  simp [pointDist_def, Subtype.ext_iff, Prod.ext_iff]

/-- **Triangle inequality** for the `ℓ^∞` distance between points of the extended plane. -/
theorem pointDist_triangle (x y z : OffDiag) : pointDist x z ≤ pointDist x y + pointDist y z := by
  simp only [pointDist_def, max_le_iff]
  exact ⟨(eRealDist_triangle _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
    (eRealDist_triangle _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

/-- The `ℓ^∞` distance of the point `(b, d)` to the diagonal, `(d - b) / 2`. It is `⊤` when `b`
or `d` is infinite. -/
def diagDist (x : OffDiag) : ℝ≥0∞ :=
  eRealDist x.val.1 x.val.2 / 2

/-- Unfolding `TauCeti.diagDist`. -/
theorem diagDist_def (x : OffDiag) : diagDist x = eRealDist x.val.1 x.val.2 / 2 :=
  (rfl)

/-- The distance to the diagonal of a point with real coordinates `(b, d)` is `(d - b) / 2`. -/
theorem diagDist_eq_ofReal {x : OffDiag} {b d : ℝ} (hb : x.val.1 = b) (hd : x.val.2 = d) :
    diagDist x = ENNReal.ofReal ((d - b) / 2) := by
  have hbd : b < d := by simpa [hb, hd] using x.property
  rw [diagDist_def, hb, hd, eRealDist_coe_coe, abs_sub_comm, abs_of_pos (sub_pos.2 hbd),
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The distance to the diagonal is infinite exactly for the points with an infinite
coordinate, the bars born at `-∞` or never dying. -/
theorem diagDist_eq_top_iff {x : OffDiag} : diagDist x = ⊤ ↔ x.val.1 = ⊥ ∨ x.val.2 = ⊤ := by
  have h := x.property
  rw [diagDist_def, ENNReal.div_eq_top_iff, eRealDist_eq_top_iff]
  simp [h.ne, h.ne_top, h.ne_bot]

/-- Every point above the diagonal is at positive distance from it. -/
theorem diagDist_pos (x : OffDiag) : 0 < diagDist x := by
  rw [diagDist_def, ENNReal.div_pos_iff]
  exact ⟨by simpa using x.property.ne, by simp⟩

/-- The distance to the diagonal is `1`-Lipschitz for the `ℓ^∞` distance:
`diagDist x ≤ pointDist x y + diagDist y`. -/
theorem diagDist_le_pointDist_add (x y : OffDiag) : diagDist x ≤ pointDist x y + diagDist y := by
  have hb : eRealDist x.val.1 y.val.1 ≤ pointDist x y := le_max_left _ _
  have hd : eRealDist y.val.2 x.val.2 ≤ pointDist x y :=
    eRealDist_comm x.val.2 y.val.2 ▸ le_max_right _ _
  have key : eRealDist x.val.1 x.val.2 ≤ pointDist x y * 2 + eRealDist y.val.1 y.val.2 :=
    calc eRealDist x.val.1 x.val.2
        ≤ eRealDist x.val.1 y.val.1 + (eRealDist y.val.1 y.val.2 + eRealDist y.val.2 x.val.2) :=
          (eRealDist_triangle x.val.1 y.val.1 x.val.2).trans
            (add_le_add le_rfl (eRealDist_triangle y.val.1 y.val.2 x.val.2))
      _ ≤ pointDist x y + (eRealDist y.val.1 y.val.2 + pointDist x y) := by gcongr
      _ = pointDist x y * 2 + eRealDist y.val.1 y.val.2 := by ring
  calc diagDist x ≤ (pointDist x y * 2 + eRealDist y.val.1 y.val.2) / 2 := by
        rw [diagDist_def]; gcongr
    _ = pointDist x y + diagDist y := by
        rw [ENNReal.add_div, diagDist_def,
          ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-! ### Matchings -/

/-- A matching of two diagrams: a partial bijection between their points counted with
multiplicity. Matched points are paired, and the unmatched points of either diagram are sent to
the diagonal. -/
abbrev Matching (D E : Diagram) : Type := D.Pt ≃. E.Pt

namespace Matching

variable {D E F : Diagram}

/-- The bottleneck cost of a matching: the supremum of the `ℓ^∞` distances between matched
points and of the distances of the unmatched points of either diagram to the diagonal. -/
def cost (M : Matching D E) : ℝ≥0∞ :=
  max (⨆ (x : D.Pt) (y ∈ M x), pointDist x.point y.point)
    (max (⨆ (x : D.Pt) (_ : M x = none), diagDist x.point)
      (⨆ (y : E.Pt) (_ : M.symm y = none), diagDist y.point))

/-- The cost of a matching is at most `r` exactly when every matched pair is within `r` and every
unmatched point is within `r` of the diagonal. -/
theorem cost_le_iff {M : Matching D E} {r : ℝ≥0∞} :
    M.cost ≤ r ↔ (∀ x y, M x = some y → pointDist x.point y.point ≤ r) ∧
      (∀ x, M x = none → diagDist x.point ≤ r) ∧
        ∀ y, M.symm y = none → diagDist y.point ≤ r := by
  simp [cost]

/-- Matched points are within the cost of the matching. -/
theorem pointDist_le_cost {M : Matching D E} {x : D.Pt} {y : E.Pt} (h : M x = some y) :
    pointDist x.point y.point ≤ M.cost :=
  (cost_le_iff.1 le_rfl).1 x y h

/-- Unmatched points of the first diagram are within the cost of the matching from the diagonal. -/
theorem diagDist_le_cost_left {M : Matching D E} {x : D.Pt} (h : M x = none) :
    diagDist x.point ≤ M.cost :=
  (cost_le_iff.1 le_rfl).2.1 x h

/-- Unmatched points of the second diagram are within the cost of the matching from the
diagonal. -/
theorem diagDist_le_cost_right {M : Matching D E} {y : E.Pt} (h : M.symm y = none) :
    diagDist y.point ≤ M.cost :=
  (cost_le_iff.1 le_rfl).2.2 y h

/-- The inverse of a matching has the same cost. -/
@[simp]
theorem cost_symm (M : Matching D E) : cost M.symm = M.cost := by
  have h : ∀ {D E : Diagram} (M : Matching D E), cost M.symm ≤ M.cost := fun M ↦
    cost_le_iff.2 ⟨fun y x h ↦ pointDist_comm x.point y.point ▸
      pointDist_le_cost ((PEquiv.eq_some_iff M).1 h), fun _ h ↦ diagDist_le_cost_right h,
      fun _ h ↦ diagDist_le_cost_left h⟩
  exact le_antisymm (h M) (by simpa using h M.symm)

/-- The identity matching of a diagram with itself has cost `0`. -/
@[simp]
theorem cost_refl (D : Diagram) : cost (PEquiv.refl D.Pt) = 0 :=
  nonpos_iff_eq_zero.1 <| cost_le_iff.2
    ⟨fun x y h ↦ by simp_all [PEquiv.refl_apply], fun x h ↦ by simp [PEquiv.refl_apply] at h,
      fun y h ↦ by simp [PEquiv.symm_refl, PEquiv.refl_apply] at h⟩

/-- A point left unmatched by a composite matching is within the sum of the costs from the
diagonal: either the first matching leaves it unmatched, or it is matched to a point that the
second matching leaves unmatched. -/
theorem diagDist_le_cost_add_of_trans_eq_none (M : Matching D E) (N : Matching E F) {x : D.Pt}
    (h : M.trans N x = none) : diagDist x.point ≤ M.cost + cost N := by
  rcases hM : M x with _ | y
  · exact (diagDist_le_cost_left hM).trans le_self_add
  · rw [PEquiv.trans_eq_none] at h
    have hN : N y = none := Option.eq_none_iff_forall_ne_some.2 fun z hz ↦
      (h y z).elim (· (Option.mem_def.2 hM)) (· (Option.mem_def.2 hz))
    exact (diagDist_le_pointDist_add x.point y.point).trans
      (add_le_add (pointDist_le_cost hM) (diagDist_le_cost_left hN))

/-- Composing matchings adds at most their costs: a point matched in both steps moves by at most
the sum of the distances, and a point unmatched in either step reaches the diagonal within the
sum of the costs. -/
theorem cost_trans_le (M : Matching D E) (N : Matching E F) :
    cost (M.trans N) ≤ M.cost + cost N := by
  refine cost_le_iff.2 ⟨fun x z h ↦ ?_, fun x h ↦ diagDist_le_cost_add_of_trans_eq_none M N h,
    fun z h ↦ ?_⟩
  · obtain ⟨y, hy, hz⟩ := (PEquiv.trans_eq_some M N x z).1 h
    exact (pointDist_triangle _ y.point _).trans
      (add_le_add (pointDist_le_cost hy) (pointDist_le_cost hz))
  · rw [PEquiv.symm_trans_rev] at h
    simpa [add_comm] using diagDist_le_cost_add_of_trans_eq_none N.symm M.symm h

end Matching

/-! ### The bottleneck distance -/

/-- The bottleneck distance between two diagrams: the infimum of the costs of their matchings. It
is `⊤` when every matching has infinite cost, for instance when the diagrams have different
numbers of points with a given infinite coordinate. -/
def bottleneckDist (D E : Diagram) : ℝ≥0∞ :=
  ⨅ M : Matching D E, M.cost

variable {D E F : Diagram}

/-- Every matching bounds the bottleneck distance. -/
theorem bottleneckDist_le_cost (M : Matching D E) : bottleneckDist D E ≤ M.cost :=
  iInf_le _ M

/-- A lower bound for the bottleneck distance is a lower bound for the cost of every matching. -/
theorem le_bottleneckDist_iff {r : ℝ≥0∞} :
    r ≤ bottleneckDist D E ↔ ∀ M : Matching D E, r ≤ M.cost :=
  le_iInf_iff

/-- The bottleneck distance is below `r` exactly when some matching costs less than `r`. -/
theorem bottleneckDist_lt_iff {r : ℝ≥0∞} :
    bottleneckDist D E < r ↔ ∃ M : Matching D E, M.cost < r :=
  iInf_lt_iff

/-- Every diagram is at bottleneck distance `0` from itself. -/
@[simp]
theorem bottleneckDist_self (D : Diagram) : bottleneckDist D D = 0 :=
  nonpos_iff_eq_zero.1 <| (bottleneckDist_le_cost (PEquiv.refl D.Pt)).trans_eq
    (Matching.cost_refl D)

/-- The bottleneck distance is symmetric. -/
theorem bottleneckDist_comm (D E : Diagram) : bottleneckDist D E = bottleneckDist E D := by
  have h : ∀ D E : Diagram, bottleneckDist E D ≤ bottleneckDist D E := fun D E ↦
    le_bottleneckDist_iff.2 fun M ↦ (bottleneckDist_le_cost M.symm).trans_eq M.cost_symm
  exact le_antisymm (h E D) (h D E)

/-- **Triangle inequality** for the bottleneck distance. -/
theorem bottleneckDist_triangle (D E F : Diagram) :
    bottleneckDist D F ≤ bottleneckDist D E + bottleneckDist E F :=
  ENNReal.le_iInf_add_iInf fun M N ↦
    (bottleneckDist_le_cost (M.trans N)).trans (Matching.cost_trans_le M N)

/-- The bottleneck distance from a diagram to the empty diagram is the supremum of the distances
of its points to the diagonal: the only matching sends every point to the diagonal. -/
theorem bottleneckDist_zero_right (D : Diagram) :
    bottleneckDist D 0 = ⨆ x : D.Pt, diagDist x.point := by
  have h : ∀ M : Matching D 0, M.cost = ⨆ x : D.Pt, diagDist x.point := fun M ↦
    le_antisymm
      (Matching.cost_le_iff.2 ⟨fun _ y ↦ isEmptyElim y,
        fun x _ ↦ le_iSup (fun x : D.Pt ↦ diagDist x.point) x, fun y ↦ isEmptyElim y⟩)
      (iSup_le fun x ↦ Matching.diagDist_le_cost_left
        (Option.eq_none_iff_forall_ne_some.2 fun y ↦ isEmptyElim y))
  simp only [bottleneckDist, h, iInf_const]

/-- The bottleneck distance from the empty diagram to a diagram is the supremum of the distances
of its points to the diagonal. -/
theorem bottleneckDist_zero_left (E : Diagram) :
    bottleneckDist 0 E = ⨆ y : E.Pt, diagDist y.point := by
  rw [bottleneckDist_comm, bottleneckDist_zero_right]

end TauCeti
