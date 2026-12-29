/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Diagram
public import TauCeti.Data.EReal.Dist
public import Mathlib.Basic.PEquiv
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.FunLike.Fintype

/-!
# Matchings of persistence diagrams and the bottleneck distance

Points of the extended plane above the diagonal are compared in the `ℓ^∞` distance
`pointDist`, built from Mathlib's extended distance `edist` on `EReal`, which is `|a - b|` on real
arguments, `0` on equal arguments and `⊤` when the arguments differ and one of them is infinite.
So a bar with an infinite endpoint is at finite distance only from bars with the same infinite
endpoint. The `ℓ^∞` distance of `(b, d)` to the diagonal is `diagDist (b, d) = (d - b) / 2`, which
is `⊤` for an infinite coordinate.

A matching of two diagrams is a partial bijection between their points counted with multiplicity
(`TauCeti.Diagram.Pt`), that is a `PEquiv`. Its cost is the supremum of the distances between
matched points and from unmatched points to the diagonal, and the bottleneck distance is the
infimum of the costs (Edelsbrunner–Harer, *Computational Topology*, §VIII.2, p. 216;
Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence Modules*, §3.4). The
empty diagram has no points, so every point must go to the diagonal, and the bottleneck distance
to the empty diagram is the supremum of the distances of the points to the diagonal.

The bottleneck distance is the distance on diagrams in which the isometry theorem and the
stability theorems of persistence are stated. By the isometry theorem
(Chazal–de Silva–Glisse–Oudot), for `q`-tame modules the bottleneck distance between their
diagrams equals their interleaving distance `TauCeti.interleavingDist`; that theorem is not proved
here.

## Main definitions

* `TauCeti.pointDist x y`: the `ℓ^∞` distance between points above the diagonal.
* `TauCeti.diagDist x`: the `ℓ^∞` distance of a point to the diagonal.
* `TauCeti.Matching D E`: a partial bijection between the points of the diagrams `D` and `E`.
* `TauCeti.Matching.cost M`: the bottleneck cost of a matching.
* `TauCeti.bottleneckDist D E`: the bottleneck distance between two diagrams.

## Main results

* `TauCeti.pointDist_triangle`: the triangle inequality for the `ℓ^∞` distance.
* `TauCeti.diagDist_le_of_le_add`: a point `(b, d)` with `d ≤ b + δ` is within `δ / 2` of
  the diagonal.
* `TauCeti.diagDist_le_pointDist_add`: the distance to the diagonal is `1`-Lipschitz.
* `TauCeti.Matching.exists_eq_some_of_cost_lt_diagDist_left`,
  `TauCeti.Matching.exists_eq_some_of_cost_lt_diagDist_right`: a matching matches every point
  whose distance to the diagonal exceeds its cost.
* `TauCeti.Matching.cost_trans_le`: composing matchings adds at most their costs.
* `TauCeti.exists_cost_eq_bottleneckDist`: the bottleneck distance between diagrams with finitely
  many points is the cost of some matching.
* `TauCeti.bottleneckDist_triangle`, `TauCeti.bottleneckDist_comm`,
  `TauCeti.bottleneckDist_self`: the bottleneck distance is an extended pseudometric on diagrams.
* `TauCeti.bottleneckDist_zero_right`: the bottleneck distance to the empty diagram is the
  supremum of the distances of the points to the diagonal.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

/-! ### Distances between points of the extended plane -/

/-- The `ℓ^∞` distance between points of the extended plane above the diagonal: the larger of
the distances between their first and between their second coordinates. -/
def pointDist (x y : OffDiag) : ℝ≥0∞ :=
  max (edist x.val.1 y.val.1) (edist x.val.2 y.val.2)

/-- Unfolding `TauCeti.pointDist`. -/
theorem pointDist_def (x y : OffDiag) :
    pointDist x y = max (edist x.val.1 y.val.1) (edist x.val.2 y.val.2) :=
  (rfl)

/-- Every point is at distance `0` from itself. -/
@[simp]
theorem pointDist_self (x : OffDiag) : pointDist x x = 0 := by
  simp [pointDist_def]

/-- The `ℓ^∞` distance is symmetric. -/
theorem pointDist_comm (x y : OffDiag) : pointDist x y = pointDist y x := by
  simp only [pointDist_def, edist_comm x.val.1, edist_comm x.val.2]

/-- The `ℓ^∞` distance vanishes exactly on equal points. -/
@[simp]
theorem pointDist_eq_zero {x y : OffDiag} : pointDist x y = 0 ↔ x = y := by
  simp [pointDist_def, Subtype.ext_iff, Prod.ext_iff]

/-- **Triangle inequality** for the `ℓ^∞` distance between points of the extended plane. -/
theorem pointDist_triangle (x y z : OffDiag) : pointDist x z ≤ pointDist x y + pointDist y z := by
  simp only [pointDist_def, max_le_iff]
  exact ⟨(edist_triangle _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
    (edist_triangle _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

/-- The `ℓ^∞` distance of the point `(b, d)` to the diagonal, `(d - b) / 2`. It is `⊤` when `b`
or `d` is infinite. -/
def diagDist (x : OffDiag) : ℝ≥0∞ :=
  edist x.val.1 x.val.2 / 2

/-- Unfolding `TauCeti.diagDist`. -/
theorem diagDist_def (x : OffDiag) : diagDist x = edist x.val.1 x.val.2 / 2 :=
  (rfl)

/-- The distance to the diagonal of a point with real coordinates `(b, d)` is `(d - b) / 2`. -/
theorem diagDist_eq_ofReal {x : OffDiag} {b d : ℝ} (hb : x.val.1 = b) (hd : x.val.2 = d) :
    diagDist x = ENNReal.ofReal ((d - b) / 2) := by
  have hbd : b < d := by simpa [hb, hd] using x.property
  rw [diagDist_def, hb, hd]
  simp [abs_of_neg (sub_neg.2 hbd), ENNReal.ofReal_div_of_pos]

/-- A point `(b, d)` of the extended plane with `d ≤ b + δ` is within `δ / 2` of the diagonal. -/
theorem diagDist_le_of_le_add {x : OffDiag} {δ : ℝ≥0}
    (h : x.val.2 ≤ x.val.1 + ((δ : ℝ) : EReal)) : diagDist x ≤ δ / 2 := by
  obtain ⟨⟨b, d⟩, hbd⟩ := x
  dsimp only at h hbd
  have hb : b ≠ ⊥ := by
    rintro rfl
    rw [EReal.bot_add, le_bot_iff] at h
    exact hbd.ne_bot h
  lift b to ℝ using ⟨hbd.ne_top, hb⟩
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top (by simp [← EReal.coe_add]) h
  lift d to ℝ using ⟨hd, hbd.ne_bot⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [diagDist_eq_ofReal rfl rfl, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  gcongr
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using sub_le_iff_le_add'.2 h)

/-- The `ℓ^∞` distance between two points of the extended plane with real coordinates `a` and
`b` is `max |a.1 - b.1| |a.2 - b.2|`. -/
theorem pointDist_eq_ofReal {x y : OffDiag} {a b : ℝ × ℝ}
    (hx : x.val = ((a.1 : EReal), (a.2 : EReal))) (hy : y.val = ((b.1 : EReal), (b.2 : EReal))) :
    pointDist x y = ENNReal.ofReal (max |a.1 - b.1| |a.2 - b.2|) := by
  rw [pointDist_def, hx, hy, EReal.edist_coe_coe, EReal.edist_coe_coe, ENNReal.ofReal_max]

/-- The distance to the diagonal is infinite exactly for the points with an infinite
coordinate, the bars born at `-∞` or never dying. -/
theorem diagDist_eq_top_iff {x : OffDiag} : diagDist x = ⊤ ↔ x.val.1 = ⊥ ∨ x.val.2 = ⊤ := by
  have h := x.property
  rw [diagDist_def, ENNReal.div_eq_top_iff, EReal.edist_eq_top_iff]
  simp [h.ne, h.ne_top, h.ne_bot]

/-- Every point above the diagonal is at positive distance from it. -/
theorem diagDist_pos (x : OffDiag) : 0 < diagDist x := by
  rw [diagDist_def, ENNReal.div_pos_iff]
  exact ⟨by simpa using x.property.ne, by simp⟩

/-- The distance to the diagonal is `1`-Lipschitz for the `ℓ^∞` distance:
`diagDist x ≤ pointDist x y + diagDist y`. -/
theorem diagDist_le_pointDist_add (x y : OffDiag) : diagDist x ≤ pointDist x y + diagDist y := by
  have hb : edist x.val.1 y.val.1 ≤ pointDist x y := le_max_left _ _
  have hd : edist y.val.2 x.val.2 ≤ pointDist x y :=
    edist_comm x.val.2 y.val.2 ▸ le_max_right _ _
  have key : edist x.val.1 x.val.2 ≤ pointDist x y * 2 + edist y.val.1 y.val.2 :=
    calc edist x.val.1 x.val.2
        ≤ edist x.val.1 y.val.1 + (edist y.val.1 y.val.2 + edist y.val.2 x.val.2) :=
          (edist_triangle x.val.1 y.val.1 x.val.2).trans
            (add_le_add le_rfl (edist_triangle y.val.1 y.val.2 x.val.2))
      _ ≤ pointDist x y + (edist y.val.1 y.val.2 + pointDist x y) := by gcongr
      _ = pointDist x y * 2 + edist y.val.1 y.val.2 := by ring
  calc diagDist x ≤ (pointDist x y * 2 + edist y.val.1 y.val.2) / 2 := by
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

/-- A matching matches every point of the first diagram whose distance to the diagonal exceeds the
cost of the matching. -/
theorem exists_eq_some_of_cost_lt_diagDist_left {M : Matching D E} {x : D.Pt}
    (h : M.cost < diagDist x.point) : ∃ y, M x = some y :=
  Option.ne_none_iff_exists'.1 fun hx ↦ (diagDist_le_cost_left hx).not_gt h

/-- The inverse of a matching has the same cost. -/
@[simp]
theorem cost_symm (M : Matching D E) : cost M.symm = M.cost := by
  have h : ∀ {D E : Diagram} (M : Matching D E), cost M.symm ≤ M.cost := fun M ↦
    cost_le_iff.2 ⟨fun y x h ↦ pointDist_comm x.point y.point ▸
      pointDist_le_cost ((PEquiv.eq_some_iff M).1 h), fun _ h ↦ diagDist_le_cost_right h,
      fun _ h ↦ diagDist_le_cost_left h⟩
  exact le_antisymm (h M) (by simpa using h M.symm)

/-- A matching matches every point of the second diagram whose distance to the diagonal exceeds
the cost of the matching. -/
theorem exists_eq_some_of_cost_lt_diagDist_right {M : Matching D E} {y : E.Pt}
    (h : M.cost < diagDist y.point) : ∃ x, M x = some y := by
  obtain ⟨x, hx⟩ := exists_eq_some_of_cost_lt_diagDist_left (M := M.symm) (by rwa [cost_symm])
  exact ⟨x, (PEquiv.eq_some_iff M).1 hx⟩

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

/-- The bottleneck distance between two diagrams with finitely many points is attained: it is the
cost of some matching. For infinite diagrams it need not be. -/
theorem exists_cost_eq_bottleneckDist (D E : Diagram) [Finite D.Pt] [Finite E.Pt] :
    ∃ M : Matching D E, M.cost = bottleneckDist D E := by
  have : Finite (Matching D E) := FunLike.finite _
  have : Nonempty (Matching D E) := ⟨⊥⟩
  obtain ⟨M, hM⟩ := Finite.exists_min fun M : Matching D E ↦ M.cost
  exact ⟨M, le_antisymm (le_bottleneckDist_iff.2 hM) (bottleneckDist_le_cost M)⟩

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
