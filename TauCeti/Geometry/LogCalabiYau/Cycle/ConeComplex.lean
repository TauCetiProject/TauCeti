/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order
import TauCeti.Data.ZMod.Basic

/-!
# The cone complex of a cycle and its integral affine charts

Let `D = D_1 + ⋯ + D_n` be a cycle of rational curves with self-intersection numbers
`d_i = D_i^2 ∈ ℤ`. Its cone complex `Σ(D)` (`CycleConePoint n R`) consists of the origin,
rays `ρ_i = R_{>0} v_i`, and two-dimensional cones `σ_{i, i+1}` spanned by `v_i` and `v_{i+1}`,
indexed cyclically by `i ∈ ℤ/nℤ`, equipped with the quotient topology glued from one closed
quadrant `R_{≥ 0}^2` for each `i` (`coneMkPair i`), whose image is `σ_{i, i+1}` (`cone i`). For
`n = 1` the two boundary rays of the single quadrant are identified in its image.

For `n ≥ 3`, Gross, Hacking and Keel define an integral affine structure on `Σ(D) ∖ {0}` by
charts `ψ_i` on the closed star `σ_{i-1,i} ∪ σ_{i,i+1}` of `ρ_i` (`chartDomain i`), linear on each
cone, with `ψ_i(v_{i-1}) = (1, 0)`, `ψ_i(v_i) = (0, 1)` and `ψ_i(v_{i+1}) = (-1, -d_i)`
(`chart d i`). On the open star `openStar i` of `ρ_i`, which is open, `chart d i` restricts to a
homeomorphism `chartHomeomorph` onto the open set `chartImage d i ⊆ R^2`; adjacent open stars
meet in `openCone i`, where the two charts differ by the `SL(2, ℤ)` matrix `[[-d_i, 1], [-1, 0]]`
(`transitionMatrix`), and any two charts differ on the overlap of their open stars by a single
matrix of `SL(2, ℤ)` (`exists_chart_eq_mulVec_chart`).

## Main declarations

* `TauCeti.LogCalabiYau.CycleConePoint`: points of the cyclic cone complex with its glued
  topology, together with `coneMk`, `coneMkPair`, `cone`, `openCone`, `chartDomain` (the closed
  star) and `openStar`.
* `CycleConePoint.chart`, `CycleConePoint.chartImage`, `CycleConePoint.chartHomeomorph`: the
  integral affine chart of a ray, its image, and its restriction to the open star.
* `CycleConePoint.transitionMatrix_mulVec_chart_of_mem_inter`,
  `CycleConePoint.exists_chart_eq_mulVec_chart`: the chart transitions lie in `SL(2, ℤ)`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1).
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

section ConeComplex

/-- Points of the cone complex of a cycle of `n` rational curves over `R` (`0 < x` coordinates on
rays and two-dimensional cones). -/
inductive CycleConePoint (n : ℕ) (R : Type*) [Zero R] [LT R] where
  /-- The common vertex of all the cones. -/
  | origin : CycleConePoint n R
  /-- The point `r · v_i` on ray `ρ_i`, with `r > 0`. -/
  | ray : ZMod n → {x : R // 0 < x} → CycleConePoint n R
  /-- The point `a · v_i + b · v_{i+1}` in the open cone, with `a, b > 0`. -/
  | interior : ZMod n → {x : R // 0 < x} → {x : R // 0 < x} → CycleConePoint n R

namespace CycleConePoint

section Basic

variable {n : ℕ} {R : Type*} [Zero R] [LT R]

/-- The open interior of the `i`-th two-dimensional cone `σ_{i, i+1}`. -/
def openCone (i : ZMod n) : Set (CycleConePoint n R) := {p | ∃ a b, p = .interior i a b}
@[simp] theorem mem_openCone_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ openCone i ↔ ∃ a b, p = .interior i a b := Iff.rfl

/-- The open star of ray `ρ_i` in the punctured cone complex `Σ(D) \ {0}`. -/
def openStar (i : ZMod n) : Set (CycleConePoint n R) :=
  {p | (∃ r, p = .ray i r) ∨ (∃ a b, p = .interior (i - 1) a b) ∨
    (∃ a b, p = .interior i a b)}
@[simp] theorem mem_openStar_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ openStar i ↔ (∃ r, p = .ray i r) ∨ (∃ a b, p = .interior (i - 1) a b) ∨
      (∃ a b, p = .interior i a b) := Iff.rfl

/-- A point of a ray belongs to its open star. -/
theorem ray_mem_openStar (i : ZMod n) (r : {x : R // 0 < x}) :
    ray i r ∈ openStar i :=
  Or.inl ⟨r, rfl⟩

/-- An open cone lies in the open star of its first ray. -/
theorem openCone_subset_openStar (i : ZMod n) : openCone (R := R) i ⊆ openStar i :=
  fun _ hp => Or.inr (Or.inr hp)

/-- An open cone lies in the open star of its second ray. -/
theorem openCone_subset_openStar_succ (i : ZMod n) : openCone (R := R) i ⊆ openStar (i + 1) := by
  intro p hp
  rw [mem_openStar_iff, add_sub_cancel_right]
  exact Or.inr (Or.inl hp)

/-- The origin never lies in `openStar i`. -/
theorem origin_notMem_openStar (i : ZMod n) : (.origin : CycleConePoint n R) ∉ openStar i := by
  rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

/-- Every nonzero point of `CycleConePoint n R` belongs to some `openStar i`. -/
theorem mem_openStar_of_ne_origin {p : CycleConePoint n R} (hp : p ≠ .origin) :
    ∃ i : ZMod n, p ∈ openStar i := by
  cases p with
  | origin => exact absurd rfl hp
  | ray i r => exact ⟨i, ray_mem_openStar i r⟩
  | interior i a b => exact ⟨i, openCone_subset_openStar i ⟨a, b, rfl⟩⟩

/-- For `n ≥ 3`, adjacent open stars `openStar i` and `openStar (i + 1)` intersect in
`openCone i`. -/
theorem openStar_inter_succ (hn : 3 ≤ n) (i : ZMod n) :
    (openStar (R := R) i) ∩ openStar (i + 1) = openCone i := by
  have : Fact (1 < n) := ⟨by omega⟩
  ext p
  constructor
  · rintro ⟨hp1, hp2⟩
    rcases hp1 with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rcases hp2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact absurd (CycleConePoint.ray.inj h).1 (succ_ne_self i).symm
      · cases h
      · cases h
    · rcases hp2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h
      · simp only [add_sub_cancel_right] at h
        exact absurd (CycleConePoint.interior.inj h).1 (pred_ne_self i)
      · have : Fact (2 < n) := ⟨hn⟩
        exact absurd (CycleConePoint.interior.inj h).1 (ZMod.sub_one_ne_add_one i)
    · exact ⟨a, b, rfl⟩
  · exact fun hp => ⟨openCone_subset_openStar i hp, openCone_subset_openStar_succ i hp⟩

/-- Non-adjacent open stars are disjoint. -/
theorem openStar_inter_eq_empty {i j : ZMod n}
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    (openStar (R := R) i) ∩ openStar j = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp1 hp2
  rcases hp1 with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases hp2 with ⟨s, hs⟩ | ⟨c, d, hs⟩ | ⟨c, d, hs⟩ <;>
    simp_all [eq_sub_iff_add_eq, eq_comm]

end Basic

section Order

variable {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]

/-- Construct a point of the `i`-th two-dimensional cone from nonnegative coordinates `(a, b)`. -/
def coneMk (i : ZMod n) (a b : R) (_ha : 0 ≤ a) (_hb : 0 ≤ b) : CycleConePoint n R :=
  if ha0 : 0 < a then
    if hb0 : 0 < b then .interior i ⟨a, ha0⟩ ⟨b, hb0⟩ else .ray i ⟨a, ha0⟩
  else
    if hb0 : 0 < b then .ray (i + 1) ⟨b, hb0⟩ else .origin

/-- Construct a point of the `i`-th cone from a pair of nonnegative coordinates in `R`. -/
def coneMkPair (i : ZMod n) (x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b}) : CycleConePoint n R :=
  coneMk i x.1.val x.2.val x.1.property x.2.property

@[simp]
theorem coneMkPair_apply (i : ZMod n) (x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b}) :
    coneMkPair i x = coneMk i x.1.val x.2.val x.1.property x.2.property := (rfl)

@[simp]
theorem coneMk_zero_zero (i : ZMod n) : coneMk i (0 : R) 0 le_rfl le_rfl = .origin := by
  simp [coneMk]

@[simp]
theorem coneMk_pos_zero (i : ZMod n) {a : R} (ha : 0 < a) :
    coneMk i a 0 ha.le le_rfl = .ray i ⟨a, ha⟩ := by simp [coneMk, ha]

@[simp]
theorem coneMk_zero_pos (i : ZMod n) {b : R} (hb : 0 < b) :
    coneMk i 0 b le_rfl hb.le = .ray (i + 1) ⟨b, hb⟩ := by simp [coneMk, hb]

@[simp]
theorem coneMk_pos_pos (i : ZMod n) {a b : R} (ha : 0 < a) (hb : 0 < b) :
    coneMk i a b ha.le hb.le = .interior i ⟨a, ha⟩ ⟨b, hb⟩ := by simp [coneMk, ha, hb]

/-- Elimination principle for `coneMk`: a property of the coordinates `(a, b)` together with the
point `coneMk i a b` holds once it holds at the origin, on the rays `ρ_i` and `ρ_{i+1}`, and on the
open cone of index `i`, each with its coordinates recorded. -/
theorem coneMk_cases (i : ZMod n) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {P : R → R → CycleConePoint n R → Prop}
    (origin : P 0 0 .origin)
    (ray_left : ∀ a : {x : R // 0 < x}, P a.val 0 (.ray i a))
    (ray_right : ∀ b : {x : R // 0 < x}, P 0 b.val (.ray (i + 1) b))
    (interior : ∀ a b : {x : R // 0 < x}, P a.val b.val (.interior i a b)) :
    P a b (coneMk i a b ha hb) := by
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · rw [coneMk_pos_pos _ ha0 hb0]; exact interior ⟨a, ha0⟩ ⟨b, hb0⟩
  · rw [coneMk_pos_zero _ ha0]; exact ray_left ⟨a, ha0⟩
  · rw [coneMk_zero_pos _ hb0]; exact ray_right ⟨b, hb0⟩
  · rw [coneMk_zero_zero]; exact origin

/-- A point with vanishing first coordinate in `σ_{i, i+1}` is the same point of `σ_{i+1, i+2}`
with vanishing second coordinate: both lie on the ray `ρ_{i+1}` or at the origin. -/
theorem coneMk_zero_left (i : ZMod n) {b : R} (hb : 0 ≤ b) :
    coneMk i 0 b le_rfl hb = coneMk (i + 1) b 0 hb le_rfl := by
  rcases lt_or_eq_of_le hb with hb0 | rfl <;> simp [*]

/-- The `i`-th closed two-dimensional cone `σ_{i, i+1}` in `CycleConePoint n R`. -/
def cone (i : ZMod n) : Set (CycleConePoint n R) := {p | ∃ a b ha hb, p = coneMk i a b ha hb}

/-- A point built from nonnegative coordinates belongs to its closed cone. -/
@[simp] theorem coneMk_mem_cone (i : ZMod n) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coneMk i a b ha hb ∈ cone i :=
  ⟨a, b, ha, hb, rfl⟩

/-- Membership in `cone i` unfolded to its definition. -/
theorem mem_cone_iff_exists_coneMk {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ cone i ↔ ∃ a b ha hb, p = coneMk i a b ha hb := (Iff.rfl)

/-- The cone `σ_{i, i+1}` consists of the origin, the rays `ρ_i` and `ρ_{i+1}`, and the open cone
of index `i`. -/
theorem mem_cone_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ cone i ↔ p = .origin ∨ (∃ r, p = .ray i r) ∨
      (∃ r, p = .ray (i + 1) r) ∨ (∃ a b, p = .interior i a b) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact coneMk_cases i ha hb (P := fun _ _ p => p = .origin ∨ (∃ r, p = .ray i r) ∨
      (∃ r, p = .ray (i + 1) r) ∨ (∃ a b, p = .interior i a b))
      (Or.inl rfl) (fun r => Or.inr (Or.inl ⟨r, rfl⟩))
      (fun r => Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))
      (fun a b => Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))
  · rintro (rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨a, b, rfl⟩)
    · exact ⟨0, 0, le_rfl, le_rfl, (coneMk_zero_zero i).symm⟩
    · exact ⟨r.val, 0, r.property.le, le_rfl, (coneMk_pos_zero i r.property).symm⟩
    · exact ⟨0, r.val, le_rfl, r.property.le, (coneMk_zero_pos i r.property).symm⟩
    · exact ⟨a.val, b.val, a.property.le, b.property.le,
        (coneMk_pos_pos i a.property b.property).symm⟩

/-- The open cone is contained in the closed cone. -/
theorem openCone_subset_cone (i : ZMod n) : (openCone (R := R) i) ⊆ cone i := by
  rintro p ⟨a, b, rfl⟩
  rw [← coneMk_pos_pos i a.property b.property]
  exact coneMk_mem_cone i _ _

/-- The closed star `σ_{i-1, i} ∪ σ_{i, i+1}` of ray `ρ_i`. -/
def chartDomain (i : ZMod n) : Set (CycleConePoint n R) := cone (i - 1) ∪ cone i
@[simp] theorem mem_chartDomain_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ chartDomain i ↔ p ∈ cone (i - 1) ∨ p ∈ cone i := Iff.rfl


/-- Every point of `openStar i` lies in the closed star `chartDomain i`. -/
theorem openStar_subset_chartDomain (i : ZMod n) :
    (openStar (R := R) i) ⊆ chartDomain i := by
  rintro p (⟨r, rfl⟩ | hp | hp)
  · refine Or.inr ?_
    rw [← coneMk_pos_zero i r.property]
    exact coneMk_mem_cone i _ _
  · exact Or.inl (openCone_subset_cone (i - 1) hp)
  · exact Or.inr (openCone_subset_cone i hp)


section Topology

variable [TopologicalSpace R]

/-- Quotient topology on `CycleConePoint n R` glued from the closed cones `coneMkPair i`. -/
instance instTopologicalSpace : TopologicalSpace (CycleConePoint n R) :=
  ⨆ i : ZMod n, TopologicalSpace.coinduced (coneMkPair i) inferInstance

/-- A set of `CycleConePoint n R` is open iff its preimage in every closed cone is open. -/
theorem isOpen_iff_coneMkPair {U : Set (CycleConePoint n R)} :
    IsOpen U ↔ ∀ i : ZMod n, IsOpen (coneMkPair i ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- Each closed cone `coneMkPair i : R_{≥ 0}^2 → CycleConePoint n R` is continuous. -/
theorem continuous_coneMkPair (i : ZMod n) :
    Continuous (coneMkPair (n := n) (R := R) i) :=
  continuous_iff_coinduced_le.mpr
    (le_iSup (fun j : ZMod n => TopologicalSpace.coinduced (coneMkPair (R := R) j) inferInstance) i)

/-- A map out of `CycleConePoint n R` is continuous iff its restriction to every closed cone is. -/
theorem continuous_iff_coneMkPair {Y : Type*} [TopologicalSpace Y]
    {f : CycleConePoint n R → Y} : Continuous f ↔ ∀ i : ZMod n, Continuous (f ∘ coneMkPair i) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

omit [TopologicalSpace R] in
/-- The points of the closed cone `coneMkPair j` lying in `openStar i`: those of the cone
`σ_{i-1, i}` with positive second coordinate and those of `σ_{i, i+1}` with positive first
coordinate. -/
theorem preimage_coneMkPair_openStar (i j : ZMod n) :
    coneMkPair j ⁻¹' (openStar (R := R) i) =
      {x | (j = i - 1 ∧ 0 < x.2.val) ∨ (j = i ∧ 0 < x.1.val)} := by
  ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [Set.mem_preimage, coneMkPair_apply, Set.mem_ofPred_eq]
  refine coneMk_cases j ha hb
    (P := fun a b p => p ∈ openStar i ↔ (j = i - 1 ∧ 0 < b) ∨ (j = i ∧ 0 < a))
    ?_ ?_ ?_ ?_
  · simp
  · intro a; simp [a.property]
  · intro b; simp [b.property, ← eq_sub_iff_add_eq]
  · intro a b; simp [a.property, b.property]

/-- Each open star `openStar i` is open in the glued cone complex topology. -/
theorem isOpen_openStar [OrderClosedTopology R] (i : ZMod n) :
    IsOpen (openStar (R := R) i) := by
  rw [isOpen_iff_coneMkPair]
  intro j
  rw [preimage_coneMkPair_openStar i j]
  exact (isOpen_const.inter (isOpen_lt continuous_const
    (continuous_subtypeVal.comp continuous_snd))).union
    (isOpen_const.inter (isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)))

end Topology

end Order

end CycleConePoint

end ConeComplex

namespace CycleConePoint

section Matrices

/-- The chart transition matrix `[[-k, 1], [-1, 0]] ∈ SL(2, ℤ)`: for `n ≥ 3`, on the overlap of the
open stars of `ρ_i` and `ρ_{i+1}`, the chart of `ρ_{i+1}` is this matrix, with `k = d_i`, times the
chart of `ρ_i` (`transitionMatrix_mulVec_chart_of_mem_inter`). -/
def transitionMatrix (k : ℤ) : SL(2, ℤ) := .mk !![-k, 1; -1, 0] (by simp [det_fin_two_of])

@[simp] theorem coe_transitionMatrix (k : ℤ) :
    (transitionMatrix k : Matrix (Fin 2) (Fin 2) ℤ) = !![-k, 1; -1, 0] := (rfl)

-- Reduce the action on basis vectors before expanding the matrix entries.
@[simp↓] theorem transitionMatrix_mulVec_e2 (k : ℤ) :
    (transitionMatrix k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp↓] theorem transitionMatrix_mulVec_e1 (k : ℤ) :
    (transitionMatrix k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![-k, -1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Matrices

section Charts

/-- The integral affine chart `ψ_i` of the ray `ρ_i` attached to the self-intersection numbers
`d`, as a total function on `Σ(D)`: it is linear on each of the two cones `σ_{i-1,i}` and
`σ_{i,i+1}` of the closed star `chartDomain i`, with `v_{i-1} ↦ (1, 0)`, `v_i ↦ (0, 1)` and
`v_{i+1} ↦ (-1, -d_i)`, and it is `0` off that star. These prescriptions are compatible only when
the rays `ρ_{i-1}`, `ρ_i`, `ρ_{i+1}` are distinct. Evaluation on `ρ_i` and the open cone of index
`i` uses `n ≠ 1`, while evaluation on `ρ_{i+1}` and the closed cone `σ_{i,i+1}` uses `n ≥ 3`. -/
noncomputable def chart {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (i : ZMod n) : CycleConePoint n R → (Fin 2 → R)
  | .origin => 0
  | .ray j r =>
    if j = i - 1 then ![r.val, 0]
    else if j = i then ![0, r.val]
    else if j = i + 1 then ![-r.val, -(d i : R) * r.val]
    else 0
  | .interior j a b =>
    if j = i - 1 then ![a.val, b.val]
    else if j = i then ![-b.val, a.val - (d i : R) * b.val]
    else 0

/-- The region `{v | d_i · min(0, v_0) < v_1}` of `R^2`. It is open (`isOpen_chartImage`), and
for `n ≥ 3` over a strictly ordered ring it is the image of the open star `openStar i` under
`chart d i` (`chartHomeomorph`). -/
def chartImage {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (d : ZMod n → ℤ) (i : ZMod n) : Set (Fin 2 → R) :=
  {v | (d i : R) * min 0 (v 0) < v 1}

/-- Membership in the chart image `chartImage d i`. -/
@[simp] theorem mem_chartImage_iff {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    {d : ZMod n → ℤ} {i : ZMod n} {v : Fin 2 → R} :
    v ∈ chartImage d i ↔ (d i : R) * min 0 (v 0) < v 1 :=
  Iff.rfl

section ChartEval

variable {n : ℕ} {R : Type*} [CommRing R] [LT R]

@[simp] theorem chart_origin (d : ZMod n → ℤ) (i : ZMod n) : chart (R := R) d i .origin = 0 := (rfl)
@[simp] theorem chart_ray_pred (d : ZMod n → ℤ) (i : ZMod n) (r : {x : R // 0 < x}) :
    chart d i (.ray (i - 1) r) = ![r.val, 0] := by simp [chart]

theorem chart_ray_self (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n)
    (r : {x : R // 0 < x}) : chart d i (.ray i r) = ![0, r.val] := by
  have := ZMod.nontrivial_iff.mpr hn
  simp [chart, (pred_ne_self i).symm]

theorem chart_ray_succ (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (r : {x : R // 0 < x}) : chart d i (.ray (i + 1) r) = ![-r.val, -(d i : R) * r.val] := by
  have : Fact (1 < n) := ⟨by omega⟩
  have : Fact (2 < n) := ⟨hn⟩
  simp [chart, (ZMod.sub_one_ne_add_one i).symm, succ_ne_self i]

@[simp] theorem chart_interior_pred (d : ZMod n → ℤ) (i : ZMod n) (a b : {x : R // 0 < x}) :
    chart d i (.interior (i - 1) a b) = ![a.val, b.val] := by simp [chart]

theorem chart_interior_self (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n)
    (a b : {x : R // 0 < x}) :
    chart d i (.interior i a b) = ![-b.val, a.val - (d i : R) * b.val] := by
  have := ZMod.nontrivial_iff.mpr hn
  simp [chart, (pred_ne_self i).symm]

end ChartEval

section ChartProps

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
/-- The chart `chart d i` vanishes off the closed star `chartDomain i`. -/
theorem chart_eq_zero_of_notMem_chartDomain (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∉ chartDomain i) : chart d i p = 0 := by
  simp only [mem_chartDomain_iff, mem_cone_iff, sub_add_cancel, not_or] at hp
  cases p with
  | origin => rfl
  | ray j r => simp_all [chart]
  | interior j a b => simp_all [chart]

omit [IsStrictOrderedRing R] in
/-- Value of `chart d i` on the preceding cone `cone (i - 1)`. -/
theorem chart_coneMk_pred (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d i (coneMk (i - 1) a b ha hb) = ![a, b] := by
  refine coneMk_cases (i - 1) ha hb (P := fun a b p => chart d i p = ![a, b]) ?_ ?_ ?_ ?_
  · ext t; fin_cases t <;> simp
  · intro a; simp
  · intro b; simp [sub_add_cancel, chart_ray_self hn]
  · intro a b; simp

omit [IsStrictOrderedRing R] in
/-- Value of `chart d (i + 1)` on `cone i`. -/
theorem chart_succ_coneMk (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d (i + 1) (coneMk i a b ha hb) = ![a, b] := by
  simpa only [add_sub_cancel_right] using chart_coneMk_pred hn d (i + 1) ha hb

omit [IsStrictOrderedRing R] in
/-- Value of `chart d i` on the cone `cone i`. -/
theorem chart_coneMk_self (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d i (coneMk i a b ha hb) = ![-b, a - (d i : R) * b] := by
  refine coneMk_cases i ha hb (P := fun a b p => chart d i p = ![-b, a - (d i : R) * b])
    ?_ ?_ ?_ ?_
  · ext t; fin_cases t <;> simp
  · intro a; simp [chart_ray_self (n := n) (by omega)]
  · intro b; simp [chart_ray_succ hn]
  · intro a b; simp [chart_interior_self (n := n) (by omega)]

/-- The wall relation `v_{i-1} + v_{i+1} = -d_i v_i` in the chart `chart d i`. -/
theorem chart_ray_add_chart_ray (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    chart d i (ray (i - 1) ⟨1, one_pos⟩ : CycleConePoint n R) +
        chart d i (ray (i + 1) ⟨1, one_pos⟩ : CycleConePoint n R) =
      (-(d i : R)) • chart d i (ray i ⟨1, one_pos⟩ : CycleConePoint n R) := by
  rw [chart_ray_pred, chart_ray_succ hn, chart_ray_self (by omega)]
  ext t; fin_cases t <;> simp

omit [IsStrictOrderedRing R] in
/-- On overlaps `cone i`, adjacent charts differ by `transitionMatrix (d i) ∈ SL(2, ℤ)`. -/
theorem transitionMatrix_mulVec_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∈ cone i) :
    ((transitionMatrix (d i) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p =
      chart d (i + 1) p := by
  rcases hp with ⟨a, b, ha, hb, rfl⟩
  rw [chart_coneMk_self hn d i ha hb, chart_succ_coneMk (by omega) d i ha hb]
  ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit [IsStrictOrderedRing R] in
/-- On the open-star overlap `openStar i ∩ openStar (i + 1)`, adjacent charts differ by
`transitionMatrix (d i)`. -/
theorem transitionMatrix_mulVec_chart_of_mem_inter (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R}
    (hp : p ∈ openStar i ∩ openStar (i + 1)) :
    ((transitionMatrix (d i) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p =
      chart d (i + 1) p := by
  rw [openStar_inter_succ hn i] at hp
  exact transitionMatrix_mulVec_chart hn d i (openCone_subset_cone i hp)

omit [IsStrictOrderedRing R] in
/-- Any two charts differ by a single matrix of `SL(2, ℤ)` on the overlap of the open stars of
their rays: the identity for equal rays, `transitionMatrix` or its inverse for adjacent rays,
and the overlap is empty otherwise. -/
theorem exists_chart_eq_mulVec_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i₁ i₂ : ZMod n) :
    ∃ g : SL(2, ℤ), ∀ q ∈ openStar (R := R) i₁ ∩ openStar i₂,
      chart d i₂ q = ((g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i₁ q := by
  by_cases h0 : i₂ = i₁
  · subst h0; exact ⟨1, fun q _ => by simp⟩
  by_cases h1 : i₂ = i₁ + 1
  · subst h1
    exact ⟨transitionMatrix (d i₁),
      fun q hq => (transitionMatrix_mulVec_chart_of_mem_inter hn d i₁ hq).symm⟩
  by_cases h2 : i₂ = i₁ - 1
  · subst h2
    refine ⟨(transitionMatrix (d (i₁ - 1)))⁻¹, fun q hq => ?_⟩
    have htr := transitionMatrix_mulVec_chart_of_mem_inter hn d (i₁ - 1) (p := q)
      (by rw [sub_add_cancel]; exact ⟨hq.2, hq.1⟩)
    rw [sub_add_cancel] at htr
    rw [← htr, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul]
    simp
  · refine ⟨1, fun q hq => absurd hq ?_⟩
    rw [openStar_inter_eq_empty h0 h1 h2]
    exact Set.notMem_empty q

/-- Each chart `chart d i` is injective on the closed star `chartDomain i`. -/
theorem injOn_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    Set.InjOn (chart (R := R) d i) (chartDomain i) := by
  have hcross {a₁ b₁ a₂ b₂ : R} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
      (heq : chart d i (coneMk (i - 1) a₁ b₁ ha₁ hb₁) =
        chart d i (coneMk i a₂ b₂ ha₂ hb₂)) :
      coneMk (i - 1) a₁ b₁ ha₁ hb₁ = coneMk i a₂ b₂ ha₂ hb₂ := by
    rw [chart_coneMk_pred (by omega) d i ha₁ hb₁, chart_coneMk_self hn d i ha₂ hb₂] at heq
    have h0 : a₁ = -b₂ := by simpa using congrFun heq 0
    have ha1 : a₁ = 0 := by linarith
    have hb2 : b₂ = 0 := by linarith
    have h1' : b₁ = a₂ := by simpa [ha1, hb2] using congrFun heq 1
    subst ha1 hb2 h1'
    exact (coneMk_zero_left (i - 1) hb₁).trans (by simp [sub_add_cancel])
  intro p hp q hq heq
  rcases hp with ⟨a₁, b₁, ha₁, hb₁, rfl⟩ | ⟨a₁, b₁, ha₁, hb₁, rfl⟩ <;>
    rcases hq with ⟨a₂, b₂, ha₂, hb₂, rfl⟩ | ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  · rw [chart_coneMk_pred (by omega) d i ha₁ hb₁,
      chart_coneMk_pred (by omega) d i ha₂ hb₂] at heq
    have ha : a₁ = a₂ := by simpa using congrFun heq 0
    have hb : b₁ = b₂ := by simpa using congrFun heq 1
    subst ha hb; rfl
  · exact hcross ha₁ hb₁ ha₂ hb₂ heq
  · exact (hcross ha₂ hb₂ ha₁ hb₁ heq.symm).symm
  · rw [chart_coneMk_self hn d i ha₁ hb₁, chart_coneMk_self hn d i ha₂ hb₂] at heq
    have hb : b₁ = b₂ := neg_inj.mp (by simpa using congrFun heq 0); subst hb
    have ha : a₁ = a₂ := by
      have h1' : a₁ - (d i : R) * b₁ = a₂ - (d i : R) * b₁ := by simpa using congrFun heq 1
      linarith
    subst ha; rfl

/-- `chart d i` maps `openStar i` into `chartImage d i`. -/
theorem chart_mem_chartImage (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∈ openStar i) :
    chart d i p ∈ chartImage d i := by
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · simp [chart_ray_self hn, r.property]
  · simp [min_eq_left a.property.le, b.property]
  · simp only [mem_chartImage_iff, chart_interior_self hn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [min_eq_right (neg_nonpos.mpr b.property.le)]
    linarith [a.property]

section Topology

omit [IsStrictOrderedRing R] in
/-- The chart image `chartImage d i` is open in `R^2`. -/
theorem isOpen_chartImage [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]
    (d : ZMod n → ℤ) (i : ZMod n) :
    IsOpen (chartImage (R := R) d i) := by
  exact isOpen_lt (continuous_const.mul (continuous_const.min (continuous_apply 0)))
    (continuous_apply 1)

omit [IsStrictOrderedRing R] in
/-- On `chartImage d i`, a nonnegative first coordinate forces a positive second coordinate. -/
private lemma pos_one_of_mem_chartImage {d : ZMod n → ℤ} {i : ZMod n} {v : Fin 2 → R}
    (hv : v ∈ chartImage d i) (h0 : 0 ≤ v 0) : 0 < v 1 := by
  simpa [min_eq_left h0] using hv

/-- On `chartImage d i`, a nonpositive first coordinate forces `0 < v_1 - d_i v_0`. -/
private lemma sub_pos_of_mem_chartImage {d : ZMod n → ℤ} {i : ZMod n} {v : Fin 2 → R}
    (hv : v ∈ chartImage d i) (h0 : v 0 ≤ 0) : 0 < v 1 - (d i : R) * v 0 := by
  rw [mem_chartImage_iff, min_eq_right h0] at hv
  exact sub_pos.mpr hv

private noncomputable def chartInv {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (d : ZMod n → ℤ) (i : ZMod n) (v : chartImage (R := R) d i) :
    CycleConePoint n R :=
  if hpos : 0 < v.val 0 then
    .interior (i - 1) ⟨v.val 0, hpos⟩ ⟨v.val 1, pos_one_of_mem_chartImage v.property hpos.le⟩
  else if hz : v.val 0 = 0 then
    .ray i ⟨v.val 1, pos_one_of_mem_chartImage v.property hz.ge⟩
  else
    have hneg : 0 < -v.val 0 := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hz)
    .interior i ⟨v.val 1 - (d i : R) * v.val 0, sub_pos_of_mem_chartImage v.property
      (not_lt.mp hpos)⟩ ⟨-v.val 0, hneg⟩

private lemma chartInv_mem_openStar (d : ZMod n → ℤ) (i : ZMod n) (v : chartImage (R := R) d i) :
    chartInv d i v ∈ openStar i := by
  dsimp only [chartInv]; split_ifs
  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · exact ray_mem_openStar i _
  · exact openCone_subset_openStar i ⟨_, _, rfl⟩

private lemma chart_chartInv (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n)
    (v : chartImage (R := R) d i) : chart d i (chartInv d i v) = v.val := by
  dsimp only [chartInv]; split_ifs with hpos hz
  · ext t; fin_cases t <;> simp
  · ext t; fin_cases t <;> simp [chart_ray_self hn, hz]
  · ext t; fin_cases t <;> simp [chart_interior_self hn]

private lemma chartInv_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∈ openStar i) :
    chartInv d i ⟨chart d i p, chart_mem_chartImage (by omega) d i hp⟩ = p :=
  injOn_chart hn d i (openStar_subset_chartDomain i (chartInv_mem_openStar d i _))
    (openStar_subset_chartDomain i hp) (chart_chartInv (by omega) d i _)

private lemma chartInv_eq_ite (d : ZMod n → ℤ) (i : ZMod n) (v : chartImage (R := R) d i) :
    chartInv (R := R) d i v = if 0 ≤ v.val 0 then
      coneMkPair (i - 1)
        (⟨max (v.val 0) 0, le_max_right _ _⟩, ⟨max (v.val 1) 0, le_max_right _ _⟩)
    else
      coneMkPair i
        (⟨max (v.val 1 - (d i : R) * v.val 0) 0, le_max_right _ _⟩,
         ⟨max (-v.val 0) 0, le_max_right _ _⟩) := by
  rcases lt_trichotomy (v.val 0) 0 with hneg | hz | hpos
  · have h1 := sub_pos_of_mem_chartImage v.property hneg.le
    have h0 := neg_pos.mpr hneg
    simp [chartInv, hneg.ne, hneg.not_gt, hneg.not_ge, max_eq_left h1.le, max_eq_left h0.le,
      coneMk_pos_pos _ h1 h0]
  · have h1 := pos_one_of_mem_chartImage v.property hz.ge
    simp [chartInv, hz, max_eq_left h1.le, coneMk_zero_pos _ h1]
  · have h1 := pos_one_of_mem_chartImage v.property hpos.le
    simp [chartInv, hpos, hpos.le, max_eq_left h1.le, coneMk_pos_pos _ hpos h1]

private lemma continuous_chartInv_val [TopologicalSpace R] [OrderClosedTopology R]
    [IsTopologicalRing R] (d : ZMod n → ℤ) (i : ZMod n) :
    Continuous (chartInv (R := R) d i) := by
  have h0 : Continuous (fun v : chartImage (R := R) d i => v.val 0) :=
    (continuous_apply 0).comp continuous_subtypeVal
  have h1 : Continuous (fun v : chartImage (R := R) d i => v.val 1) :=
    (continuous_apply 1).comp continuous_subtypeVal
  rw [funext (chartInv_eq_ite d i)]
  refine continuous_if_le continuous_const h0 ?_ ?_ fun v hv => ?_
  · exact ((continuous_coneMkPair (i - 1)).comp
      (Continuous.prodMk ((h0.max continuous_const).subtype_mk _)
        ((h1.max continuous_const).subtype_mk _))).continuousOn
  · exact ((continuous_coneMkPair i).comp
      (Continuous.prodMk (((h1.sub (continuous_const.mul h0)).max continuous_const).subtype_mk _)
        ((h0.neg.max continuous_const).subtype_mk _))).continuousOn
  · have hp1 := pos_one_of_mem_chartImage v.property hv.le
    simp only [← hv, mul_zero, sub_zero, neg_zero, max_self, max_eq_left hp1.le,
      coneMkPair_apply]
    rw [coneMk_zero_pos _ hp1, sub_add_cancel, coneMk_pos_zero _ hp1]

omit [IsStrictOrderedRing R] in
private lemma preimage_coneMkPair_chart_preimage (hn : 3 ≤ n) (d : ZMod n → ℤ) (i j : ZMod n)
    (U' : Set (Fin 2 → R)) :
    coneMkPair j ⁻¹' (openStar i ∩ chart d i ⁻¹' U') =
      if j = i - 1 then
        {x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} | 0 < x.2.val ∧ ![x.1.val, x.2.val] ∈ U'}
      else if j = i then
        {x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} |
          0 < x.1.val ∧ ![-x.2.val, x.1.val - (d i : R) * x.2.val] ∈ U'}
      else ∅ := by
  ext x
  rw [Set.mem_preimage, Set.mem_inter_iff, ← Set.mem_preimage,
    preimage_coneMkPair_openStar i j]
  have : Fact (1 < n) := ⟨by omega⟩
  split_ifs with hji1 hji
  · subst j
    simp [pred_ne_self i, chart_coneMk_pred (by omega) d i x.1.property x.2.property]
  · subst j
    simp [hji1, chart_coneMk_self hn d i x.1.property x.2.property]
  · simp [hji1, hji]

omit [IsStrictOrderedRing R] in
/-- The preimage of an open set under a chart is open on its open star. -/
theorem isOpen_openStar_inter_chart_preimage [TopologicalSpace R] [OrderClosedTopology R]
    [IsTopologicalRing R] (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {U : Set (Fin 2 → R)} (hU : IsOpen U) : IsOpen (openStar i ∩ chart d i ⁻¹' U) := by
  rw [isOpen_iff_coneMkPair]; intro j
  rw [preimage_coneMkPair_chart_preimage hn d i j U]
  have hfst : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hsnd : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  split_ifs
  · exact (isOpen_lt continuous_const hsnd).inter
      (hU.preimage (continuous_pi fun t => by fin_cases t <;> [exact hfst; exact hsnd]))
  · exact (isOpen_lt continuous_const hfst).inter (hU.preimage
      (continuous_pi fun t => by
        fin_cases t <;> [exact hsnd.neg; exact hfst.sub (continuous_const.mul hsnd)]))
  · exact isOpen_empty

/-- On the open star `openStar i`, `chart d i` restricts to a homeomorphism onto the open subset
`chartImage d i ⊆ R^2`. -/
noncomputable def chartHomeomorph [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]
    (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    openStar (R := R) i ≃ₜ chartImage (R := R) d i where
  toFun p := ⟨chart d i p.val, chart_mem_chartImage (by omega) d i p.property⟩
  invFun v := ⟨chartInv d i v, chartInv_mem_openStar d i v⟩
  left_inv p := Subtype.ext (chartInv_chart hn d i p.property)
  right_inv v := Subtype.ext (chart_chartInv (by omega) d i v)
  continuous_toFun := by
    rw [continuous_def]; intro U hU
    rcases isOpen_induced_iff.mp hU with ⟨U', hU', rfl⟩
    have hOpen := isOpen_openStar_inter_chart_preimage hn d i hU'
    exact isOpen_induced_iff.mpr ⟨_, hOpen, by ext p; simp⟩
  continuous_invFun := Continuous.subtype_mk (continuous_chartInv_val d i) _

@[simp] theorem chartHomeomorph_apply [TopologicalSpace R] [OrderClosedTopology R]
    [IsTopologicalRing R] (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (p : openStar (R := R) i) : (chartHomeomorph hn d i p).val = chart d i p.val :=
  (rfl)

/-- The inverse chart uses coordinates in `cone (i - 1)` when the first chart coordinate is
nonnegative, and in `cone i` otherwise. -/
@[simp] theorem chartHomeomorph_symm_apply [TopologicalSpace R] [OrderClosedTopology R]
    [IsTopologicalRing R] (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (v : chartImage (R := R) d i) :
    ((chartHomeomorph hn d i).symm v).val = if 0 ≤ v.val 0 then
      coneMk (i - 1) (max (v.val 0) 0) (max (v.val 1) 0) (le_max_right _ _) (le_max_right _ _)
    else
      coneMk i (max (v.val 1 - (d i : R) * v.val 0) 0) (max (-v.val 0) 0)
        (le_max_right _ _) (le_max_right _ _) := by
  simp only [chartHomeomorph, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]
  simpa only [coneMkPair_apply] using chartInv_eq_ite d i v

end Topology

end ChartProps

end Charts

end CycleConePoint

end TauCeti.LogCalabiYau
