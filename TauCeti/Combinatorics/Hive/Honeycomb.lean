/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.Pi.FinThree
public import TauCeti.Combinatorics.Hive.SimplicialInterpolation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Honeycombs and the hive dictionary

The rank-`n` honeycomb graph is dual to the unit-triangle subdivision of `Δₙ`: its vertices are
the unit triangles `TauCeti.Hive.UnitTriangle n`, its bounded edges are the pairs of a downward and
an adjacent upward triangle (`TauCeti.Hive.UnitTriangle.IsAdjacent`), and its `3n` rays are dual to
the unit edges on the boundary of `Δₙ`. A **honeycomb** (`TauCeti.Honeycomb n R`) places each vertex
in the plane `{(u, v, w) | u + v + w = 0}` so that every bounded edge has a constant coordinate and
nonnegative length in the direction it is assigned. For the edge joining `D = down s` and
`U = adjacentUp s i` the constant coordinate is the `(i + 1)`-th one, and `U - D` is a nonnegative
multiple of `e_i - e_{i+2}` (`TauCeti.Honeycomb.exists_apply_eq_add_single_sub_single`), since
this edge-constant description is equivalent to the directional one
(`Pi.exists_eq_add_single_sub_single_iff`).

The **hive dictionary** reads off a honeycomb from a hive `h` by placing the vertex dual to each
unit triangle at the zero-sum triple of differences of `h` along its edges,
`TauCeti.Hive.triangleGradient`. The rhombus slack of `h` on the rhombus formed by `D` and `U` is
the length of the dual edge (`TauCeti.Hive.edgeLength_toHoneycomb`), so rhombus concavity, which
`TauCeti.Hive.isRhombusConcave_iff_triangleGradient_le` states in terms of triangle gradients, is
nonnegativity of all edge lengths.
Conversely every honeycomb integrates uniquely to a normalized hive, whose differences along the
lattice edges are the constant coordinates of the dual honeycomb edges and rays. This gives an
additive equivalence between normalized hives and honeycombs of the same rank
(`TauCeti.Hive.honeycombAddEquiv`), under which rhombus slacks are edge lengths and the hive
boundary lists the constant coordinates of the rays (`TauCeti.Hive.boundary_toHoneycomb`). Pushing
forward along ordered additive maps, such as `ℤ → ℚ → ℝ`, commutes with the dictionary
(`TauCeti.Hive.toHoneycomb_map`, `TauCeti.Honeycomb.toHive_map`).

## Main definitions

* `TauCeti.Hive.UnitTriangle.IsAdjacent` (in `TauCeti.Combinatorics.Hive.UnitTriangle`): the bounded
  edges of the honeycomb graph.
* `TauCeti.Honeycomb`, `TauCeti.Honeycomb.edgeLength`, `TauCeti.Honeycomb.boundary`,
  `TauCeti.Honeycomb.map`: honeycombs, the lengths of their bounded edges, the constant
  coordinates of their rays, and change of coefficients.
* `TauCeti.Hive.toHoneycomb`, `TauCeti.Honeycomb.toHive`, `TauCeti.Hive.honeycombAddEquiv`: the
  hive dictionary.

## Main results

* `TauCeti.Hive.edgeLength_toHoneycomb`, `TauCeti.Honeycomb.rhombusSlack_toHive`: rhombus slacks
  are edge lengths.
* `TauCeti.Hive.boundary_toHoneycomb`, `TauCeti.Honeycomb.boundary_antitone`,
  `TauCeti.Honeycomb.sum_boundary`: the rays of a honeycomb carry the hive boundary, so their
  constant coordinates decrease weakly along each side and have total sum zero.
* `TauCeti.Honeycomb.equivOne`, `TauCeti.Hive.edgeLength_toHoneycomb_exampleTwo`: in rank `1` every
  point of the plane is a honeycomb, and the rank-`2` hive with slacks `1, 0, 1` is the honeycomb
  with edge lengths `1, 0, 1`.

## References

* A. Knutson and T. Tao, *The honeycomb model of $\mathrm{GL}_n(\mathbb{C})$ tensor products I:
  proof of the saturation conjecture*, J. Amer. Math. Soc. **12** (1999), 1055–1090, §2 and
  Appendix 2.
-/

public section

open scoped BigOperators

namespace TauCeti

open Hive

/-! ### Honeycombs -/

/-- A rank-`n` **honeycomb** with coordinates in `R`: a location in the plane
`{(u, v, w) | u + v + w = 0}` for every vertex of the honeycomb graph, that is for every unit
triangle of `Δₙ`, such that the two endpoints `D = down s` and `U = adjacentUp s i` of every
bounded edge share their `(i + 1)`-th coordinate and the edge has nonnegative length
`U i - D i`. The `3n` rays impose no condition; their constant coordinates are
`TauCeti.Honeycomb.boundary`. -/
structure Honeycomb (n : ℕ) (R : Type*) [AddCommMonoid R] [LE R] where
  /-- The location of each vertex of the honeycomb graph. -/
  loc : Hive.UnitTriangle n → Fin 3 → R
  /-- Every vertex lies in the plane `u + v + w = 0`. -/
  sum_loc' : ∀ T, ∑ i, loc T i = 0
  /-- Every bounded edge has a constant coordinate, its `(i + 1)`-th one. -/
  loc_eq_of_isAdjacent' :
    ∀ ⦃D U i⦄, Hive.UnitTriangle.IsAdjacent D U i → loc U (i + 1) = loc D (i + 1)
  /-- Every bounded edge has nonnegative length. -/
  loc_le_of_isAdjacent' : ∀ ⦃D U i⦄, Hive.UnitTriangle.IsAdjacent D U i → loc D i ≤ loc U i

namespace Honeycomb

section Basic

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LE R]

instance instFunLike : FunLike (Honeycomb n R) (UnitTriangle n) (Fin 3 → R) where
  coe := loc
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

@[simp] theorem loc_eq_coe (c : Honeycomb n R) : c.loc = ⇑c := (rfl)

@[ext] theorem ext {c₁ c₂ : Honeycomb n R} (h : ∀ T i, c₁ T i = c₂ T i) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun T => funext (h T)

@[simp] theorem coe_mk (loc : UnitTriangle n → Fin 3 → R) (h₁ h₂ h₃) :
    ⇑(⟨loc, h₁, h₂, h₃⟩ : Honeycomb n R) = loc := (rfl)

/-- Every vertex of a honeycomb lies in the plane `u + v + w = 0`. -/
@[simp] theorem sum_apply (c : Honeycomb n R) (T : UnitTriangle n) : ∑ i, c T i = 0 :=
  c.sum_loc' T

/-- The endpoints of a bounded edge share the constant coordinate of that edge. -/
theorem apply_eq_of_isAdjacent (c : Honeycomb n R) {D U : UnitTriangle n} {i : Fin 3}
    (h : UnitTriangle.IsAdjacent D U i) : c U (i + 1) = c D (i + 1) :=
  c.loc_eq_of_isAdjacent' h

/-- Every bounded edge of a honeycomb has nonnegative length. -/
theorem apply_le_of_isAdjacent (c : Honeycomb n R) {D U : UnitTriangle n} {i : Fin 3}
    (h : UnitTriangle.IsAdjacent D U i) : c D i ≤ c U i :=
  c.loc_le_of_isAdjacent' h

/-- The endpoints `adjacentUp s i` and `down s` share their `(i + 1)`-th coordinate. -/
theorem apply_adjacentUp_add_one (c : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) :
    c (adjacentUp s i) (i + 1) = c (.down s) (i + 1) :=
  c.apply_eq_of_isAdjacent (.down_adjacentUp s i)

/-- The constant coordinates of the `3n` rays: the ray dual to the `i`-th unit edge on side `s` of
`Δₙ` leaves the upward triangle `up (edgePoint (n - 1) s i)` with constant `s`-th coordinate. -/
def boundary : {n : ℕ} → Honeycomb n R → Fin 3 → Fin n → R
  | 0, _, _, i => i.elim0
  | m + 1, c, s, i => c (.up (Vertex.edgePoint m s i)) s

@[simp] theorem boundary_apply (c : Honeycomb (m + 1) R) (s : Fin 3) (i : Fin (m + 1)) :
    c.boundary s i = c (.up (Vertex.edgePoint m s i)) s := (rfl)

end Basic

/-! #### Honeycombs form an additive monoid -/

section Monoid

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]

instance : Zero (Honeycomb n R) :=
  ⟨⟨0, fun _ => by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩⟩

@[simp] theorem coe_zero : ⇑(0 : Honeycomb n R) = 0 := (rfl)

@[simp] theorem boundary_zero : (0 : Honeycomb n R).boundary = 0 := by
  rcases n with _ | m
  · funext s i; exact i.elim0
  · rfl

variable [IsOrderedAddMonoid R]

instance : Add (Honeycomb n R) where
  add c₁ c₂ := ⟨⇑c₁ + ⇑c₂, fun T => by simp [Finset.sum_add_distrib],
    fun _ _ _ h => by simp [c₁.apply_eq_of_isAdjacent h, c₂.apply_eq_of_isAdjacent h],
    fun _ _ _ h => add_le_add (c₁.apply_le_of_isAdjacent h) (c₂.apply_le_of_isAdjacent h)⟩

@[simp] theorem coe_add (c₁ c₂ : Honeycomb n R) : ⇑(c₁ + c₂) = ⇑c₁ + ⇑c₂ := (rfl)

instance : SMul ℕ (Honeycomb n R) where
  smul k c := ⟨k • ⇑c, fun T => by simp [← Finset.smul_sum],
    fun _ _ _ h => by simp [c.apply_eq_of_isAdjacent h],
    fun _ _ _ h => by simpa using nsmul_le_nsmul_right (c.apply_le_of_isAdjacent h) k⟩

@[simp] theorem coe_nsmul (k : ℕ) (c : Honeycomb n R) : ⇑(k • c) = k • ⇑c := (rfl)

instance : AddCommMonoid (Honeycomb n R) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ => rfl

@[simp] theorem boundary_add (c₁ c₂ : Honeycomb n R) :
    (c₁ + c₂).boundary = c₁.boundary + c₂.boundary := by
  rcases n with _ | m
  · funext s i; exact i.elim0
  · rfl

@[simp] theorem boundary_nsmul (k : ℕ) (c : Honeycomb n R) :
    (k • c).boundary = k • c.boundary := by
  rcases n with _ | m
  · funext s i; exact i.elim0
  · rfl

end Monoid

section Group

variable {n m : ℕ} {R : Type*} [AddCommGroup R]

/-- Each coordinate of a vertex of a honeycomb is minus the sum of the other two. -/
theorem apply_add_one_eq [LE R] (c : Honeycomb n R) (T : UnitTriangle n) (i : Fin 3) :
    c T (i + 1) = -(c T i + c T (i + 2)) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← c.sum_apply T, Fin.sum_univ_three]
  fin_cases i <;> simp <;> abel

/-- The length `U i - D i` of the bounded edge joining `D = down s` and `U = adjacentUp s i`. -/
def edgeLength [LE R] (c : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) : R :=
  c (adjacentUp s i) i - c (.down s) i

theorem edgeLength_def [LE R] (c : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) :
    c.edgeLength s i = c (adjacentUp s i) i - c (.down s) i := (rfl)

/-- Along the bounded edge from `down s` to `adjacentUp s i`, the location moves by the edge length
in the direction `e_i - e_{i+2}`. -/
theorem apply_adjacentUp_eq [LE R] (c : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) :
    c (adjacentUp s i) = c (.down s) + Pi.single i (c.edgeLength s i) -
      Pi.single (i + 2) (c.edgeLength s i) :=
  Pi.eq_add_single_sub_single_of_sum_eq_zero (c.sum_apply _) (c.sum_apply _)
    (c.apply_adjacentUp_add_one s i).symm

variable [Preorder R]

@[simp] theorem edgeLength_zero (s : Vertex m) (i : Fin 3) :
    (0 : Honeycomb (m + 2) R).edgeLength s i = 0 := sub_self 0

variable [IsOrderedAddMonoid R]

theorem edgeLength_nonneg (c : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) :
    0 ≤ c.edgeLength s i :=
  sub_nonneg.mpr (c.apply_le_of_isAdjacent (.down_adjacentUp s i))

@[simp] theorem edgeLength_add (c₁ c₂ : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) :
    (c₁ + c₂).edgeLength s i = c₁.edgeLength s i + c₂.edgeLength s i := by
  simp only [edgeLength_def, coe_add, Pi.add_apply]; abel

@[simp] theorem edgeLength_nsmul (k : ℕ) (c : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) :
    (k • c).edgeLength s i = k • c.edgeLength s i := by
  simp only [edgeLength_def, coe_nsmul, Pi.smul_apply, smul_sub]

/-- Every bounded edge of a honeycomb points in its assigned direction `e_i - e_{i+2}`, with
nonnegative length. -/
theorem exists_apply_eq_add_single_sub_single (c : Honeycomb n R) {D U : UnitTriangle n}
    {i : Fin 3} (h : UnitTriangle.IsAdjacent D U i) :
    ∃ ℓ, 0 ≤ ℓ ∧ c U = c D + Pi.single i ℓ - Pi.single (i + 2) ℓ :=
  (Pi.exists_eq_add_single_sub_single_iff (c.sum_apply _) (c.sum_apply _) i).mpr
    ⟨(c.apply_eq_of_isAdjacent h).symm, c.apply_le_of_isAdjacent h⟩

end Group

end Honeycomb

/-! ### The hive dictionary -/

namespace Hive

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]

/-- The **honeycomb of a hive**: the vertex dual to each unit triangle is the zero-sum triple of
differences of the hive along the edges of that triangle. -/
def toHoneycomb (h : Hive n R) : Honeycomb n R where
  loc := triangleGradient ℤ h
  sum_loc' := sum_triangleGradient ℤ h
  loc_eq_of_isAdjacent' := by
    intro D U i hadj
    cases hadj with
    | down_adjacentUp s i => exact triangleGradient_adjacentUp_add_one ℤ h s i
  loc_le_of_isAdjacent' :=
    (isRhombusConcave_iff_triangleGradient_le ℤ h).mp h.isRhombusConcave

@[simp] theorem coe_toHoneycomb (h : Hive n R) : ⇑h.toHoneycomb = triangleGradient ℤ h := (rfl)

/-- The edge lengths of the honeycomb of a hive are its rhombus slacks. -/
theorem edgeLength_toHoneycomb (h : Hive (m + 2) R) (s : Vertex m) (i : Fin 3) :
    h.toHoneycomb.edgeLength s i =
      rhombusSlack h ((UnitTriangle.down s).vertex (i + 2)) ((adjacentUp s i).vertex i)
        ((UnitTriangle.down s).vertex (i + 1)) ((UnitTriangle.down s).vertex i) := by
  rw [Honeycomb.edgeLength_def, coe_toHoneycomb, triangleGradient_adjacentUp_sub_down_self]

/-- The rays of the honeycomb of a hive carry its clockwise boundary: the constant coordinate of
the ray dual to the `i`-th unit edge of side `s` is the difference of the hive along that edge. -/
@[simp] theorem boundary_toHoneycomb (h : Hive n R) : h.toHoneycomb.boundary = h.boundary := by
  rcases n with _ | m
  · funext s i; exact i.elim0
  · funext s i
    rw [Honeycomb.boundary_apply, coe_toHoneycomb, triangleGradient_up_edgePoint, boundary_def]

@[simp] theorem toHoneycomb_zero : (0 : Hive n R).toHoneycomb = 0 :=
  Honeycomb.ext fun T i => by simp

@[simp] theorem toHoneycomb_add (h₁ h₂ : Hive n R) :
    (h₁ + h₂).toHoneycomb = h₁.toHoneycomb + h₂.toHoneycomb :=
  Honeycomb.ext fun T i => by simp

@[simp] theorem toHoneycomb_nsmul (k : ℕ) (h : Hive n R) :
    (k • h).toHoneycomb = k • h.toHoneycomb :=
  Honeycomb.ext fun T i => by simp

end Hive

/-! #### Integrating a honeycomb -/

namespace Hive

variable {m : ℕ} {R : Type*} [AddCommGroup R]

/-- The `i`-th coordinate of the upward triangle with base `(m - y - z, y, z)`, and `0` off the
lattice. -/
private def upLoc (c : UnitTriangle (m + 1) → Fin 3 → R) (y z : ℕ) (i : Fin 3) : R :=
  if h : y + z ≤ m then c (.up (Vertex.ofYZ m y z h)) i else 0

private theorem upLoc_of_le (c : UnitTriangle (m + 1) → Fin 3 → R) {y z : ℕ} (h : y + z ≤ m)
    (i : Fin 3) : upLoc c y z i = c (.up (Vertex.ofYZ m y z h)) i := by simp [upLoc, h]

/-- Integrate dual vertex locations to a lattice function, along the side `A → B` and then in the
direction `e₂ - e₀`. -/
private def integrate (c : UnitTriangle (m + 1) → Fin 3 → R) (p : Vertex (m + 1)) : R :=
  ∑ k ∈ Finset.range p.y, upLoc c k 0 0 - ∑ l ∈ Finset.range p.z, upLoc c p.y l 2

private theorem integrate_cornerA (c : UnitTriangle (m + 1) → Fin 3 → R) :
    integrate c (Vertex.cornerA (m + 1)) = 0 := by
  simp [integrate]

/-- Integration inverts the triangle gradient on lattice functions, up to the value at `A`. -/
private theorem integrate_triangleGradient (f : Vertex (m + 1) → R) (p : Vertex (m + 1)) :
    integrate (triangleGradient ℤ f) p = f p - f (Vertex.cornerA (m + 1)) := by
  have hp := p.sum_eq
  let g : ℕ → R := fun k => if hk : k ≤ m + 1 then f (Vertex.ofYZ (m + 1) k 0 (by omega)) else 0
  let g' : ℕ → R := fun l =>
    if hl : p.y + l ≤ m + 1 then f (Vertex.ofYZ (m + 1) p.y l hl) else 0
  have hy : ∑ k ∈ Finset.range p.y, upLoc (triangleGradient ℤ f) k 0 0 =
      ∑ k ∈ Finset.range p.y, (g (k + 1) - g k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k + 0 ≤ m := by rw [Finset.mem_range] at hk; omega
    rw [upLoc_of_le _ hk, triangleGradient_up, show (0 : Fin 3) + 1 = 1 from rfl,
      UnitTriangle.vertex_up_ofYZ_one, UnitTriangle.vertex_up_ofYZ_zero]
    simp only [g, show k + 1 ≤ m + 1 by omega, show k ≤ m + 1 by omega, ↓reduceDIte]
  have hz : ∑ l ∈ Finset.range p.z, upLoc (triangleGradient ℤ f) p.y l 2 =
      -∑ l ∈ Finset.range p.z, (g' (l + 1) - g' l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl : p.y + l ≤ m := by rw [Finset.mem_range] at hl; omega
    rw [upLoc_of_le _ hl, triangleGradient_up, show (2 : Fin 3) + 1 = 0 from rfl,
      UnitTriangle.vertex_up_ofYZ_zero, UnitTriangle.vertex_up_ofYZ_two]
    simp only [g', show p.y + (l + 1) ≤ m + 1 by omega, show p.y + l ≤ m + 1 by omega,
      ↓reduceDIte, neg_sub]
  rw [integrate, hy, hz, Finset.sum_range_sub, Finset.sum_range_sub]
  simp only [g, g', show p.y ≤ m + 1 by omega, show 0 ≤ m + 1 by omega,
    show p.y + p.z ≤ m + 1 by omega, show p.y + 0 ≤ m + 1 by omega, ↓reduceDIte,
    Vertex.ofYZ_y_z, Vertex.ofYZ_zero_zero]
  abel

/-- One step in the direction `e₂ - e₀` changes the integral by minus the `2`-nd coordinate. -/
private theorem integrate_ofYZ_succ_right (c : UnitTriangle (m + 1) → Fin 3 → R) {y z : ℕ}
    (h : y + z ≤ m) :
    integrate c (Vertex.ofYZ (m + 1) y (z + 1) (by omega)) -
        integrate c (Vertex.ofYZ (m + 1) y z (by omega)) = -c (.up (Vertex.ofYZ m y z h)) 2 := by
  simp only [integrate, Vertex.ofYZ_y, Vertex.ofYZ_z, Finset.sum_range_succ, upLoc_of_le c h]
  abel

/-- One step in the direction `e₁ - e₀` changes the integral of a honeycomb by the `0`-th
coordinate. -/
private theorem integrate_ofYZ_succ_left [LE R] (c : Honeycomb (m + 1) R) {y z : ℕ}
    (h : y + z ≤ m) :
    integrate c (Vertex.ofYZ (m + 1) (y + 1) z (by omega)) -
        integrate c (Vertex.ofYZ (m + 1) y z (by omega)) = c (.up (Vertex.ofYZ m y z h)) 0 := by
  induction z generalizing y with
  | zero =>
    simp only [integrate, Vertex.ofYZ_y, Vertex.ofYZ_z, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, upLoc_of_le c h]
    abel
  | succ z ih =>
    -- Induct on `z`, crossing the downward triangle `down s` below each step: it meets the
    -- upward triangles `U₀ = up (y, z)`, `U₁ = up (y + 1, z)` and `U₂ = up (y, z + 1)`.
    rcases m with _ | m
    · omega
    have hA₁ := integrate_ofYZ_succ_right c (show (y + 1) + z ≤ m + 1 by omega)
    have hA₀ := integrate_ofYZ_succ_right c (show y + z ≤ m + 1 by omega)
    have hB := ih (y := y) (by omega)
    let s := Vertex.ofYZ m y z (by omega)
    have h₀ : adjacentUp s 0 = .up (Vertex.ofYZ (m + 1) y z (by omega)) := by
      rw [adjacentUp_def, ← UnitTriangle.vertex_up, UnitTriangle.vertex_up_ofYZ_zero]
    have h₁ : adjacentUp s 1 = .up (Vertex.ofYZ (m + 1) (y + 1) z (by omega)) := by
      rw [adjacentUp_def, ← UnitTriangle.vertex_up, UnitTriangle.vertex_up_ofYZ_one]
    have h₂ : adjacentUp s 2 = .up (Vertex.ofYZ (m + 1) y (z + 1) h) := by
      rw [adjacentUp_def, ← UnitTriangle.vertex_up, UnitTriangle.vertex_up_ofYZ_two]
    have e₀ := c.apply_adjacentUp_add_one s 0
    have e₁ := c.apply_adjacentUp_add_one s 1
    have e₂ := c.apply_adjacentUp_add_one s 2
    rw [h₀, show (0 : Fin 3) + 1 = 1 from rfl] at e₀
    rw [h₁, show (1 : Fin 3) + 1 = 2 from rfl] at e₁
    rw [h₂, show (2 : Fin 3) + 1 = 0 from rfl] at e₂
    have hd := c.apply_add_one_eq (.down s) 2
    have hu := c.apply_add_one_eq (.up (Vertex.ofYZ (m + 1) y z (by omega))) 0
    simp only [Fin.reduceAdd] at hd hu
    rw [e₂, hd, ← e₀, ← e₁, hu]
    calc _ = (integrate c (Vertex.ofYZ (m + 1 + 1) (y + 1) (z + 1) (by omega)) -
          integrate c (Vertex.ofYZ (m + 1 + 1) (y + 1) z (by omega))) +
          (integrate c (Vertex.ofYZ (m + 1 + 1) (y + 1) z (by omega)) -
            integrate c (Vertex.ofYZ (m + 1 + 1) y z (by omega))) -
          (integrate c (Vertex.ofYZ (m + 1 + 1) y (z + 1) (by omega)) -
            integrate c (Vertex.ofYZ (m + 1 + 1) y z (by omega))) := by abel
      _ = _ := by rw [hA₁, hB, hA₀]; abel

/-- On upward triangles, the triangle gradient of the integral of a honeycomb is the honeycomb. -/
private theorem triangleGradient_integrate_up [LE R] (c : Honeycomb (m + 1) R) (b : Vertex m)
    (i : Fin 3) : triangleGradient ℤ (integrate c) (.up b) i = c (.up b) i := by
  obtain ⟨y, z, h, rfl⟩ : ∃ y z h, b = Vertex.ofYZ m y z h :=
    ⟨b.y, b.z, by have := b.sum_eq; omega, (Vertex.ofYZ_y_z b).symm⟩
  have hA := integrate_ofYZ_succ_right c h
  have hB := integrate_ofYZ_succ_left c h
  have hs := c.apply_add_one_eq (.up (Vertex.ofYZ m y z h)) 0
  simp only [Fin.reduceAdd] at hs
  rw [triangleGradient_up]
  match i with
  | 0 =>
    rw [show (0 : Fin 3) + 1 = 1 from rfl, UnitTriangle.vertex_up_ofYZ_one,
      UnitTriangle.vertex_up_ofYZ_zero, hB]
  | 1 =>
    rw [show (1 : Fin 3) + 1 = 2 from rfl, UnitTriangle.vertex_up_ofYZ_two,
      UnitTriangle.vertex_up_ofYZ_one, hs]
    calc _ = (integrate c (Vertex.ofYZ (m + 1) y (z + 1) (by omega)) -
          integrate c (Vertex.ofYZ (m + 1) y z (by omega))) -
          (integrate c (Vertex.ofYZ (m + 1) (y + 1) z (by omega)) -
            integrate c (Vertex.ofYZ (m + 1) y z (by omega))) := by abel
      _ = _ := by rw [hA, hB]; abel
  | 2 =>
    rw [show (2 : Fin 3) + 1 = 0 from rfl, UnitTriangle.vertex_up_ofYZ_zero,
      UnitTriangle.vertex_up_ofYZ_two, ← neg_sub, hA, neg_neg]

/-- The triangle gradient of the integral of a honeycomb is the honeycomb. -/
private theorem triangleGradient_integrate [LE R] (c : Honeycomb (m + 1) R) :
    triangleGradient ℤ (integrate c) = ⇑c := by
  ext T i
  cases T with
  | up b => exact triangleGradient_integrate_up c b i
  | down s =>
    -- The `i`-th coordinate of `down s` is the constant coordinate of its edge to
    -- `adjacentUp s (i + 2)`.
    have hi : i + 2 + 1 = i := by fin_cases i <;> rfl
    have e := triangleGradient_adjacentUp_add_one ℤ (integrate c) s (i + 2)
    rw [hi, adjacentUp_def, triangleGradient_integrate_up, ← adjacentUp_def] at e
    have e' := c.apply_adjacentUp_add_one s (i + 2)
    rw [hi] at e'
    rw [← e, e']

end Hive

namespace Honeycomb

variable {n : ℕ} {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]

/-- The **hive of a honeycomb**: the unique normalized hive whose differences along the lattice
edges are the constant coordinates of the dual honeycomb edges and rays. -/
def toHive : {n : ℕ} → Honeycomb n R → Hive n R
  | 0, _ => 0
  | _ + 1, c => ⟨Hive.integrate c, Hive.integrate_cornerA c, fun hr =>
      ((isRhombusConcave_iff_triangleGradient_le ℤ (Hive.integrate c)).mpr (by
        rw [Hive.triangleGradient_integrate c]
        exact fun _ _ _ h => c.apply_le_of_isAdjacent h)).le hr⟩

/-- In positive rank, the hive of a honeycomb is the integral of its dual vertex locations. -/
private theorem coe_toHive_succ {m : ℕ} (c : Honeycomb (m + 1) R) :
    ⇑c.toHive = Hive.integrate ⇑c := rfl

@[simp] theorem toHoneycomb_toHive (c : Honeycomb n R) : c.toHive.toHoneycomb = c := by
  rcases n with _ | m
  · exact ext fun T => isEmptyElim T
  · exact DFunLike.coe_injective (by
      rw [Hive.coe_toHoneycomb, coe_toHive_succ, Hive.triangleGradient_integrate])

end Honeycomb

namespace Hive

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]

@[simp] theorem toHive_toHoneycomb (h : Hive n R) : h.toHoneycomb.toHive = h := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · ext p
    rw [Honeycomb.coe_toHive_succ, coe_toHoneycomb, integrate_triangleGradient, apply_cornerA,
      sub_zero]

/-- **The hive dictionary**: normalized hives and honeycombs of the same rank correspond
additively. -/
def honeycombAddEquiv (n : ℕ) (R : Type*) [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R] :
    Hive n R ≃+ Honeycomb n R where
  toFun := toHoneycomb
  invFun := Honeycomb.toHive
  left_inv := toHive_toHoneycomb
  right_inv := Honeycomb.toHoneycomb_toHive
  map_add' := toHoneycomb_add

@[simp] theorem honeycombAddEquiv_apply (h : Hive n R) :
    honeycombAddEquiv n R h = h.toHoneycomb := (rfl)

@[simp] theorem honeycombAddEquiv_symm_apply (c : Honeycomb n R) :
    (honeycombAddEquiv n R).symm c = c.toHive := (rfl)

theorem toHoneycomb_injective : Function.Injective (toHoneycomb (n := n) (R := R)) :=
  (honeycombAddEquiv n R).injective

end Hive

namespace Honeycomb

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]

theorem toHive_injective : Function.Injective (toHive (n := n) (R := R)) :=
  (Hive.honeycombAddEquiv n R).symm.injective

@[simp] theorem toHive_zero : (0 : Honeycomb n R).toHive = 0 :=
  map_zero (Hive.honeycombAddEquiv n R).symm

@[simp] theorem toHive_add (c₁ c₂ : Honeycomb n R) :
    (c₁ + c₂).toHive = c₁.toHive + c₂.toHive :=
  map_add (Hive.honeycombAddEquiv n R).symm c₁ c₂

@[simp] theorem toHive_nsmul (k : ℕ) (c : Honeycomb n R) : (k • c).toHive = k • c.toHive :=
  map_nsmul (Hive.honeycombAddEquiv n R).symm k c

/-- The triangle gradient of the hive of a honeycomb is the honeycomb. -/
@[simp] theorem triangleGradient_toHive (c : Honeycomb n R) :
    triangleGradient ℤ c.toHive = ⇑c := by
  rw [← Hive.coe_toHoneycomb, toHoneycomb_toHive]

/-- The rhombus slacks of the hive of a honeycomb are its edge lengths. -/
theorem rhombusSlack_toHive (c : Honeycomb (m + 2) R) (s : Vertex m) (i : Fin 3) :
    rhombusSlack c.toHive ((UnitTriangle.down s).vertex (i + 2)) ((adjacentUp s i).vertex i)
        ((UnitTriangle.down s).vertex (i + 1)) ((UnitTriangle.down s).vertex i) =
      c.edgeLength s i := by
  rw [← Hive.edgeLength_toHoneycomb, toHoneycomb_toHive]

/-- The boundary of the hive of a honeycomb lists the constant coordinates of its rays. -/
@[simp] theorem boundary_toHive (c : Honeycomb n R) : c.toHive.boundary = c.boundary := by
  rw [← Hive.boundary_toHoneycomb, toHoneycomb_toHive]

/-- Along each side, the constant coordinates of the rays of a honeycomb decrease weakly. -/
theorem boundary_antitone (c : Honeycomb n R) (s : Fin 3) : Antitone (c.boundary s) := by
  rw [← boundary_toHive]; exact c.toHive.boundary_antitone s

end Honeycomb

namespace Honeycomb

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LE R]

/-- The constant coordinates of all `3n` rays of a honeycomb sum to zero. In positive rank they
are the clockwise boundary differences of the integral of the honeycomb. -/
@[simp] theorem sum_boundary (c : Honeycomb n R) :
    ∑ s : Fin 3, ∑ i : Fin n, c.boundary s i = 0 := by
  rcases n with _ | m
  · simp
  · have h (s : Fin 3) (i : Fin (m + 1)) :
        c.boundary s i = boundaryLinear ℤ (m + 1) R (Hive.integrate c) s i := by
      rw [boundary_apply, ← triangleGradient_up_edgePoint, Hive.triangleGradient_integrate]
    simp only [h]
    exact sum_boundaryLinear _

end Honeycomb

/-! ### Change of coefficients and small ranks -/

namespace Honeycomb

variable {n : ℕ} {R S : Type*} [AddCommMonoid R] [Preorder R] [AddCommMonoid S] [Preorder S]

/-- Push a honeycomb forward along an order-preserving additive monoid homomorphism, such as
`ℤ → ℚ → ℝ`. -/
def map (φ : R →+o S) (c : Honeycomb n R) : Honeycomb n S where
  loc T i := φ (c T i)
  sum_loc' T := by rw [← map_sum, c.sum_apply, _root_.map_zero]
  loc_eq_of_isAdjacent' _ _ _ h := by rw [c.apply_eq_of_isAdjacent h]
  loc_le_of_isAdjacent' _ _ _ h := φ.monotone' (c.apply_le_of_isAdjacent h)

@[simp] theorem map_apply (φ : R →+o S) (c : Honeycomb n R) (T : UnitTriangle n) (i : Fin 3) :
    c.map φ T i = φ (c T i) := (rfl)

@[simp] theorem map_id (c : Honeycomb n R) : c.map (OrderAddMonoidHom.id R) = c := (rfl)

@[simp] theorem map_map {T : Type*} [AddCommMonoid T] [Preorder T] (ψ : S →+o T) (φ : R →+o S)
    (c : Honeycomb n R) : (c.map φ).map ψ = c.map (ψ.comp φ) := (rfl)

/-- Pushing a honeycomb forward pushes forward the constant coordinates of its rays. -/
@[simp] theorem boundary_map (φ : R →+o S) (c : Honeycomb n R) :
    (c.map φ).boundary = fun s i => φ (c.boundary s i) := by
  rcases n with _ | m
  · funext s i; exact i.elim0
  · rfl

@[simp] theorem map_zero (φ : R →+o S) : (0 : Honeycomb n R).map φ = 0 :=
  ext fun _ _ => by simp

section OrderedAdd

variable [IsOrderedAddMonoid R] [IsOrderedAddMonoid S]

@[simp] theorem map_add (φ : R →+o S) (c₁ c₂ : Honeycomb n R) :
    (c₁ + c₂).map φ = c₁.map φ + c₂.map φ :=
  ext fun _ _ => by simp

@[simp] theorem map_nsmul (φ : R →+o S) (k : ℕ) (c : Honeycomb n R) :
    (k • c).map φ = k • c.map φ :=
  ext fun _ _ => by simp

end OrderedAdd

end Honeycomb

section Map

variable {n m : ℕ} {R S : Type*} [AddCommGroup R] [Preorder R] [AddCommGroup S] [Preorder S]

/-- Pushing a honeycomb forward pushes forward the lengths of its bounded edges. -/
@[simp] theorem Honeycomb.edgeLength_map (φ : R →+o S) (c : Honeycomb (m + 2) R) (s : Vertex m)
    (i : Fin 3) : (c.map φ).edgeLength s i = φ (c.edgeLength s i) := by
  simp [Honeycomb.edgeLength_def, _root_.map_sub]

variable [IsOrderedAddMonoid R] [IsOrderedAddMonoid S]

/-- The honeycomb of a pushforward hive is the pushforward of its honeycomb. -/
@[simp] theorem Hive.toHoneycomb_map (φ : R →+o S) (h : Hive n R) :
    (h.map φ).toHoneycomb = h.toHoneycomb.map φ :=
  Honeycomb.ext fun T i => triangleGradient_map ℤ φ h T i

/-- The hive of a pushforward honeycomb is the pushforward of its hive. -/
@[simp] theorem Honeycomb.toHive_map (φ : R →+o S) (c : Honeycomb n R) :
    (c.map φ).toHive = c.toHive.map φ :=
  Hive.toHoneycomb_injective (by rw [Hive.toHoneycomb_map, toHoneycomb_toHive, toHoneycomb_toHive])

end Map

namespace Honeycomb

variable {R : Type*} [AddCommMonoid R] [LE R]

/-- In rank `1` the honeycomb graph is a single vertex with three rays, so a honeycomb is any point
of the plane `u + v + w = 0`. -/
def equivOne : Honeycomb 1 R ≃ {v : Fin 3 → R // ∑ i, v i = 0} where
  toFun c := ⟨c default, c.sum_apply _⟩
  invFun v :=
    ⟨fun _ => v.val, fun _ => v.property, fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  left_inv c := ext fun T i => by rw [Subsingleton.elim T default]; rfl
  right_inv _ := rfl

@[simp] theorem coe_equivOne_apply (c : Honeycomb 1 R) : (equivOne c : Fin 3 → R) = c default :=
  (rfl)

@[simp] theorem equivOne_symm_apply (v : {v : Fin 3 → R // ∑ i, v i = 0}) (T : UnitTriangle 1) :
    equivOne.symm v T = v.val := (rfl)

end Honeycomb

/-- The rank-`2` hive `TauCeti.Hive.exampleTwo`, with rhombus slacks `1, 0, 1`, is the honeycomb
whose three bounded edges have lengths `1, 0, 1`; the edge of length `0` makes this honeycomb
degenerate. -/
theorem Hive.edgeLength_toHoneycomb_exampleTwo :
    exampleTwo.toHoneycomb.edgeLength (Vertex.cornerA 0) = ![1, 0, 1] := by
  funext i
  rw [edgeLength_toHoneycomb]
  fin_cases i <;> simp [rhombusSlack_def, adjacentUp_def]

end TauCeti
