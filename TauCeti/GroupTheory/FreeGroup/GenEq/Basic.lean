/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.EqIneqSystem.Basic
public import TauCeti.GroupTheory.FreeGroup.Reduce
public import TauCeti.GroupTheory.FreeGroup.Substitution
public import TauCeti.GroupTheory.GroupAlgGeom.CoordGroup

/-!
# Generalised equations over a free group

A *combinatorial generalised equation* `Ω` with constants from `A^{±1}` (Makanin; in the form of
Kharlampovich–Myasnikov, Definition 8) is the following finite data. There are `ρ + 1` boundaries
`0, …, ρ` and `ρ` items `h₀, …, h_{ρ-1}`, item `hₖ` lying between boundaries `k` and `k + 1`.
A variable base `μ` spans the items between its boundaries `α(μ) < β(μ)`, carries a sign `ε(μ)`
and a dual base `Δ(μ)` with `Δ(Δ(μ)) = μ`. A constant base occupies a single item and carries a
letter of `A^{±1}`. A boundary connection `(p, μ, q)` relates a boundary `p` strictly inside `μ`
to a boundary `q` strictly inside `Δ(μ)`; with it, `(q, Δ(μ), p)` is also a boundary connection.

In the source `Δ` has no fixed point, so that there are `2N` variable bases. `TauCeti.GenEq` only
asks for an involution and allows a base with `Δ(μ) = μ`. Where a base and its dual have to be
distinct, this is a hypothesis: `TauCeti.GenEq.cutBase` takes a proof of `μ ≠ Δ(μ)`, and
`TauCeti.GenEq.IsEliminable` contains this condition.

Writing `h[i, j] = hᵢ ⋯ h_{j-1}`, the data define three kinds of equations in the items:

* basic equations `h[α(μ), β(μ)] ^ ε(μ) = h[α(Δμ), β(Δμ)] ^ ε(Δμ)`;
* coefficient equations `hₖ = a` for a constant base on item `k` labelled `a`;
* boundary equations `h[α(μ), p] = h[α(Δμ), q]` when `ε(μ) = ε(Δμ)`, and
  `h[α(μ), p] = h[q, β(Δμ)]⁻¹` otherwise.

Each side is a word in the items and the letters of `A`, an element of
`List ((Fin ρ ⊕ A) × Bool)`. Reading the equations in the free group gives the system `Ω*` over
`F(A)` in the items (`TauCeti.GenEq.toSystem`); its coordinate group `F_{R(Ω)}` is the coordinate
group of algebraic geometry over groups (`TauCeti.GenEq.coordGroup`). Solutions of `Ω` by nonempty
reduced words with graphical equality, and their relation to `Ω*` and `F_{R(Ω)}`, are developed in
`TauCeti.GroupTheory.FreeGroup.GenEq.Solution`.

A generalised equation is *formally consistent* (Definition 10) when five combinatorial
conditions hold; formal consistency is decidable (Lemma 12(2)).

Generalised equations are the objects on which Makanin's process acts: a system of equations and
inequations over `F(A)` is equivalent to a finite family of generalised equations, and the
elementary transformations of the process act on generalised equations.

## Main definitions

* `TauCeti.GenEq A`: combinatorial generalised equations with constants from `A^{±1}`.
* `TauCeti.GenEq.equations`: the basic, coefficient and boundary equations, as pairs of words.
* `TauCeti.GenEq.toSystem`: the system `Ω*` of group equations over `F(A)` in the items.
* `TauCeti.GenEq.coordGroup`: the coordinate group `F_{R(Ω)}` of `Ω*` over `F(A)`.
* `TauCeti.GenEq.IsFormallyConsistent`: the conditions of Definition 10, with a `Decidable`
  instance.
* `TauCeti.GenEq.ofBases`: the generalised equation without boundary connections whose variable
  bases are indexed by a finite type with an involution.
* `TauCeti.GenEq.empty`: the generalised equation with no items and no bases.

## Main results

* `TauCeti.GenEq.mem_V_toSystem_iff`: the points of `Ω*` are the group solutions of the
  equations of `Ω`.
* `TauCeti.GenEq.substituteVars_eq_of_mem_V`: for a point of `Ω*`, the two sides of an equation
  are equal as words as soon as both are reduced as written.
* `TauCeti.GenEq.forall_mem_equations_isReduced_iff`: a tuple of reduced words makes both sides of
  every equation reduced as written if and only if it makes the word of every variable base reduced
  as written.
* `TauCeti.GenEq.lift_mk_boundaryEquation_dual_iff`: under a group assignment satisfying the basic
  equation of `μ`, the boundary equation of `(q, Δ(μ), p)` holds iff that of `(p, μ, q)` holds.

## References

* O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
  (2005), §4.1, Definitions 8 and 10, Remark 4 and Lemma 12(2).
* G. S. Makanin, *Equations in a free group*, Izv. Akad. Nauk SSSR Ser. Mat. 46 (1982).
-/

public section

namespace TauCeti

open Monoid.Coprod GroupAlgGeom
open FreeGroup (substituteVars substituteVars_append substituteVars_invRev mk_substituteVars)

/-- A combinatorial generalised equation with constants from `A^{±1}` (Kharlampovich–Myasnikov,
Definition 8): `numItems` items between the boundaries `0, …, numItems`, `numBases` variable bases
with end-points, signs and duals, a finite set of constant bases (an item together with a letter
of `A^{±1}`), and a finite set of boundary connections `(p, μ, q)`, closed under passing to the
dual connection `(q, Δμ, p)` as in the source.

This is wider than the cited definition: there the involution `Δ` has no fixed point, and here a
self-dual base `Δ(μ) = μ` is allowed. Results that need `μ ≠ Δ(μ)` assume it. -/
structure GenEq (A : Type*) where
  /-- The number `ρ` of items. Item `k` lies between the boundaries `k` and `k + 1`. -/
  numItems : ℕ
  /-- The number of variable bases. -/
  numBases : ℕ
  /-- The initial boundary `α(μ)` of a variable base. -/
  left : Fin numBases → Fin (numItems + 1)
  /-- The terminal boundary `β(μ)` of a variable base. -/
  right : Fin numBases → Fin (numItems + 1)
  /-- A variable base spans at least one item. -/
  left_lt_right : ∀ μ, left μ < right μ
  /-- The sign `ε(μ)` of a variable base; `true` stands for `+1` and `false` for `-1`. -/
  sign : Fin numBases → Bool
  /-- The dual `Δ(μ)` of a variable base. -/
  dual : Fin numBases → Fin numBases
  /-- Duality of bases is an involution. Fixed points are not excluded, unlike in the source. -/
  dual_involutive : Function.Involutive dual
  /-- The constant bases: a constant base occupies one item and is labelled by a letter of
  `A^{±1}`. -/
  constBases : Finset (Fin numItems × (A × Bool))
  /-- The boundary connections `(p, μ, q)`. -/
  connections : Finset (Fin (numItems + 1) × Fin numBases × Fin (numItems + 1))
  /-- A boundary connection `(p, μ, q)` joins a boundary `p` strictly inside `μ` to a boundary
  `q` strictly inside `Δ(μ)`. -/
  bounds_of_mem_connections : ∀ c ∈ connections,
    left c.2.1 < c.1 ∧ c.1 < right c.2.1 ∧ left (dual c.2.1) < c.2.2 ∧ c.2.2 < right (dual c.2.1)
  /-- With `(p, μ, q)`, the dual connection `(q, Δ(μ), p)` is a boundary connection. -/
  dual_mem_connections : ∀ c ∈ connections, (c.2.2, dual c.2.1, c.1) ∈ connections

namespace GenEq

variable {A : Type*} (Ω : GenEq A)

/-! ### The equations of a generalised equation -/

/-- The word `h[i, j] ^ ±1` in the items: the items `hᵢ, …, h_{j-1}` in order when `s = true`,
and its formal inverse when `s = false`. -/
def segment (i j : ℕ) (s : Bool) : List ((Fin Ω.numItems ⊕ A) × Bool) :=
  let w := (((List.finRange Ω.numItems).take j).drop i).map fun k => (Sum.inl k, true)
  if s then w else FreeGroup.invRev w

/-- The word `h[i, j]` lists the items `hᵢ, …, h_{j-1}` in order. -/
theorem segment_true (i j : ℕ) : Ω.segment i j true =
    (((List.finRange Ω.numItems).take j).drop i).map fun k => (Sum.inl k, true) := by
  simp [segment]

/-- The word `h[i, j] ^ -1` is the formal inverse of `h[i, j]`. -/
theorem segment_false (i j : ℕ) : Ω.segment i j false = FreeGroup.invRev (Ω.segment i j true) := by
  simp [segment]

/-- The letters of `h[i, j]` are the items `hₖ` with `i ≤ k < j`, each with exponent `1`. -/
theorem mem_segment_true_iff {i j : ℕ} {p : (Fin Ω.numItems ⊕ A) × Bool} :
    p ∈ Ω.segment i j true ↔
      ∃ k : Fin Ω.numItems, (i ≤ k ∧ (k : ℕ) < j) ∧ (Sum.inl k, true) = p := by
  have hmem (k : Fin Ω.numItems) :
      k ∈ ((List.finRange Ω.numItems).take j).drop i ↔ i ≤ k ∧ (k : ℕ) < j := by
    simp only [List.mem_iff_getElem, List.getElem_drop, List.getElem_take, List.getElem_finRange,
      List.length_drop, List.length_take, List.length_finRange, Fin.ext_iff, Fin.val_cast]
    exact ⟨by grind, fun h => ⟨k - i, by grind⟩⟩
  simp only [segment_true, List.mem_map, hmem]

/-- A homomorphism out of the free group on the items and constants evaluates `h[i, j] ^ ±1` as
its value on `h[i, j]`, or the inverse of that value. -/
theorem lift_mk_segment {H : Type*} [Group H] (f : Fin Ω.numItems ⊕ A → H) (i j : ℕ) (s : Bool) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment i j s)) =
      cond s (FreeGroup.lift f (FreeGroup.mk (Ω.segment i j true)))
        (FreeGroup.lift f (FreeGroup.mk (Ω.segment i j true)))⁻¹ := by
  cases s
  · rw [segment_false, ← FreeGroup.inv_mk, map_inv]
    rfl
  · rfl

/-- A homomorphism out of the free group on the items and constants evaluates `h[i, j] ^ -1` as
the inverse of its value on `h[i, j]`. -/
theorem lift_mk_segment_false {H : Type*} [Group H] (f : Fin Ω.numItems ⊕ A → H) (i j : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment i j false)) =
      (FreeGroup.lift f (FreeGroup.mk (Ω.segment i j true)))⁻¹ := Ω.lift_mk_segment f i j false

/-- The word `h[i, j] ^ ±1` has one letter for each item between the boundaries `i` and `j`. -/
@[simp]
theorem length_segment (i j : ℕ) (s : Bool) :
    (Ω.segment i j s).length = min j Ω.numItems - i := by
  cases s <;> simp [segment, FreeGroup.invRev_length]

/-- The word `h[i, j] ^ ±1` is empty for `j ≤ i`. -/
theorem segment_eq_nil_of_le {i j : ℕ} (h : j ≤ i) (s : Bool) : Ω.segment i j s = [] :=
  List.eq_nil_of_length_eq_zero (by simp; omega)

/-- The word of a single item: `h[k, k + 1] ^ ±1 = hₖ ^ ±1`. -/
@[simp]
theorem segment_succ (k : Fin Ω.numItems) (s : Bool) :
    Ω.segment k (k + 1) s = [(Sum.inl k, s)] := by
  have h : Ω.segment k (k + 1) true = [(Sum.inl k, true)] := by
    apply List.ext_getElem <;> simp [segment]; grind
  cases s
  · simp [segment_false, h, FreeGroup.invRev]
  · exact h

/-- Concatenation of segments: `h[i, j] h[j, k] = h[i, k]` for `i ≤ j ≤ k`. -/
theorem segment_append {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    Ω.segment i j true ++ Ω.segment j k true = Ω.segment i k true := by
  simp only [segment_true, ← List.map_append]
  congr 1
  rcases le_or_gt i Ω.numItems with hi | hi
  · set M := (List.finRange Ω.numItems).take k
    have hM : (List.finRange Ω.numItems).take j = M.take j := by
      simp [M, List.take_take, min_eq_left hjk]
    rw [hM]
    conv_rhs => rw [← List.take_append_drop j M]
    rw [List.drop_append_of_le_length (by rw [← hM]; simp [hij, hi])]
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega),
      List.drop_eq_nil_of_le (by simp; omega), List.append_nil]

/-- An empty segment `h[i, j] ^ ±1` with `j ≤ i` evaluates to `1` in every group. -/
theorem lift_mk_segment_eq_one {H : Type*} [Group H] (f : Fin Ω.numItems ⊕ A → H) {i j : ℕ}
    (h : j ≤ i) (s : Bool) : FreeGroup.lift f (FreeGroup.mk (Ω.segment i j s)) = 1 := by
  rw [Ω.segment_eq_nil_of_le h, ← FreeGroup.one_eq_mk, map_one]

/-- Evaluation of `h[i, k]` in a group factors as `h[i, j] * h[j, k]` for `i ≤ j ≤ k`. -/
theorem lift_mk_segment_eq_mul {H : Type*} [Group H] (f : Fin Ω.numItems ⊕ A → H) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment i k true)) =
      FreeGroup.lift f (FreeGroup.mk (Ω.segment i j true)) *
        FreeGroup.lift f (FreeGroup.mk (Ω.segment j k true)) := by
  rw [← Ω.segment_append hij hjk, ← FreeGroup.mul_mk, map_mul]

/-- Evaluation of the one-item segment `h[i, i + 1]` in a group, for a natural number `i`. -/
theorem lift_mk_segment_add_one {H : Type*} [Group H] (f : Fin Ω.numItems ⊕ A → H) {i : ℕ}
    (hi : i < Ω.numItems) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment i (i + 1) true)) = f (.inl ⟨i, hi⟩) := by
  simpa using congrArg (fun w => FreeGroup.lift f (FreeGroup.mk w)) (Ω.segment_succ ⟨i, hi⟩ true)

/-- Evaluation of the two-item segment `h[i, i + 2]` in a group, for a natural number `i`. -/
theorem lift_mk_segment_add_two {H : Type*} [Group H] (f : Fin Ω.numItems ⊕ A → H) {i : ℕ}
    (hi : i + 1 < Ω.numItems) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment i (i + 2) true)) =
      f (.inl ⟨i, by omega⟩) * f (.inl ⟨i + 1, hi⟩) := by
  rw [Ω.lift_mk_segment_eq_mul f (Nat.le_succ i) (Nat.le_succ (i + 1)),
    Ω.lift_mk_segment_add_one, Ω.lift_mk_segment_add_one]

/-- The word `h[i, j]` is a prefix of `h[i, k]` for `j ≤ k`. -/
theorem segment_prefix_segment {i j k : ℕ} (hjk : j ≤ k) :
    Ω.segment i j true <+: Ω.segment i k true := by
  simp only [segment_true]
  exact ((List.take_prefix_take_left hjk).drop i).map _

/-- The word `h[j, k]` is a suffix of `h[i, k]` for `i ≤ j`. -/
theorem segment_suffix_segment {i j k : ℕ} (hij : i ≤ j) :
    Ω.segment j k true <:+ Ω.segment i k true := by
  simp only [segment_true]
  exact (List.drop_suffix_drop_left _ hij).map _

/-- The word `h[i, j]⁻¹` is the inverse of `h[i, j]` in `F(A)[h]`. -/
theorem toGX_segment_false (i j : ℕ) :
    EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment i j false)) =
      (EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment i j true)))⁻¹ := by
  rw [segment_false, ← FreeGroup.inv_mk, map_inv]

/-- The word `h[i, j] ^ ±1` avoids the items outside the section `[i, j]`. -/
theorem toGX_segment_mem_avoiding {i j : ℕ} (s : Bool) {k : Fin Ω.numItems}
    (hk : (k : ℕ) < i ∨ j ≤ k) :
    EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment i j s)) ∈ GX.avoiding k := by
  have htrue :
      EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment i j true)) ∈ GX.avoiding k := by
    refine EqIneqSystem.toGX_mk_mem_avoiding fun p hp => ?_
    obtain ⟨k', hk', rfl⟩ := Ω.mem_segment_true_iff.1 hp
    simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega
  cases s
  · rw [toGX_segment_false]
    exact inv_mem htrue
  · exact htrue

/-- `h[l, r] = h[l, k] hₖ h[k + 1, r]` in `F(A)[h]` for `l ≤ k < r ≤ ρ`. -/
theorem toGX_segment_eq_mul {l k r : ℕ} (hlk : l ≤ k) (hkr : k < r) (hr : r ≤ Ω.numItems) :
    EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment l r true)) =
      EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment l k true)) *
        inr (FreeGroup.of ⟨k, by omega⟩) *
          EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment (k + 1) r true)) := by
  have hseg : Ω.segment l r true = Ω.segment l k true ++ [(Sum.inl ⟨k, by omega⟩, true)] ++
      Ω.segment (k + 1) r true := by
    rw [← Ω.segment_succ ⟨k, by omega⟩, Ω.segment_append hlk (by simp),
      Ω.segment_append (by simp; omega) (by simp; omega)]
  rw [hseg, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul]
  simp [EqIneqSystem.toGX_eq_lift, FreeGroup.lift_mk]

/-- `h[l, r] = h[l, p] (h_p h_{p+1}) h[p + 2, r]` in `F(A)[h]` for `l ≤ p` and `p + 2 ≤ r ≤ ρ`. -/
theorem toGX_segment_eq_mul_pair {l p r : ℕ} (hlp : l ≤ p) (hpr : p + 2 ≤ r)
    (hr : r ≤ Ω.numItems) :
    EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment l r true)) =
      EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment l p true)) *
        (inr (FreeGroup.of ⟨p, by omega⟩) * inr (FreeGroup.of ⟨p + 1, by omega⟩)) *
          EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.segment (p + 2) r true)) := by
  have hnil : Ω.segment (p + 1) (p + 1) true = [] := List.eq_nil_of_length_eq_zero (by simp)
  rw [Ω.toGX_segment_eq_mul hlp (by omega) hr,
    Ω.toGX_segment_eq_mul (l := p + 1) (k := p + 1) le_rfl (by omega) hr, hnil]
  simp [← FreeGroup.one_eq_mk, mul_assoc]

/-- The letters of `A` used by a word `h[i, j] ^ ±1` after substitution of words for the items
are the letters used by the words of the items between the boundaries `i` and `j`. -/
theorem exists_mem_substituteVars_segment_iff (u : Fin Ω.numItems → List (A × Bool))
    {i j : ℕ} {s : Bool} {a : A} :
    (∃ l ∈ substituteVars u (Ω.segment i j s), l.1 = a) ↔
      ∃ k : Fin Ω.numItems, i ≤ k ∧ (k : ℕ) < j ∧ ∃ l ∈ u k, l.1 = a := by
  have htrue : (∃ l ∈ substituteVars u (Ω.segment i j true), l.1 = a) ↔
      ∃ k : Fin Ω.numItems, i ≤ k ∧ (k : ℕ) < j ∧ ∃ l ∈ u k, l.1 = a := by
    simp only [substituteVars, List.mem_flatMap, mem_segment_true_iff, exists_exists_and_eq_and,
      FreeGroup.substituteLetter_true, Sum.elim_inl]
    grind
  cases s
  · rw [← htrue, segment_false, substituteVars_invRev]
    simp [FreeGroup.invRev, or_comm]
  · exact htrue

/-- After substituting words for the items, `h[i, j] ^ ±1` is reduced exactly when `h[i, j]` is,
since a formal inverse is reduced exactly when the word is. -/
theorem isReduced_substituteVars_segment_iff (U : Fin Ω.numItems → List (A × Bool)) (i j : ℕ)
    (s : Bool) : FreeGroup.IsReduced (substituteVars U (Ω.segment i j s)) ↔
      FreeGroup.IsReduced (substituteVars U (Ω.segment i j true)) := by
  cases s
  · rw [segment_false, substituteVars_invRev, FreeGroup.isReduced_invRev]
  · rfl

/-- After substituting words for the items, a subword `h[i', j']` of `h[i, j]`, for `i ≤ i'` and
`j' ≤ j`, is reduced as written if `h[i, j]` is. -/
theorem isReduced_substituteVars_segment_of_le_of_le {w : Fin Ω.numItems → List (A × Bool)}
    {i j i' j' : ℕ} (h : FreeGroup.IsReduced (substituteVars w (Ω.segment i j true)))
    (hi : i ≤ i') (hj : j' ≤ j) :
    FreeGroup.IsReduced (substituteVars w (Ω.segment i' j' true)) := by
  obtain ⟨t, ht⟩ := Ω.segment_prefix_segment (i := i') hj
  obtain ⟨t', ht'⟩ := Ω.segment_suffix_segment (k := j) hi
  rw [← ht', ← ht, substituteVars_append, substituteVars_append] at h
  exact h.infix ⟨substituteVars w t', substituteVars w t, List.append_assoc _ _ _⟩

/-- If two substituted segments `u[a, b] ^ ±1` and `u[c, d] ^ ±1` (with the same sign `s`) are
reduced and `u[c, b] ^ ±1` is nonempty, then `u[a, d] ^ ±1` is reduced. -/
theorem isReduced_substituteVars_segment_of_overlap {u : Fin Ω.numItems → List (A × Bool)}
    {a b c d : ℕ} {s : Bool}
    (h₁ : FreeGroup.IsReduced (substituteVars u (Ω.segment a b s)))
    (h₂ : FreeGroup.IsReduced (substituteVars u (Ω.segment c d s)))
    (hne : substituteVars u (Ω.segment c b s) ≠ []) :
    FreeGroup.IsReduced (substituteVars u (Ω.segment a d s)) := by
  rw [isReduced_substituteVars_segment_iff] at h₁ h₂ ⊢
  have hne' : substituteVars u (Ω.segment c b true) ≠ [] := by
    cases s
    · rw [segment_false, substituteVars_invRev] at hne
      exact fun h => hne (by rw [h, FreeGroup.invRev_empty])
    · exact hne
  rcases le_or_gt c a with hca | hac
  · exact h₂.infix ((Ω.segment_suffix_segment hca).flatMap _).isInfix
  rcases le_or_gt d b with hdb | hbd
  · exact h₁.infix ((Ω.segment_prefix_segment hdb).flatMap _).isInfix
  have hseg (x y : ℕ) : Ω.segment x y true = Ω.segment x (min y Ω.numItems) true := by
    have hlen : (List.finRange Ω.numItems).take Ω.numItems = List.finRange Ω.numItems :=
      List.take_of_length_le (by simp)
    simp only [segment_true, ← List.take_take, hlen]
  set b' := min b Ω.numItems
  set d' := min d Ω.numItems
  have hcb' : c < b' := by
    by_contra h
    apply hne'
    have hnil : Ω.segment c b true = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_segment]; omega)
    rw [hnil, FreeGroup.substituteVars_nil]
  have hb'd' : b' ≤ d' := min_le_min_right _ hbd.le
  rw [hseg a b, ← Ω.segment_append hac.le hcb'.le, substituteVars_append] at h₁
  rw [hseg c d, ← Ω.segment_append hcb'.le hb'd', substituteVars_append] at h₂
  rw [hseg c b] at hne'
  rw [hseg a d, ← Ω.segment_append (hac.le.trans hcb'.le) hb'd',
    ← Ω.segment_append hac.le hcb'.le,
    substituteVars_append, substituteVars_append]
  exact h₁.append_overlap h₂ hne'

/-- The basic equation `h[α(μ), β(μ)] ^ ε(μ) = h[α(Δμ), β(Δμ)] ^ ε(Δμ)` of a variable base. -/
def basicEquation (μ : Fin Ω.numBases) :
    List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool) :=
  (Ω.segment (Ω.left μ) (Ω.right μ) (Ω.sign μ),
    Ω.segment (Ω.left (Ω.dual μ)) (Ω.right (Ω.dual μ)) (Ω.sign (Ω.dual μ)))

/-- The coefficient equation `hₖ = a` of a constant base on item `k` labelled `a`. -/
def coeffEquation (b : Fin Ω.numItems × (A × Bool)) :
    List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool) :=
  ([(Sum.inl b.1, true)], [(Sum.inr b.2.1, b.2.2)])

/-- The boundary equation of a boundary connection `(p, μ, q)`: `h[α(μ), p] = h[α(Δμ), q]` when
`ε(μ) = ε(Δμ)`, and `h[α(μ), p] = h[q, β(Δμ)]⁻¹` otherwise. -/
def boundaryEquation (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool) :=
  if Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1) then
    (Ω.segment (Ω.left c.2.1) c.1 true, Ω.segment (Ω.left (Ω.dual c.2.1)) c.2.2 true)
  else
    (Ω.segment (Ω.left c.2.1) c.1 true, Ω.segment c.2.2 (Ω.right (Ω.dual c.2.1)) false)

/-- The left side of the basic equation of `μ` is `h[α(μ), β(μ)] ^ ε(μ)`. -/
@[simp]
theorem basicEquation_fst (μ : Fin Ω.numBases) :
    (Ω.basicEquation μ).1 = Ω.segment (Ω.left μ) (Ω.right μ) (Ω.sign μ) := (rfl)

/-- The right side of the basic equation of `μ` is `h[α(Δμ), β(Δμ)] ^ ε(Δμ)`. -/
@[simp]
theorem basicEquation_snd (μ : Fin Ω.numBases) :
    (Ω.basicEquation μ).2 =
      Ω.segment (Ω.left (Ω.dual μ)) (Ω.right (Ω.dual μ)) (Ω.sign (Ω.dual μ)) := (rfl)

/-- The basic equation of `Δ(μ)` is the basic equation of `μ` with its sides exchanged. -/
theorem basicEquation_dual (μ : Fin Ω.numBases) :
    Ω.basicEquation (Ω.dual μ) = (Ω.basicEquation μ).swap :=
  Prod.ext (by simp) (by simp [Ω.dual_involutive μ])

/-- The basic equations of `μ` and `Δ(μ)` have the same two sides, exchanged: as relators, each is
the inverse of the other. -/
theorem mk_basicEquation_dual (μ : Fin Ω.numBases) :
    FreeGroup.mk (Ω.basicEquation (Ω.dual μ)).1 * (FreeGroup.mk (Ω.basicEquation (Ω.dual μ)).2)⁻¹ =
      (FreeGroup.mk (Ω.basicEquation μ).1 * (FreeGroup.mk (Ω.basicEquation μ).2)⁻¹)⁻¹ := by
  rw [basicEquation_dual, Prod.fst_swap, Prod.snd_swap, mul_inv_rev, inv_inv]

/-- The left side of the coefficient equation of a constant base on item `k` is `hₖ`. -/
@[simp]
theorem coeffEquation_fst (b : Fin Ω.numItems × (A × Bool)) :
    (Ω.coeffEquation b).1 = [(Sum.inl b.1, true)] := (rfl)

/-- The right side of the coefficient equation of a constant base is its letter. -/
@[simp]
theorem coeffEquation_snd (b : Fin Ω.numItems × (A × Bool)) :
    (Ω.coeffEquation b).2 = [(Sum.inr b.2.1, b.2.2)] := (rfl)

/-- The left side of the boundary equation of a connection `(p, μ, q)` is `h[α(μ), p]`. -/
@[simp]
theorem boundaryEquation_fst (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    (Ω.boundaryEquation c).1 = Ω.segment (Ω.left c.2.1) c.1 true := by
  unfold boundaryEquation
  split_ifs <;> rfl

/-- When `ε(μ) = ε(Δμ)`, the right side of the boundary equation of a connection `(p, μ, q)` is
`h[α(Δμ), q]`. -/
theorem boundaryEquation_snd_of_sign_eq
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)}
    (h : Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1)) :
    (Ω.boundaryEquation c).2 = Ω.segment (Ω.left (Ω.dual c.2.1)) c.2.2 true := by
  simp only [boundaryEquation, h, ite_true]

/-- When `ε(μ) ≠ ε(Δμ)`, the right side of the boundary equation of a connection `(p, μ, q)` is
`h[q, β(Δμ)]⁻¹`. -/
theorem boundaryEquation_snd_of_sign_ne
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)}
    (h : Ω.sign c.2.1 ≠ Ω.sign (Ω.dual c.2.1)) :
    (Ω.boundaryEquation c).2 = Ω.segment c.2.2 (Ω.right (Ω.dual c.2.1)) false := by
  simp only [boundaryEquation, h, ite_false]

/-- The equations of a generalised equation: its basic, coefficient and boundary equations, each
recorded as the pair of its two sides. -/
def equations : Set (List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool)) :=
  Set.range Ω.basicEquation ∪ Ω.coeffEquation '' Ω.constBases ∪
    Ω.boundaryEquation '' Ω.connections

/-- The basic equation of a variable base is an equation of `Ω`. -/
theorem basicEquation_mem_equations (μ : Fin Ω.numBases) : Ω.basicEquation μ ∈ Ω.equations :=
  Or.inl (Or.inl ⟨μ, rfl⟩)

/-- The coefficient equation of a constant base is an equation of `Ω`. -/
theorem coeffEquation_mem_equations {b : Fin Ω.numItems × (A × Bool)} (hb : b ∈ Ω.constBases) :
    Ω.coeffEquation b ∈ Ω.equations := Or.inl (Or.inr ⟨b, hb, rfl⟩)

/-- The boundary equation of a boundary connection is an equation of `Ω`. -/
theorem boundaryEquation_mem_equations
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)}
    (hc : c ∈ Ω.connections) : Ω.boundaryEquation c ∈ Ω.equations := Or.inr ⟨c, hc, rfl⟩

/-- The equations of `Ω` are its basic, coefficient and boundary equations. -/
theorem mem_equations_iff
    {e : List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool)} :
    e ∈ Ω.equations ↔ (∃ μ, Ω.basicEquation μ = e) ∨
      (∃ b ∈ Ω.constBases, Ω.coeffEquation b = e) ∨
      (∃ c ∈ Ω.connections, Ω.boundaryEquation c = e) := by
  simp only [equations, Set.mem_union, Set.mem_range, Set.mem_image, Finset.mem_coe, or_assoc]

/-- A property holds for all equations of `Ω` exactly when it holds for its basic, coefficient
and boundary equations. -/
theorem forall_mem_equations
    {P : List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool) → Prop} :
    (∀ e ∈ Ω.equations, P e) ↔ (∀ μ, P (Ω.basicEquation μ)) ∧
      (∀ b ∈ Ω.constBases, P (Ω.coeffEquation b)) ∧
      (∀ c ∈ Ω.connections, P (Ω.boundaryEquation c)) := by
  refine ⟨fun h => ⟨fun μ => h _ (Ω.basicEquation_mem_equations μ),
    fun b hb => h _ (Ω.coeffEquation_mem_equations hb),
    fun c hc => h _ (Ω.boundaryEquation_mem_equations hc)⟩, ?_⟩
  rintro ⟨h₁, h₂, h₃⟩ e ((⟨μ, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨c, hc, rfl⟩)
  exacts [h₁ μ, h₂ b hb, h₃ c hc]

/-- When `ε(μ) = ε(Δμ)`, any group assignment satisfying the basic equation of `μ` gives the same
value to `h[α(μ), β(μ)]` and `h[α(Δμ), β(Δμ)]`. -/
theorem lift_mk_segment_eq_of_sign_eq {H : Type*} [Group H] {f : Fin Ω.numItems ⊕ A → H}
    {μ : Fin Ω.numBases} (hs : Ω.sign μ = Ω.sign (Ω.dual μ))
    (hb : FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).1) =
      FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).2)) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left μ) (Ω.right μ) true)) =
      FreeGroup.lift f
        (FreeGroup.mk (Ω.segment (Ω.left (Ω.dual μ)) (Ω.right (Ω.dual μ)) true)) := by
  rw [basicEquation_fst, basicEquation_snd, Ω.lift_mk_segment f _ _ (Ω.sign μ),
    Ω.lift_mk_segment f _ _ (Ω.sign (Ω.dual μ)), ← hs] at hb
  cases h₁ : Ω.sign μ <;> simp only [h₁, Bool.cond_false, Bool.cond_true, inv_inj] at hb <;>
    exact hb

/-- When `ε(μ) ≠ ε(Δμ)`, any group assignment satisfying the basic equation of `μ` evaluates
`h[α(μ), β(μ)]` to the inverse of `h[α(Δμ), β(Δμ)]`. -/
theorem lift_mk_segment_eq_inv_of_sign_ne {H : Type*} [Group H] {f : Fin Ω.numItems ⊕ A → H}
    {μ : Fin Ω.numBases} (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ))
    (hb : FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).1) =
      FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).2)) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left μ) (Ω.right μ) true)) =
      (FreeGroup.lift f
        (FreeGroup.mk (Ω.segment (Ω.left (Ω.dual μ)) (Ω.right (Ω.dual μ)) true)))⁻¹ := by
  rw [basicEquation_fst, basicEquation_snd, Ω.lift_mk_segment f _ _ (Ω.sign μ),
    Ω.lift_mk_segment f _ _ (Ω.sign (Ω.dual μ))] at hb
  cases h₁ : Ω.sign μ <;> cases h₂ : Ω.sign (Ω.dual μ)
  · exact absurd (h₁.trans h₂.symm) hs
  · simpa only [h₁, h₂, Bool.cond_false, Bool.cond_true, inv_eq_iff_eq_inv] using hb
  · simpa only [h₁, h₂, Bool.cond_false, Bool.cond_true] using hb
  · exact absurd (h₁.trans h₂.symm) hs

/-- Under any group assignment satisfying the basic equation of `μ`, the boundary equation of the
dual triple `(q, Δ(μ), p)` holds in the group if and only if that of `(p, μ, q)` holds, for a
boundary `p` of `μ` and a boundary `q` of `Δ(μ)`. -/
theorem lift_mk_boundaryEquation_dual_iff {H : Type*} [Group H] (f : Fin Ω.numItems ⊕ A → H)
    {p : Fin (Ω.numItems + 1)} {μ : Fin Ω.numBases} {q : Fin (Ω.numItems + 1)}
    (hp₁ : Ω.left μ ≤ p) (hp₂ : p ≤ Ω.right μ)
    (hq₁ : Ω.left (Ω.dual μ) ≤ q) (hq₂ : q ≤ Ω.right (Ω.dual μ))
    (hb : FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).1) =
      FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).2)) :
    FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (q, Ω.dual μ, p)).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (q, Ω.dual μ, p)).2) ↔
      FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).2) := by
  by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ)
  · have hs' : Ω.sign (Ω.dual μ) = Ω.sign (Ω.dual (Ω.dual μ)) := by
      rw [Ω.dual_involutive μ]
      exact hs.symm
    rw [boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_eq (c := (q, Ω.dual μ, p)) hs',
      boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_eq (c := (p, μ, q)) hs,
      Ω.dual_involutive μ]
    exact eq_comm
  · have hs' : Ω.sign (Ω.dual μ) ≠ Ω.sign (Ω.dual (Ω.dual μ)) := by
      rw [Ω.dual_involutive μ]
      exact Ne.symm hs
    have hbase := Ω.lift_mk_segment_eq_inv_of_sign_ne hs hb
    rw [Ω.lift_mk_segment_eq_mul f hp₁ hp₂, Ω.lift_mk_segment_eq_mul f hq₁ hq₂,
      mul_inv_rev] at hbase
    rw [boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_ne (c := (q, Ω.dual μ, p)) hs',
      boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_ne (c := (p, μ, q)) hs,
      Ω.dual_involutive μ, Ω.lift_mk_segment_false, Ω.lift_mk_segment_false]
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have h1' : (FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left (Ω.dual μ)) q true)))⁻¹ =
          FreeGroup.lift f (FreeGroup.mk (Ω.segment p (Ω.right μ) true)) := by
        rw [h1, inv_inv]
      rw [h1'] at hbase
      exact mul_right_cancel hbase
    · rw [h2] at hbase
      rw [← inv_inv (FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left (Ω.dual μ)) q true))),
        ← mul_left_cancel hbase]

/-! ### The system of group equations and the coordinate group -/

/-- The system `Ω*` of group equations over `F(A)` in the items: `L R⁻¹` for each equation
`L = R` of `Ω`. -/
def toSystem : Set (GX (FreeGroup A) (Fin Ω.numItems)) :=
  (fun e => EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk e.1 * (FreeGroup.mk e.2)⁻¹)) ''
    Ω.equations

/-- The elements of `Ω*` are the words `L R⁻¹` for the equations `L = R` of `Ω`. -/
theorem mem_toSystem_iff {w : GX (FreeGroup A) (Fin Ω.numItems)} :
    w ∈ Ω.toSystem ↔ ∃ e ∈ Ω.equations,
      EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk e.1 * (FreeGroup.mk e.2)⁻¹) = w := Iff.rfl

/-- The points of `Ω*` are the group solutions of the equations of `Ω`: the assignments under
which both sides of every equation agree in the group, possibly after cancellation. -/
theorem mem_V_toSystem_iff {H : Type*} [Group H] {ι : FreeGroup A →* H}
    {v : Fin Ω.numItems → H} :
    v ∈ V ι Ω.toSystem ↔ ∀ e ∈ Ω.equations,
      FreeGroup.lift (Sum.elim v (ι ∘ FreeGroup.of)) (FreeGroup.mk e.1) =
        FreeGroup.lift (Sum.elim v (ι ∘ FreeGroup.of)) (FreeGroup.mk e.2) := by
  simp only [toSystem, mem_V, Set.forall_mem_image, EqIneqSystem.eval_toGX,
    EqIneqSystem.eval_eq_lift, map_mul, map_inv, mul_inv_eq_one]

variable {Ω} in
/-- If a tuple of words is a point of `Ω*` in `F(A)` and both sides of an equation of `Ω` are
reduced as written after substitution, the two sides are equal as words. -/
theorem substituteVars_eq_of_mem_V {w : Fin Ω.numItems → List (A × Bool)}
    (hV : (fun k => FreeGroup.mk (w k)) ∈ V (MonoidHom.id (FreeGroup A)) Ω.toSystem)
    {e : List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool)}
    (he : e ∈ Ω.equations) (h₁ : FreeGroup.IsReduced (substituteVars w e.1))
    (h₂ : FreeGroup.IsReduced (substituteVars w e.2)) :
    substituteVars w e.1 = substituteVars w e.2 := by
  refine h₁.eq_of_mk_eq h₂ ?_
  simpa [mk_substituteVars] using Ω.mem_V_toSystem_iff.1 hV e he

/-- After substituting reduced words, both sides of a coefficient equation are reduced as written:
one is the word of an item, the other a single letter. -/
theorem isReduced_substituteVars_coeffEquation {w : Fin Ω.numItems → List (A × Bool)}
    (hw : ∀ k, FreeGroup.IsReduced (w k)) (b : Fin Ω.numItems × (A × Bool)) :
    FreeGroup.IsReduced (substituteVars w (Ω.coeffEquation b).1) ∧
      FreeGroup.IsReduced (substituteVars w (Ω.coeffEquation b).2) := by
  simp [hw b.1, FreeGroup.IsReduced.singleton]

/-- For a tuple of reduced words, both sides of every equation of `Ω` are reduced as written after
substitution if and only if the word `h[α(μ), β(μ)]` of every variable base is reduced as written:
coefficient equations substitute to an item word or a single letter, and the two sides of a
boundary equation are factors (or formal inverses of factors) of the words of its base and dual
base. -/
theorem forall_mem_equations_isReduced_iff {w : Fin Ω.numItems → List (A × Bool)}
    (hw : ∀ k, FreeGroup.IsReduced (w k)) :
    (∀ e ∈ Ω.equations, FreeGroup.IsReduced (substituteVars w e.1) ∧
        FreeGroup.IsReduced (substituteVars w e.2)) ↔
      ∀ μ, FreeGroup.IsReduced (substituteVars w (Ω.segment (Ω.left μ) (Ω.right μ) true)) := by
  refine ⟨fun h μ => (Ω.isReduced_substituteVars_segment_iff w _ _ (Ω.sign μ)).1
    (h _ (Ω.basicEquation_mem_equations μ)).1, fun h => Ω.forall_mem_equations.2 ⟨?_, ?_, ?_⟩⟩
  · intro μ
    exact ⟨(Ω.isReduced_substituteVars_segment_iff w _ _ _).2 (h μ),
      (Ω.isReduced_substituteVars_segment_iff w _ _ _).2 (h (Ω.dual μ))⟩
  · exact fun b _ => Ω.isReduced_substituteVars_coeffEquation hw b
  · intro c hc
    obtain ⟨h₁, h₂, h₃, h₄⟩ := Ω.bounds_of_mem_connections c hc
    rw [boundaryEquation_fst]
    refine ⟨?_, ?_⟩
    · have h' := h c.2.1
      rw [← Ω.segment_append h₁.le h₂.le, substituteVars_append] at h'
      exact h'.infix (List.prefix_append _ _).isInfix
    · have h' := h (Ω.dual c.2.1)
      rw [← Ω.segment_append h₃.le h₄.le, substituteVars_append] at h'
      by_cases hs : Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1)
      · rw [Ω.boundaryEquation_snd_of_sign_eq hs]
        exact h'.infix (List.prefix_append _ _).isInfix
      · rw [Ω.boundaryEquation_snd_of_sign_ne hs, Ω.isReduced_substituteVars_segment_iff]
        exact h'.infix (List.suffix_append _ _).isInfix

/-- The coordinate group `F_{R(Ω)}` of a generalised equation: the coordinate group of the system
`Ω*` over `F(A)`, with solutions taken in `F(A)`. -/
abbrev coordGroup : Type _ := CoordGroup (MonoidHom.id (FreeGroup A)) Ω.toSystem

/-! ### Formal consistency -/

/-- A generalised equation is *formally consistent* (Kharlampovich–Myasnikov, Definition 10)
when:
1. dual bases of opposite signs do not overlap: neither contains an item of the other;
2. boundary connections through the same base preserve the order of boundaries when the dual
   bases have equal signs, and reverse it otherwise;
3. a boundary connection through a base starting at the same boundary as its dual connects a
   boundary to itself;
4. two constant bases on the same item carry the same letter;
5. boundary connections through the same base at the two ends of a constant base end at adjacent
   boundaries. -/
structure IsFormallyConsistent : Prop where
  disjoint_of_sign_ne : ∀ μ, Ω.sign μ ≠ Ω.sign (Ω.dual μ) →
    Ω.right μ ≤ Ω.left (Ω.dual μ) ∨ Ω.right (Ω.dual μ) ≤ Ω.left μ
  connections_monotone_or_antitone : ∀ c ∈ Ω.connections, ∀ c' ∈ Ω.connections, c.2.1 = c'.2.1 →
    c.1 ≤ c'.1 →
      if Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1) then c.2.2 ≤ c'.2.2 else c'.2.2 ≤ c.2.2
  eq_of_left_eq : ∀ c ∈ Ω.connections, Ω.left c.2.1 = Ω.left (Ω.dual c.2.1) → c.1 = c.2.2
  label_eq : ∀ b ∈ Ω.constBases, ∀ b' ∈ Ω.constBases, b.1 = b'.1 → b.2 = b'.2
  connections_adjacent : ∀ b ∈ Ω.constBases, ∀ c ∈ Ω.connections, ∀ c' ∈ Ω.connections,
    c.2.1 = c'.2.1 → c.1 = b.1.castSucc → c'.1 = b.1.succ →
      (c.2.2 : ℕ) + 1 = c'.2.2 ∨ (c'.2.2 : ℕ) + 1 = c.2.2

/-- Formal consistency as a conjunction of its five conditions. -/
theorem isFormallyConsistent_iff : Ω.IsFormallyConsistent ↔
    (∀ μ, Ω.sign μ ≠ Ω.sign (Ω.dual μ) →
      Ω.right μ ≤ Ω.left (Ω.dual μ) ∨ Ω.right (Ω.dual μ) ≤ Ω.left μ) ∧
    (∀ c ∈ Ω.connections, ∀ c' ∈ Ω.connections, c.2.1 = c'.2.1 → c.1 ≤ c'.1 →
      if Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1) then c.2.2 ≤ c'.2.2 else c'.2.2 ≤ c.2.2) ∧
    (∀ c ∈ Ω.connections, Ω.left c.2.1 = Ω.left (Ω.dual c.2.1) → c.1 = c.2.2) ∧
    (∀ b ∈ Ω.constBases, ∀ b' ∈ Ω.constBases, b.1 = b'.1 → b.2 = b'.2) ∧
    (∀ b ∈ Ω.constBases, ∀ c ∈ Ω.connections, ∀ c' ∈ Ω.connections,
      c.2.1 = c'.2.1 → c.1 = b.1.castSucc → c'.1 = b.1.succ →
        (c.2.2 : ℕ) + 1 = c'.2.2 ∨ (c'.2.2 : ℕ) + 1 = c.2.2) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Formal consistency is decidable (Kharlampovich–Myasnikov, Lemma 12(2)). -/
instance [DecidableEq A] : Decidable Ω.IsFormallyConsistent :=
  letI : Decidable (∀ c ∈ Ω.connections, ∀ c' ∈ Ω.connections, c.2.1 = c'.2.1 → c.1 ≤ c'.1 →
      if Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1) then c.2.2 ≤ c'.2.2 else c'.2.2 ≤ c.2.2) :=
    Finset.decidableDforallFinset (_hp := fun _ _ => Finset.decidableDforallFinset)
  letI : Decidable (∀ c ∈ Ω.connections, Ω.left c.2.1 = Ω.left (Ω.dual c.2.1) → c.1 = c.2.2) :=
    Finset.decidableDforallFinset
  letI : Decidable (∀ b ∈ Ω.constBases, ∀ c ∈ Ω.connections, ∀ c' ∈ Ω.connections,
      c.2.1 = c'.2.1 → c.1 = b.1.castSucc → c'.1 = b.1.succ →
        (c.2.2 : ℕ) + 1 = c'.2.2 ∨ (c'.2.2 : ℕ) + 1 = c.2.2) :=
    Finset.decidableDforallFinset (_hp := fun _ _ =>
      Finset.decidableDforallFinset (_hp := fun _ _ => Finset.decidableDforallFinset))
  decidable_of_iff _ Ω.isFormallyConsistent_iff.symm

variable {Ω} in
/-- In a formally consistent generalised equation, dual bases starting at the same boundary (a
matched pair) have the same sign, since they overlap. -/
theorem IsFormallyConsistent.sign_eq_of_left_eq (hΩ : Ω.IsFormallyConsistent) {μ : Fin Ω.numBases}
    (hl : Ω.left μ = Ω.left (Ω.dual μ)) : Ω.sign μ = Ω.sign (Ω.dual μ) := by
  by_contra hs
  rcases hΩ.disjoint_of_sign_ne μ hs with h | h
  · exact absurd (h.trans_lt (hl ▸ Ω.left_lt_right μ)) (lt_irrefl _)
  · exact absurd (h.trans_lt (hl ▸ Ω.left_lt_right (Ω.dual μ))) (lt_irrefl _)

variable {Ω} in
/-- A generalised equation without constant bases or boundary connections whose dual bases have
equal signs is formally consistent. -/
theorem isFormallyConsistent_of_sign_eq (hs : ∀ μ, Ω.sign μ = Ω.sign (Ω.dual μ))
    (hb : Ω.constBases = ∅) (hc : Ω.connections = ∅) : Ω.IsFormallyConsistent where
  disjoint_of_sign_ne μ h := absurd (hs μ) h
  connections_monotone_or_antitone _ h := absurd h (hc ▸ Finset.notMem_empty _)
  eq_of_left_eq _ h := absurd h (hc ▸ Finset.notMem_empty _)
  label_eq _ h := absurd h (hb ▸ Finset.notMem_empty _)
  connections_adjacent _ h := absurd h (hb ▸ Finset.notMem_empty _)

/-! ### Generalised equations with bases indexed by a finite type -/

section OfBases

variable {β : Type*} [Finite β] (ρ : ℕ) (left right : β → Fin (ρ + 1))
  (left_lt_right : ∀ b, left b < right b) (sign : β → Bool) (dual : β → β)
  (dual_involutive : Function.Involutive dual) (constBases : Finset (Fin ρ × (A × Bool)))

/-- The generalised equation with `ρ` items whose variable bases are indexed by a finite type `β`:
the base `b` spans the items between the boundaries `left b < right b`, has sign `sign b` and
dual `dual b`, for an involution `dual` of `β`. Its constant bases are `constBases`, and it has
no boundary connections. The bases are numbered by an arbitrary enumeration of `β`. -/
noncomputable abbrev ofBases : GenEq A :=
  letI := Fintype.ofFinite β
  { numItems := ρ
    numBases := Fintype.card β
    left μ := left ((Fintype.equivFin β).symm μ)
    right μ := right ((Fintype.equivFin β).symm μ)
    left_lt_right _ := left_lt_right _
    sign μ := sign ((Fintype.equivFin β).symm μ)
    dual μ := Fintype.equivFin β (dual ((Fintype.equivFin β).symm μ))
    dual_involutive μ := by simp [dual_involutive _]
    constBases := constBases
    connections := ∅
    bounds_of_mem_connections := by simp
    dual_mem_connections := by simp }

/-- The equations of `ofBases` are the basic equations
`h[left b, right b] ^ sign b = h[left (dual b), right (dual b)] ^ sign (dual b)` of the bases
indexed by `β` and the coefficient equations of the constant bases. -/
theorem mem_equations_ofBases_iff {e : List ((Fin ρ ⊕ A) × Bool) × List ((Fin ρ ⊕ A) × Bool)} :
    e ∈ (ofBases ρ left right left_lt_right sign dual dual_involutive constBases).equations ↔
      (∃ b, ((ofBases ρ left right left_lt_right sign dual dual_involutive constBases).segment
          (left b) (right b) (sign b),
        (ofBases ρ left right left_lt_right sign dual dual_involutive constBases).segment
          (left (dual b)) (right (dual b)) (sign (dual b))) = e) ∨
      ∃ c ∈ constBases,
        (ofBases ρ left right left_lt_right sign dual dual_involutive constBases).coeffEquation
          c = e := by
  let := Fintype.ofFinite β
  rw [mem_equations_iff]
  simp only [Finset.notMem_empty, false_and, exists_false, or_false]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨(Fintype.equivFin β).symm μ, by simp [basicEquation]⟩
  · rintro ⟨b, rfl⟩
    exact ⟨Fintype.equivFin β b, by simp [basicEquation]⟩

end OfBases

/-! ### The empty generalised equation -/

/-- The generalised equation with no items and no bases. -/
@[expose] def empty : GenEq A where
  numItems := 0
  numBases := 0
  left := Fin.elim0
  right := Fin.elim0
  left_lt_right := fun μ => μ.elim0
  sign := Fin.elim0
  dual := Fin.elim0
  dual_involutive := fun μ => μ.elim0
  constBases := ∅
  connections := ∅
  bounds_of_mem_connections := by simp
  dual_mem_connections := by simp

/-- A generalised equation without items is the empty one: a base spans at least one item. -/
theorem eq_empty_of_numItems_eq_zero {Ω : GenEq A} (h : Ω.numItems = 0) : Ω = empty := by
  obtain ⟨ρ, n, left, right, hlr, sign, dual, _, C, BC, _, _⟩ := Ω
  obtain rfl : ρ = 0 := h
  obtain rfl : n = 0 :=
    Nat.eq_zero_of_not_pos fun hn => (hlr ⟨0, hn⟩).ne (Fin.subsingleton_one.elim _ _)
  obtain rfl : C = ∅ := Finset.eq_empty_of_forall_notMem fun b _ => b.1.elim0
  obtain rfl : BC = ∅ := Finset.eq_empty_of_forall_notMem fun c _ => c.2.1.elim0
  obtain rfl : left = Fin.elim0 := funext fun μ => μ.elim0
  obtain rfl : right = Fin.elim0 := funext fun μ => μ.elim0
  obtain rfl : sign = Fin.elim0 := funext fun μ => μ.elim0
  obtain rfl : dual = Fin.elim0 := funext fun μ => μ.elim0
  rfl

end GenEq

end TauCeti
