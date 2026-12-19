/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.GenEq.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Solutions of generalised equations over a free group

A *solution* of a combinatorial generalised equation `Ω` over `F(A)` (Kharlampovich–Myasnikov,
Definition 9) is a tuple of nonempty reduced words over `A^{±1}`, one for each item, such that
after substitution every side of every equation is reduced as written and both sides agree letter
by letter.

Every solution of `Ω` gives a point of the group equation system `Ω*` (`TauCeti.GenEq.toSystem`),
hence an `F(A)`-homomorphism `F_{R(Ω)} → F(A)` (`TauCeti.GenEq.Solution.toHom`). The converse
fails: a group solution may cancel within a side (see the examples at the end of the file). It
holds for a tuple of nonempty reduced words which makes every side reduced as written (Remark 4),
since two reduced words representing the same element of `F(A)` are equal
(`TauCeti.GenEq.Solution.ofMemV`). This is the form in which the elementary transformations of
Makanin's process produce solutions: they change the equations in a way that is easy to follow in
the group, and it remains to check that every side is reduced.

Every generalised equation with a solution is formally consistent (Lemma 12(1),
`TauCeti.GenEq.Solution.isFormallyConsistent`): the five combinatorial conditions are forced by
comparing boundary positions (`TauCeti.GenEq.Solution.prefixLength`), together with the fact that
a nonempty reduced word is not its own formal inverse.

## Main definitions

* `TauCeti.GenEq.Solution`: solutions by nonempty reduced words, with graphical equality.
* `TauCeti.GenEq.Solution.point`: the point of `F(A)^ρ` given by a solution.
* `TauCeti.GenEq.Solution.toHom`: the `F(A)`-homomorphism `F_{R(Ω)} → F(A)` of a solution.
* `TauCeti.GenEq.Solution.ofMemV`: the solution given by a tuple of nonempty reduced words which
  is a point of `Ω*` and makes every side reduced as written.
* `TauCeti.GenEq.Solution.ofNumBasesEqZero`: without variable or constant bases, every tuple of
  nonempty reduced words is a solution.
* `TauCeti.GenEq.Solution.prefixLength`: the position of a boundary in the words of a solution.

## Main results

* `TauCeti.GenEq.Solution.point_mem_V`: a solution of `Ω` is a solution of `Ω*` in `F(A)`.
* `TauCeti.GenEq.Solution.isFormallyConsistent`: a generalised equation with a solution is
  formally consistent.
* `TauCeti.GenEq.Solution.substituteVars_boundaryEquation_eq_iff`: under a solution, the
  boundary equation of a triple `(p, μ, q)` with `p ≤ β(μ)` holds exactly when its two sides have
  the same length; for a boundary `q` of `Δ(μ)`, when `p` and `q` lie at the same position of the
  words of `μ` and `Δ(μ)`.

## References

* O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
  (2005), §4.1, Definition 9, Remark 4 and Lemma 12(1).
* G. S. Makanin, *Equations in a free group*, Izv. Akad. Nauk SSSR Ser. Mat. 46 (1982).
-/

public section

namespace TauCeti

open Monoid.Coprod GroupAlgGeom
open FreeGroup (substituteVars substituteVars_append substituteVars_invRev substituteVars_map_inl
  substituteVars_singleton_inl mk_substituteVars)

namespace GenEq

variable {A : Type*} (Ω : GenEq A)

/-! ### Solutions -/

/-- A solution of a generalised equation (Kharlampovich–Myasnikov, Definition 9): a tuple of
nonempty reduced words over `A^{±1}`, one for each item, such that after substitution both sides
of every equation are reduced as written and agree letter by letter. In particular no item may be
assigned the empty word. -/
@[ext]
structure Solution where
  /-- The word assigned to each item. -/
  word : Fin Ω.numItems → List (A × Bool)
  /-- Each item is assigned a reduced word. -/
  isReduced_word : ∀ k, FreeGroup.IsReduced (word k)
  /-- Each item is assigned a nonempty word. -/
  word_ne_nil : ∀ k, word k ≠ []
  /-- Both sides of every equation are reduced as written. -/
  isReduced_subst : ∀ e ∈ Ω.equations,
    FreeGroup.IsReduced (substituteVars word e.1) ∧ FreeGroup.IsReduced (substituteVars word e.2)
  /-- Both sides of every equation are equal as words. -/
  subst_eq : ∀ e ∈ Ω.equations, substituteVars word e.1 = substituteVars word e.2

namespace Solution

variable {Ω} (U : Ω.Solution)

/-- The point of `F(A)^ρ` given by a solution. -/
def point : Fin Ω.numItems → FreeGroup A := fun k => FreeGroup.mk (U.word k)

@[simp]
theorem point_apply (k : Fin Ω.numItems) : U.point k = FreeGroup.mk (U.word k) := (rfl)

/-- A solution is determined by its point, since a reduced word is determined by the element of
`F(A)` it represents. -/
theorem point_injective : Function.Injective (point : Ω.Solution → Fin Ω.numItems → FreeGroup A) :=
  fun U U' h => Solution.ext <| funext fun k =>
    (U.isReduced_word k).eq_of_mk_eq (U'.isReduced_word k) (congrFun h k)

/-- Evaluating a word in the items and the letters of `A` at the point of a solution is
substituting the words of the items and reducing. -/
@[simp]
theorem eval_point_mk (w : List ((Fin Ω.numItems ⊕ A) × Bool)) :
    EqIneqSystem.eval U.point FreeGroup.of (FreeGroup.mk w) =
      FreeGroup.mk (substituteVars U.word w) := by
  rw [mk_substituteVars, EqIneqSystem.eval_eq_lift]
  rfl

/-- Both sides of any equation of `Ω` evaluate to the same element of `F(A)` under the item words
of a solution `U`. -/
theorem lift_mk_eq_of_mem_equations
    {e : List ((Fin Ω.numItems ⊕ A) × Bool) × List ((Fin Ω.numItems ⊕ A) × Bool)}
    (he : e ∈ Ω.equations) :
    FreeGroup.lift (Sum.elim (fun x => FreeGroup.mk (U.word x)) FreeGroup.of)
        (FreeGroup.mk e.1) =
      FreeGroup.lift (Sum.elim (fun x => FreeGroup.mk (U.word x)) FreeGroup.of)
        (FreeGroup.mk e.2) := by
  simpa only [mk_substituteVars] using congrArg FreeGroup.mk (U.subst_eq e he)

/-- A solution of a generalised equation is a solution of the system `Ω*` in `F(A)`. -/
theorem point_mem_V : U.point ∈ V (MonoidHom.id (FreeGroup A)) Ω.toSystem :=
  Ω.mem_V_toSystem_iff.2 fun _ he => by
    simpa only [MonoidHom.coe_id, Function.id_comp, funext U.point_apply] using
      U.lift_mk_eq_of_mem_equations he

/-- In a solution, a nonempty word in the items and the letters of `A` has a nonempty substituted
word: every item carries a nonempty word. -/
theorem substituteVars_word_ne_nil {w : List ((Fin Ω.numItems ⊕ A) × Bool)} (hw : w ≠ []) :
    substituteVars U.word w ≠ [] := by
  obtain ⟨⟨c | a, s⟩, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  · rw [FreeGroup.substituteVars_cons]
    cases s <;> simp [U.word_ne_nil c, FreeGroup.invRev]
  · rw [FreeGroup.substituteVars_cons]
    simp

/-- In a solution, the substituted word of a word in the items and the letters of `A` is empty
exactly when the word is empty. -/
@[simp]
theorem substituteVars_word_eq_nil_iff {w : List ((Fin Ω.numItems ⊕ A) × Bool)} :
    substituteVars U.word w = [] ↔ w = [] :=
  ⟨not_imp_not.1 U.substituteVars_word_ne_nil, fun h => h ▸ FreeGroup.substituteVars_nil _⟩

/-- The solution given by a tuple of nonempty reduced words which is a point of `Ω*` in `F(A)` and
makes both sides of every equation reduced as written. -/
def ofMemV (w : Fin Ω.numItems → List (A × Bool)) (hw : ∀ k, FreeGroup.IsReduced (w k))
    (hw' : ∀ k, w k ≠ [])
    (hred : ∀ e ∈ Ω.equations, FreeGroup.IsReduced (substituteVars w e.1) ∧
      FreeGroup.IsReduced (substituteVars w e.2))
    (hV : (fun k => FreeGroup.mk (w k)) ∈ V (MonoidHom.id (FreeGroup A)) Ω.toSystem) :
    Ω.Solution where
  word := w
  isReduced_word := hw
  word_ne_nil := hw'
  isReduced_subst := hred
  subst_eq e he := substituteVars_eq_of_mem_V hV he (hred e he).1 (hred e he).2

/-- The words of the solution built from a point of `Ω*` are the given words. -/
@[simp]
theorem ofMemV_word (w : Fin Ω.numItems → List (A × Bool)) (hw : ∀ k, FreeGroup.IsReduced (w k))
    (hw' : ∀ k, w k ≠ [])
    (hred : ∀ e ∈ Ω.equations, FreeGroup.IsReduced (substituteVars w e.1) ∧
      FreeGroup.IsReduced (substituteVars w e.2))
    (hV : (fun k => FreeGroup.mk (w k)) ∈ V (MonoidHom.id (FreeGroup A)) Ω.toSystem) :
    (ofMemV w hw hw' hred hV).word = w := (rfl)

/-- A generalised equation without variable or constant bases imposes no condition: every tuple of
nonempty reduced words is a solution. -/
def ofNumBasesEqZero (h : Ω.numBases = 0) (hb : Ω.constBases = ∅)
    (w : Fin Ω.numItems → List (A × Bool)) (hw : ∀ k, FreeGroup.IsReduced (w k))
    (hw' : ∀ k, w k ≠ []) : Ω.Solution where
  word := w
  isReduced_word := hw
  word_ne_nil := hw'
  isReduced_subst := (forall_mem_equations _).2 ⟨fun μ => (Fin.cast h μ).elim0,
    fun _ h' => absurd h' (hb ▸ Finset.notMem_empty _), fun c _ => (Fin.cast h c.2.1).elim0⟩
  subst_eq := (forall_mem_equations _).2 ⟨fun μ => (Fin.cast h μ).elim0,
    fun _ h' => absurd h' (hb ▸ Finset.notMem_empty _), fun c _ => (Fin.cast h c.2.1).elim0⟩

/-- The words of the solution of a generalised equation without bases are the given words. -/
@[simp]
theorem ofNumBasesEqZero_word (h : Ω.numBases = 0) (hb : Ω.constBases = ∅)
    (w : Fin Ω.numItems → List (A × Bool)) (hw : ∀ k, FreeGroup.IsReduced (w k))
    (hw' : ∀ k, w k ≠ []) : (ofNumBasesEqZero h hb w hw hw').word = w := (rfl)

/-- The `F(A)`-homomorphism `F_{R(Ω)} → F(A)` of a solution, sending each item to its word. -/
def toHom : GHom (CoordGroup.coeff (MonoidHom.id (FreeGroup A)) Ω.toSystem)
    (MonoidHom.id (FreeGroup A)) := CoordGroup.evalGHom U.point U.point_mem_V

@[simp]
theorem toHom_mk (w : GX (FreeGroup A) (Fin Ω.numItems)) :
    U.toHom (w : Ω.coordGroup) = eval (MonoidHom.id (FreeGroup A)) U.point w :=
  CoordGroup.evalGHom_mk U.point_mem_V w

/-- The homomorphism of a solution sends each item to its word. -/
theorem toHom_inr_of (k : Fin Ω.numItems) :
    U.toHom ((inr (FreeGroup.of k) : GX (FreeGroup A) (Fin Ω.numItems)) : Ω.coordGroup) =
      FreeGroup.mk (U.word k) := by
  simp

end Solution

/-! ### Solutions force formal consistency -/

namespace Solution

variable {Ω} (U : Ω.Solution)

/-- The total length of the words of the items before boundary `i`: the position of boundary `i`
in the words of a solution. -/
def prefixLength (i : ℕ) : ℕ :=
  (((List.finRange Ω.numItems).take i).map fun k => (U.word k).length).sum

theorem prefixLength_def (i : ℕ) :
    U.prefixLength i = (((List.finRange Ω.numItems).take i).map fun k => (U.word k).length).sum :=
  (rfl)

/-- Boundary `0` sits at the start of the words of a solution. -/
@[simp]
theorem prefixLength_zero : U.prefixLength 0 = 0 := by
  simp [prefixLength]

/-- The length of the substituted word `h[i, j] ^ ±1` is the total length of the words of the
items between the boundaries `i` and `j`. -/
theorem length_substituteVars_segment (s : Bool) (i j : ℕ) :
    (substituteVars U.word (Ω.segment i j s)).length =
      ((((List.finRange Ω.numItems).take j).drop i).map fun k => (U.word k).length).sum := by
  have h : (substituteVars U.word (Ω.segment i j true)).length =
      ((((List.finRange Ω.numItems).take j).drop i).map fun k => (U.word k).length).sum := by
    rw [segment_true, substituteVars_map_inl, List.length_flatMap]
  cases s
  · rw [segment_false, substituteVars_invRev, FreeGroup.invRev_length, h]
  · exact h

/-- The word `U[α(μ), β(μ)]` of a variable base is reduced as written. -/
theorem isReduced_substituteVars_segment (μ : Fin Ω.numBases) :
    FreeGroup.IsReduced (substituteVars U.word (Ω.segment (Ω.left μ) (Ω.right μ) true)) :=
  (Ω.isReduced_substituteVars_segment_iff U.word _ _ (Ω.sign μ)).1 <| by
    simpa only [basicEquation_fst] using (U.isReduced_subst _ (Ω.basicEquation_mem_equations μ)).1

/-- Inside a variable base the words of a solution are reduced as written: for
`α(ν) ≤ i ≤ j ≤ β(ν)`, the word `U[i, j]` is a factor of `U[α(ν), β(ν)]`, and for `j < i` it is
empty. -/
theorem isReduced_substituteVars_segment_of_le (ν : Fin Ω.numBases) {i j : ℕ}
    (hi : Ω.left ν ≤ i) (hj : j ≤ Ω.right ν) :
    FreeGroup.IsReduced (substituteVars U.word (Ω.segment i j true)) :=
  Ω.isReduced_substituteVars_segment_of_le_of_le (U.isReduced_substituteVars_segment ν) hi hj

/-- When `ε(μ) = ε(Δμ)`, a solution assigns the same word to the bases `μ` and `Δ(μ)`. -/
theorem substituteVars_segment_eq_of_sign_eq {μ : Fin Ω.numBases}
    (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) :
    substituteVars U.word (Ω.segment (Ω.left μ) (Ω.right μ) true) =
      substituteVars U.word (Ω.segment (Ω.left (Ω.dual μ)) (Ω.right (Ω.dual μ)) true) := by
  have e := U.subst_eq _ (Ω.basicEquation_mem_equations μ)
  rw [basicEquation_fst, basicEquation_snd, ← hs] at e
  cases h : Ω.sign μ <;> rw [h] at e
  · rw [segment_false, segment_false, substituteVars_invRev, substituteVars_invRev] at e
    exact FreeGroup.invRev_injective e
  · exact e

/-- When `ε(μ) ≠ ε(Δμ)`, a solution assigns to the base `μ` the formal inverse of the word of
`Δ(μ)`. -/
theorem substituteVars_segment_eq_invRev_of_sign_ne {μ : Fin Ω.numBases}
    (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) :
    substituteVars U.word (Ω.segment (Ω.left μ) (Ω.right μ) true) = FreeGroup.invRev
      (substituteVars U.word (Ω.segment (Ω.left (Ω.dual μ)) (Ω.right (Ω.dual μ)) true)) := by
  have e := U.subst_eq _ (Ω.basicEquation_mem_equations μ)
  rw [basicEquation_fst, basicEquation_snd] at e
  cases h : Ω.sign μ <;> cases h' : Ω.sign (Ω.dual μ) <;> rw [h, h'] at e <;>
    simp only [h, h', ne_eq, not_true_eq_false] at hs
  · rw [segment_false, substituteVars_invRev] at e
    rw [← e, FreeGroup.invRev_invRev]
  · rwa [segment_false, substituteVars_invRev] at e

/-- The substituted word `h[i, j] ^ ±1` spans the words of a solution from boundary `i` to
boundary `j`. -/
theorem length_substituteVars_segment_add_prefixLength (s : Bool) {i j : ℕ} (hij : i ≤ j) :
    (substituteVars U.word (Ω.segment i j s)).length + U.prefixLength i = U.prefixLength j := by
  rw [U.length_substituteVars_segment, prefixLength, prefixLength]
  conv_rhs => rw [← List.take_append_drop i (List.take j (List.finRange Ω.numItems))]
  rw [List.map_append, List.sum_append, List.take_take, min_eq_left hij, add_comm]

/-- The word of an item `hₖ` spans the words of a solution from boundary `k` to boundary `k + 1`:
the prefix length grows across `hₖ` by the length of its word. -/
theorem prefixLength_succ (k : Fin Ω.numItems) :
    U.prefixLength (k + 1) = U.prefixLength k + (U.word k).length := by
  have := U.length_substituteVars_segment_add_prefixLength true (Nat.le_add_right k 1)
  rw [segment_succ, substituteVars_singleton_inl] at this
  omega

/-- Each item carries a nonempty word, so the prefix length grows at least by the number of items
between two boundaries. -/
theorem prefixLength_add_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Ω.numItems) :
    U.prefixLength i + (j - i) ≤ U.prefixLength j := by
  rw [← U.length_substituteVars_segment_add_prefixLength true hij, add_comm]
  refine Nat.add_le_add_right ?_ _
  rw [U.length_substituteVars_segment]
  refine le_trans (le_of_eq ?_) (List.length_le_sum_of_one_le _ ?_)
  · simp [hj]
  · simp only [List.mem_map]
    rintro _ ⟨k, -, rfl⟩
    exact List.length_pos_iff.2 (U.word_ne_nil k)

/-- The prefix length is strictly increasing on the boundaries. -/
theorem prefixLength_lt {i j : ℕ} (hij : i < j) (hj : j ≤ Ω.numItems) :
    U.prefixLength i < U.prefixLength j := by
  have := U.prefixLength_add_le hij.le hj
  omega

/-- The prefix length is monotone. -/
theorem prefixLength_mono : Monotone U.prefixLength := fun i j hij => by
  have := U.length_substituteVars_segment_add_prefixLength true hij
  omega

/-- The substituted word `h[i, j] ^ ±1` has length `P(j) - P(i)` for the prefix length `P` of a
solution; for `j ≤ i` both are zero. -/
theorem length_substituteVars_segment_eq_sub (s : Bool) (i j : ℕ) :
    (substituteVars U.word (Ω.segment i j s)).length = U.prefixLength j - U.prefixLength i := by
  rcases le_total i j with hij | hji
  · have := U.length_substituteVars_segment_add_prefixLength s hij
    omega
  · rw [Ω.segment_eq_nil_of_le hji, FreeGroup.substituteVars_nil, List.length_nil]
    have := U.prefixLength_mono hji
    omega

/-- The basic equation of a base `μ` of a generalised equation with a solution, as an identity
between prefix lengths: the words of the dual bases `μ` and `Δ(μ)` have the same length. -/
theorem prefixLength_right_add_prefixLength_left_dual (μ : Fin Ω.numBases) :
    U.prefixLength (Ω.right μ) + U.prefixLength (Ω.left (Ω.dual μ)) =
      U.prefixLength (Ω.right (Ω.dual μ)) + U.prefixLength (Ω.left μ) := by
  have e := congrArg List.length (U.subst_eq _ (Ω.basicEquation_mem_equations μ))
  have l₁ := U.length_substituteVars_segment_add_prefixLength (Ω.sign μ) (Ω.left_lt_right μ).le
  have l₂ := U.length_substituteVars_segment_add_prefixLength (Ω.sign (Ω.dual μ))
    (Ω.left_lt_right (Ω.dual μ)).le
  rw [basicEquation_fst, basicEquation_snd] at e
  omega

/-- Distinct boundaries have distinct prefix lengths. -/
theorem prefixLength_injOn : Set.InjOn U.prefixLength (Set.Iic Ω.numItems) := by
  intro i hi j hj h
  rw [Set.mem_Iic] at hi hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (U.prefixLength_lt hij hj).ne
  · rfl
  · exact absurd h (U.prefixLength_lt hij hi).ne'

/-- A reduced substituted segment `h[a, b]` cannot equal the formal inverse of a substituted
segment `h[c, d]` with `a ≤ c < b`: an overlap would be a nonempty reduced word equal to its own
formal inverse, and a segment inside another one is too short. This is applied to the two bases of
the basic equation of `μ`, for `ε(μ) = 1` and `ε(Δμ) = -1`, to show that they cannot overlap. -/
private theorem not_overlap {a b c d : ℕ} (hab : a < b) (hb : b ≤ Ω.numItems) (hcd : c < d)
    (hac : a ≤ c) (hcb : c < b)
    (hred : FreeGroup.IsReduced (substituteVars U.word (Ω.segment a b true)))
    (heq : substituteVars U.word (Ω.segment a b true) =
      FreeGroup.invRev (substituteVars U.word (Ω.segment c d true))) : False := by
  have hlen := congrArg List.length heq
  rw [FreeGroup.invRev_length] at hlen
  have h₁ := U.length_substituteVars_segment_add_prefixLength true hab.le
  have h₂ := U.length_substituteVars_segment_add_prefixLength true hcd.le
  rcases le_or_gt b d with hbd | hdb
  · -- The overlap `h[c, b]` is a nonempty reduced word equal to its formal inverse.
    rw [← Ω.segment_append hac hcb.le, ← Ω.segment_append hcb.le hbd,
      substituteVars_append, substituteVars_append, FreeGroup.invRev_append] at heq
    have hX := U.length_substituteVars_segment_add_prefixLength true hac
    have hZ := U.length_substituteVars_segment_add_prefixLength true hbd
    have hXZ : (substituteVars U.word (Ω.segment a c true)).length =
        (FreeGroup.invRev (substituteVars U.word (Ω.segment b d true))).length := by
      rw [FreeGroup.invRev_length]
      omega
    have hCC := (List.append_inj heq hXZ).2
    have hCred : FreeGroup.IsReduced (substituteVars U.word (Ω.segment c b true)) := by
      refine hred.infix ⟨substituteVars U.word (Ω.segment a c true), [], ?_⟩
      rw [List.append_nil, ← substituteVars_append, Ω.segment_append hac hcb.le]
    have hCne : substituteVars U.word (Ω.segment c b true) ≠ [] :=
      U.substituteVars_word_ne_nil (List.ne_nil_of_length_pos (by rw [length_segment]; omega))
    exact hCred.invRev_ne_self hCne hCC.symm
  · -- The base `[c, d]` lies strictly inside `[a, b]`, so its word is shorter.
    have := U.prefixLength_mono hac
    have := U.prefixLength_lt hdb hb
    omega

include U in
/-- Dual bases of opposite signs in a generalised equation with a solution do not overlap. -/
private theorem disjoint_of_sign_ne (μ : Fin Ω.numBases) (hμ : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) :
    Ω.right μ ≤ Ω.left (Ω.dual μ) ∨ Ω.right (Ω.dual μ) ≤ Ω.left μ := by
  -- Reduce to a base `x` of sign `+1` whose dual `y` has sign `-1`.
  suffices H : ∀ x : Fin Ω.numBases, Ω.sign x = true → Ω.sign (Ω.dual x) = false →
      Ω.right x ≤ Ω.left (Ω.dual x) ∨ Ω.right (Ω.dual x) ≤ Ω.left x by
    cases hs : Ω.sign μ
    · have := H (Ω.dual μ) (by simpa [hs] using hμ.symm) (by rw [Ω.dual_involutive]; exact hs)
      rw [Ω.dual_involutive] at this
      exact this.symm
    · exact H μ hs (by simpa [hs] using hμ.symm)
  intro x hx hy
  have ex := U.subst_eq _ (Ω.basicEquation_mem_equations x)
  have rx := (U.isReduced_subst _ (Ω.basicEquation_mem_equations x)).1
  have ry := (U.isReduced_subst _ (Ω.basicEquation_mem_equations x)).2
  simp only [basicEquation_fst, basicEquation_snd] at ex rx ry
  rw [hx, hy, segment_false, substituteVars_invRev] at ex
  rw [hy, segment_false, substituteVars_invRev, FreeGroup.isReduced_invRev] at ry
  rw [hx] at rx
  by_contra hne
  push Not at hne
  have hx' := Ω.left_lt_right x
  have hy' := Ω.left_lt_right (Ω.dual x)
  rcases le_total (Ω.left x : ℕ) (Ω.left (Ω.dual x)) with h | h
  · exact U.not_overlap hx' (Ω.right x).is_le hy' h hne.1 rx ex
  · refine U.not_overlap hy' (Ω.right (Ω.dual x)).is_le hx' h hne.2 ry ?_
    rw [ex, FreeGroup.invRev_invRev]

/-- The boundary equation of a connection `(p, μ, q)` of a generalised equation with a solution,
as an identity between prefix lengths. -/
theorem prefixLength_boundary {c : Fin (Ω.numItems + 1) × Fin Ω.numBases ×
    Fin (Ω.numItems + 1)} (hc : c ∈ Ω.connections) :
    if Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1) then
      U.prefixLength c.1 + U.prefixLength (Ω.left (Ω.dual c.2.1)) =
        U.prefixLength c.2.2 + U.prefixLength (Ω.left c.2.1)
    else
      U.prefixLength c.1 + U.prefixLength c.2.2 =
        U.prefixLength (Ω.right (Ω.dual c.2.1)) + U.prefixLength (Ω.left c.2.1) := by
  obtain ⟨h₁, -, h₃, h₄⟩ := Ω.bounds_of_mem_connections c hc
  have e := congrArg List.length (U.subst_eq _ (Ω.boundaryEquation_mem_equations hc))
  have l₁ := U.length_substituteVars_segment_add_prefixLength true h₁.le
  split_ifs with hs
  · rw [boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_eq hs] at e
    have l₂ := U.length_substituteVars_segment_add_prefixLength true h₃.le
    omega
  · rw [boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_ne hs] at e
    have l₂ := U.length_substituteVars_segment_add_prefixLength false h₄.le
    omega

include U in
private theorem connections_monotone_or_antitone (c : Fin (Ω.numItems + 1) × Fin Ω.numBases ×
    Fin (Ω.numItems + 1)) (hc : c ∈ Ω.connections) (c' : Fin (Ω.numItems + 1) × Fin Ω.numBases ×
    Fin (Ω.numItems + 1)) (hc' : c' ∈ Ω.connections) (hμ : c.2.1 = c'.2.1) (hp : c.1 ≤ c'.1) :
    if Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1) then c.2.2 ≤ c'.2.2 else c'.2.2 ≤ c.2.2 := by
  obtain ⟨p, μ, q⟩ := c
  obtain ⟨p', μ', q'⟩ := c'
  obtain rfl : μ = μ' := hμ
  have e := U.prefixLength_boundary hc
  have e' := U.prefixLength_boundary hc'
  have hpp := U.prefixLength_mono (Fin.le_def.1 hp)
  simp only at e e' hpp ⊢
  split_ifs at e e' ⊢
  · rw [Fin.le_def]
    by_contra hq
    have := U.prefixLength_lt (not_le.1 hq) q.is_le
    omega
  · rw [Fin.le_def]
    by_contra hq
    have := U.prefixLength_lt (not_le.1 hq) q'.is_le
    omega

include U in
private theorem eq_of_left_eq (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1))
    (hc : c ∈ Ω.connections) (hleft : Ω.left c.2.1 = Ω.left (Ω.dual c.2.1)) : c.1 = c.2.2 := by
  obtain ⟨p, μ, q⟩ := c
  simp only at hleft ⊢
  -- Dual bases starting at the same boundary overlap, so they have the same sign.
  have hs : Ω.sign μ = Ω.sign (Ω.dual μ) := by
    by_contra hs
    rcases U.disjoint_of_sign_ne μ hs with h | h
    · exact absurd (h.trans_lt (hleft ▸ Ω.left_lt_right μ)) (lt_irrefl _)
    · exact absurd (h.trans_lt (hleft ▸ Ω.left_lt_right (Ω.dual μ))) (lt_irrefl _)
  have e := U.prefixLength_boundary hc
  simp only [hs, ite_true] at e
  rw [hleft] at e
  exact Fin.ext (U.prefixLength_injOn (Set.mem_Iic.2 p.is_le) (Set.mem_Iic.2 q.is_le) (by omega))

/-- The item of a constant base carries the one-letter word of its label. -/
theorem word_of_mem_constBases {b : Fin Ω.numItems × (A × Bool)} (hb : b ∈ Ω.constBases) :
    U.word b.1 = [b.2] := by
  simpa using U.subst_eq _ (Ω.coeffEquation_mem_equations hb)

include U in
private theorem label_eq (b : Fin Ω.numItems × (A × Bool)) (hb : b ∈ Ω.constBases)
    (b' : Fin Ω.numItems × (A × Bool)) (hb' : b' ∈ Ω.constBases) (hk : b.1 = b'.1) :
    b.2 = b'.2 :=
  List.singleton_inj.1 ((U.word_of_mem_constBases hb).symm.trans
    (hk ▸ U.word_of_mem_constBases hb'))

/-- Two boundaries whose positions in the words of a solution differ by one are adjacent: every
item carries a nonempty word. -/
private theorem eq_add_one_of_prefixLength_eq {i j : ℕ} (hj : j ≤ Ω.numItems)
    (h : U.prefixLength j = U.prefixLength i + 1) : j = i + 1 := by
  have hlt : i < j := not_le.1 fun hc => by have := U.prefixLength_mono hc; omega
  have := U.prefixLength_add_le hlt.le hj
  omega

/-- Let the boundaries `q` and `q'` lie, in the words of a solution, at the positions of the two
end-points of an item `hₖ` carrying a one-letter word, in the sense of the boundary equations of
`(k, μ, q)` and `(k + 1, μ, q')` (`TauCeti.GenEq.Solution.prefixLength_boundary`). Then `q` and
`q'` are adjacent. -/
theorem adjacent_of_length_word_eq_one_of_prefixLength_eq {k : Fin Ω.numItems}
    (hk : (U.word k).length = 1) {μ : Fin Ω.numBases} {q q' : Fin (Ω.numItems + 1)}
    (e : if Ω.sign μ = Ω.sign (Ω.dual μ) then
        U.prefixLength k.castSucc + U.prefixLength (Ω.left (Ω.dual μ)) =
          U.prefixLength q + U.prefixLength (Ω.left μ)
      else
        U.prefixLength k.castSucc + U.prefixLength q =
          U.prefixLength (Ω.right (Ω.dual μ)) + U.prefixLength (Ω.left μ))
    (e' : if Ω.sign μ = Ω.sign (Ω.dual μ) then
        U.prefixLength k.succ + U.prefixLength (Ω.left (Ω.dual μ)) =
          U.prefixLength q' + U.prefixLength (Ω.left μ)
      else
        U.prefixLength k.succ + U.prefixLength q' =
          U.prefixLength (Ω.right (Ω.dual μ)) + U.prefixLength (Ω.left μ)) :
    (q : ℕ) + 1 = q' ∨ (q' : ℕ) + 1 = q := by
  have hsucc := U.prefixLength_succ k
  simp only [Fin.val_castSucc, Fin.val_succ] at e e'
  -- The prefix lengths at `q` and `q'` differ by one, which forces adjacent boundaries.
  split_ifs at e e'
  · exact Or.inl (U.eq_add_one_of_prefixLength_eq q'.is_le (by omega)).symm
  · exact Or.inr (U.eq_add_one_of_prefixLength_eq q.is_le (by omega)).symm

include U in
private theorem connections_adjacent (b : Fin Ω.numItems × (A × Bool)) (hb : b ∈ Ω.constBases)
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) (hc : c ∈ Ω.connections)
    (c' : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) (hc' : c' ∈ Ω.connections)
    (hμ : c.2.1 = c'.2.1) (hp : c.1 = b.1.castSucc) (hp' : c'.1 = b.1.succ) :
    (c.2.2 : ℕ) + 1 = c'.2.2 ∨ (c'.2.2 : ℕ) + 1 = c.2.2 := by
  obtain ⟨p, μ, q⟩ := c
  obtain ⟨p', μ', q'⟩ := c'
  obtain rfl : μ = μ' := hμ
  simp only at hp hp' ⊢
  subst hp hp'
  exact U.adjacent_of_length_word_eq_one_of_prefixLength_eq
    (by rw [U.word_of_mem_constBases hb, List.length_singleton]) (U.prefixLength_boundary hc)
    (U.prefixLength_boundary hc')

include U in
/-- **Kharlampovich–Myasnikov, Lemma 12(1).** A generalised equation with a solution is formally
consistent. -/
theorem isFormallyConsistent : Ω.IsFormallyConsistent :=
  ⟨U.disjoint_of_sign_ne, U.connections_monotone_or_antitone, U.eq_of_left_eq, U.label_eq,
    U.connections_adjacent⟩

end Solution

/-! ### Boundary equations under a solution

For a boundary `p` of a variable base `μ` and a boundary `q` of `Δ(μ)`, the boundary equation of
the triple `(p, μ, q)` makes sense whether or not `(p, μ, q)` is a boundary connection of `Ω`.
Under a solution `U`, its two sides are factors of the words of `μ` and `Δ(μ)`, so it holds
exactly when `p` and `q` lie at the same position of these words. -/

namespace Solution

variable {Ω} (U : Ω.Solution) {p : Fin (Ω.numItems + 1)} {μ : Fin Ω.numBases}
  {q : Fin (Ω.numItems + 1)}

/-- Under a solution, the left side `h[α(μ), p]` of the boundary equation of `(p, μ, q)` is
reduced as written for `p ≤ β(μ)`: it is a prefix of the word of `μ`. -/
theorem isReduced_substituteVars_boundaryEquation_fst (hp : p ≤ Ω.right μ) :
    FreeGroup.IsReduced (substituteVars U.word (Ω.boundaryEquation (p, μ, q)).1) := by
  rw [boundaryEquation_fst]
  exact U.isReduced_substituteVars_segment_of_le μ le_rfl hp

/-- Under a solution, the right side of the boundary equation of `(p, μ, q)` is reduced as
written for a boundary `q` of `Δ(μ)`: it is a factor of the word of `Δ(μ)`, or the formal inverse
of one. -/
theorem isReduced_substituteVars_boundaryEquation_snd (hq₁ : Ω.left (Ω.dual μ) ≤ q)
    (hq₂ : q ≤ Ω.right (Ω.dual μ)) :
    FreeGroup.IsReduced (substituteVars U.word (Ω.boundaryEquation (p, μ, q)).2) := by
  by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ)
  · rw [Ω.boundaryEquation_snd_of_sign_eq (c := (p, μ, q)) hs]
    exact U.isReduced_substituteVars_segment_of_le _ le_rfl hq₂
  · rw [Ω.boundaryEquation_snd_of_sign_ne (c := (p, μ, q)) hs,
      isReduced_substituteVars_segment_iff]
    exact U.isReduced_substituteVars_segment_of_le _ hq₁ le_rfl

/-- Under a solution and for `p ≤ β(μ)`, the boundary equation of `(p, μ, q)` holds letter by
letter exactly when its two sides have the same length: `|U[α(μ), p]| = |U[α(Δμ), q]|` when
`ε(μ) = ε(Δμ)`, and `|U[α(μ), p]| = |U[q, β(Δμ)]|` otherwise. For a boundary `q` of `Δ(μ)`, this
says that `p` and `q` lie at the same position of the words of `μ` and `Δ(μ)`, counted from the
left end of both when `ε(μ) = ε(Δμ)` and from the right end of `Δ(μ)` otherwise. -/
theorem substituteVars_boundaryEquation_eq_iff (hp : p ≤ Ω.right μ) :
    substituteVars U.word (Ω.boundaryEquation (p, μ, q)).1 =
        substituteVars U.word (Ω.boundaryEquation (p, μ, q)).2 ↔
      U.prefixLength p - U.prefixLength (Ω.left μ) =
        if Ω.sign μ = Ω.sign (Ω.dual μ) then
          U.prefixLength q - U.prefixLength (Ω.left (Ω.dual μ))
        else U.prefixLength (Ω.right (Ω.dual μ)) - U.prefixLength q := by
  -- The left side is a prefix of the word of `μ`, which is as long as the word of `Δ(μ)`.
  have h₁ : substituteVars U.word (Ω.segment (Ω.left μ) p true) <+:
      substituteVars U.word (Ω.segment (Ω.left μ) (Ω.right μ) true) :=
    (Ω.segment_prefix_segment hp).flatMap _
  have e := U.prefixLength_right_add_prefixLength_left_dual μ
  have l₁ := U.length_substituteVars_segment_eq_sub true (Ω.left μ) p
  have lμ := U.length_substituteVars_segment_eq_sub true (Ω.left μ) (Ω.right μ)
  have hΔ := U.prefixLength_mono (Ω.left_lt_right (Ω.dual μ)).le
  have hlen := h₁.length_le
  rw [boundaryEquation_fst]
  split_ifs with hs
  · rw [Ω.boundaryEquation_snd_of_sign_eq (c := (p, μ, q)) hs]
    dsimp only
    have l₂ := U.length_substituteVars_segment_eq_sub true (Ω.left (Ω.dual μ)) q
    refine ⟨fun h => by have := congrArg List.length h; omega, fun h => ?_⟩
    rcases le_or_gt q (Ω.right (Ω.dual μ)) with hq | hq
    · -- Both sides are prefixes of the word of `μ = Δ(μ)` of the same length.
      have h₂ : substituteVars U.word (Ω.segment (Ω.left (Ω.dual μ)) q true) <+:
          substituteVars U.word (Ω.segment (Ω.left μ) (Ω.right μ) true) := by
        rw [U.substituteVars_segment_eq_of_sign_eq hs]
        exact (Ω.segment_prefix_segment hq).flatMap _
      exact (List.prefix_of_prefix_length_le h₁ h₂ (by omega)).eq_of_length (by omega)
    · -- The right side is longer than the word of `Δ(μ)`.
      have := U.prefixLength_lt hq q.is_le
      omega
  · rw [Ω.boundaryEquation_snd_of_sign_ne (c := (p, μ, q)) hs]
    dsimp only
    have l₂ := U.length_substituteVars_segment_eq_sub false q (Ω.right (Ω.dual μ))
    refine ⟨fun h => by have := congrArg List.length h; omega, fun h => ?_⟩
    rcases le_or_gt (Ω.left (Ω.dual μ)) q with hq | hq
    · -- Both sides are prefixes of the word of `μ = Δ(μ)⁻¹` of the same length.
      have h₂ : substituteVars U.word (Ω.segment q (Ω.right (Ω.dual μ)) false) <+:
          substituteVars U.word (Ω.segment (Ω.left μ) (Ω.right μ) true) := by
        rw [segment_false, substituteVars_invRev, U.substituteVars_segment_eq_invRev_of_sign_ne hs]
        exact (((Ω.segment_suffix_segment hq).flatMap _).map _).reverse
      exact (List.prefix_of_prefix_length_le h₁ h₂ (by omega)).eq_of_length (by omega)
    · -- The right side is longer than the word of `Δ(μ)`.
      have := U.prefixLength_lt hq (Ω.left (Ω.dual μ)).is_le
      omega

/-- Under a solution, the boundary equation of the dual triple `(q, Δ(μ), p)` holds exactly when
the boundary equation of `(p, μ, q)` holds, for a boundary `p` of `μ` and a boundary `q` of
`Δ(μ)`: the words of `μ` and `Δ(μ)` have the same length. -/
theorem substituteVars_boundaryEquation_dual_eq_iff (hp₁ : Ω.left μ ≤ p) (hp₂ : p ≤ Ω.right μ)
    (hq₁ : Ω.left (Ω.dual μ) ≤ q) (hq₂ : q ≤ Ω.right (Ω.dual μ)) :
    substituteVars U.word (Ω.boundaryEquation (q, Ω.dual μ, p)).1 =
        substituteVars U.word (Ω.boundaryEquation (q, Ω.dual μ, p)).2 ↔
      substituteVars U.word (Ω.boundaryEquation (p, μ, q)).1 =
        substituteVars U.word (Ω.boundaryEquation (p, μ, q)).2 := by
  rw [U.substituteVars_boundaryEquation_eq_iff hq₂, U.substituteVars_boundaryEquation_eq_iff hp₂]
  have e := U.prefixLength_right_add_prefixLength_left_dual μ
  have m₁ := U.prefixLength_mono hp₁
  have m₂ := U.prefixLength_mono hp₂
  have m₃ := U.prefixLength_mono hq₁
  have m₄ := U.prefixLength_mono hq₂
  simp only [Ω.dual_involutive μ, eq_comm (a := Ω.sign (Ω.dual μ))]
  split_ifs <;> omega

end Solution

/-! ### The empty generalised equation -/

/-- The generalised equation with no items and no bases has exactly one solution, the empty
tuple. -/
instance : Unique (empty : GenEq A).Solution where
  default := Solution.ofNumBasesEqZero rfl rfl Fin.elim0 (fun k => k.elim0) fun k => k.elim0
  uniq _ := Solution.ext (funext fun k => k.elim0)

/-! ### Examples -/

/-- The generalised equation of Kharlampovich–Myasnikov, Fig. 2, read off a cancellation tree of
the Malcev equation `[x, y][b, a] = 1` over `F(a, b)`, with `a = 0` and `b = 1`. Numbering the
items `h₁, …, h₁₀` as in the source, its basic equations are `h₁ = h₇`, `h₂ = h₈`, `h₅ = h₆`,
`h₁h₂h₃h₄ = h₆h₇` and `h₅ = h₈h₉h₁₀`, and its coefficient equations are `h₃ = b`, `h₄ = a`,
`h₉ = a` and `h₁₀ = b`. -/
private abbrev malcevExample : GenEq (Fin 2) where
  numItems := 10
  numBases := 10
  left := ![0, 6, 1, 7, 4, 5, 0, 5, 4, 7]
  right := ![1, 7, 2, 8, 5, 6, 4, 7, 5, 10]
  left_lt_right := by decide
  sign := fun _ => true
  dual := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8]
  dual_involutive := by unfold Function.Involutive; decide
  constBases := {(2, (1, true)), (3, (0, true)), (8, (0, true)), (9, (1, true))}
  connections := ∅
  bounds_of_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)
  dual_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)

/-- A solution of the generalised equation of Fig. 2: `h₁ = h₇ = ba`, `h₂ = h₈ = b`,
`h₅ = h₆ = bab`, together with the letters `h₃ = b`, `h₄ = a`, `h₉ = a` and `h₁₀ = b`. Both sides
of `h₁h₂h₃h₄ = h₆h₇` become the reduced word `babba`. -/
private def malcevSolution : malcevExample.Solution where
  word := ![[(1, true), (0, true)], [(1, true)], [(1, true)], [(0, true)],
    [(1, true), (0, true), (1, true)], [(1, true), (0, true), (1, true)], [(1, true), (0, true)],
    [(1, true)], [(0, true)], [(1, true)]]
  isReduced_word := by unfold FreeGroup.IsReduced; decide
  word_ne_nil := by decide
  isReduced_subst := (forall_mem_equations _).2
    ⟨by unfold FreeGroup.IsReduced; simp only [basicEquation_fst, basicEquation_snd, segment_true]
        decide,
     by unfold FreeGroup.IsReduced; simp only [coeffEquation_fst, coeffEquation_snd]; decide,
     fun _ hc => absurd hc (Finset.notMem_empty _)⟩
  subst_eq := (forall_mem_equations _).2
    ⟨by simp only [basicEquation_fst, basicEquation_snd, segment_true]; decide,
     by simp only [coeffEquation_fst, coeffEquation_snd]; decide,
     fun _ hc => absurd hc (Finset.notMem_empty _)⟩

/-- The generalised equation of Fig. 2 is formally consistent, since it has a solution. -/
example : malcevExample.IsFormallyConsistent := malcevSolution.isFormallyConsistent

/-- The generalised equation with the single basic equation `h₁h₂ = h₃`. -/
private abbrev cancelExample : GenEq (Fin 2) where
  numItems := 3
  numBases := 2
  left := ![0, 2]
  right := ![2, 3]
  left_lt_right := by decide
  sign := fun _ => true
  dual := ![1, 0]
  dual_involutive := by unfold Function.Involutive; decide
  constBases := ∅
  connections := ∅
  bounds_of_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)
  dual_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)

/-- The assignment `h₁ = a`, `h₂ = a⁻¹b`, `h₃ = b`, with `a = 0` and `b = 1`. -/
private def cancelWord : Fin 3 → List (Fin 2 × Bool) :=
  ![[(0, true)], [(0, false), (1, true)], [(1, true)]]

/-- The assignment `h₁ = a`, `h₂ = a⁻¹b`, `h₃ = b` is not a solution of `h₁h₂ = h₃`: the word
`a a⁻¹ b` is not reduced as written and differs from `b`. -/
example (U : cancelExample.Solution) : U.word ≠ cancelWord := by
  intro hU
  have h := U.subst_eq _ (cancelExample.basicEquation_mem_equations 0)
  rw [hU, basicEquation_fst, basicEquation_snd] at h
  simp only [segment_true] at h
  revert h
  decide

/-- The assignment `h₁ = a`, `h₂ = a⁻¹b`, `h₃ = b` is a solution of `h₁h₂ = h₃` in the group
`F(a, b)`, that is, a point of the system `Ω*`. -/
example : (fun k => FreeGroup.mk (cancelWord k)) ∈
    V (MonoidHom.id (FreeGroup (Fin 2))) cancelExample.toSystem := by
  rw [mem_V_toSystem_iff, forall_mem_equations]
  refine ⟨by simp only [basicEquation_fst, basicEquation_snd, segment_true]; decide,
    fun _ hb => absurd hb (Finset.notMem_empty _),
    fun _ hc => absurd hc (Finset.notMem_empty _)⟩

/-- The generalised equation with the single basic equation `h₁ = h₂`. -/
private abbrev equalExample : GenEq A where
  numItems := 2
  numBases := 2
  left := ![0, 1]
  right := ![1, 2]
  left_lt_right := by decide
  sign := fun _ => true
  dual := ![1, 0]
  dual_involutive := by unfold Function.Involutive; decide
  constBases := ∅
  connections := ∅
  bounds_of_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)
  dual_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)

/-- Every nonempty reduced word `u` gives the solution `h₁ = h₂ = u` of the generalised equation
`h₁ = h₂`: the tuple `(u, u)` is a point of `Ω*`, and both sides of the equation are the reduced
word `u`. -/
example {u : List (A × Bool)} (hu : FreeGroup.IsReduced u) (hu' : u ≠ []) :
    ∃ U : (equalExample (A := A)).Solution, ∀ k, U.word k = u := by
  have h₀ : (equalExample (A := A)).segment 0 1 true = [(Sum.inl 0, true)] :=
    equalExample.segment_succ 0 true
  have h₁ : (equalExample (A := A)).segment 1 2 true = [(Sum.inl 1, true)] :=
    equalExample.segment_succ 1 true
  have hsub : ∀ e ∈ (equalExample (A := A)).equations,
      substituteVars (fun _ => u) e.1 = u ∧ substituteVars (fun _ => u) e.2 = u := by
    refine (forall_mem_equations _).2 ⟨?_, by simp, by simp⟩
    rw [Fin.forall_fin_two]
    simp [h₀, h₁, substituteVars_singleton_inl]
  refine ⟨Solution.ofMemV (fun _ => u) (fun _ => hu) (fun _ => hu')
    (fun e he => by rw [(hsub e he).1, (hsub e he).2]; exact ⟨hu, hu⟩) ?_,
    fun k => congrFun (Solution.ofMemV_word ..) k⟩
  refine (mem_V_toSystem_iff _).2 fun e he => ?_
  rw [MonoidHom.coe_id, Function.id_comp, ← mk_substituteVars, ← mk_substituteVars,
    (hsub e he).1, (hsub e he).2]

end GenEq

end TauCeti
