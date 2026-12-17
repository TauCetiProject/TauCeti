/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.GenEq.Solution
import Mathlib.Data.Fin.VecNotation

/-!
# Tied boundaries of a generalised equation

A boundary `p` of a variable base `μ` of a generalised equation `Ω` is *`μ`-tied* to a boundary
`q` of the dual base `Δ(μ)` when `(p, μ, q)` is a boundary connection (Kharlampovich–Myasnikov,
§5.1, ET2 and ET4). It is convenient to extend this to the end-points of `μ`, as the source does
for the removal of a lonely base: `α(μ)` is tied to `α(Δμ)` and `β(μ)` to `β(Δμ)` when
`ε(μ) = ε(Δμ)`, and `α(μ)` is tied to `β(Δμ)` and `β(μ)` to `α(Δμ)` otherwise.

In a formally consistent generalised equation a boundary of `μ` is tied to at most one boundary,
and the tie is strictly increasing when `ε(μ) = ε(Δμ)` and strictly decreasing otherwise. The
source states the weak monotonicity (Definition 10(2)); the tie is strict because the dual
connections are monotone as well. This is what makes the transfer of a base (ET2) and the removal
of a lonely base (ET4) well defined: the boundaries of `μ` cut `Δ(μ)` into consecutive nonempty
segments.

## Main definitions

* `TauCeti.GenEq.IsTiedTo`: the boundary `p` of `μ` is tied to the boundary `q` of `Δ(μ)`, with a
  `Decidable` instance.
* `TauCeti.GenEq.tiedBoundary`: the boundary of `Δ(μ)` to which a boundary of `μ` is tied.
* `TauCeti.GenEq.tiedSegment`: the *matched word* of an item of `μ`, the word of the segment of
  `Δ(μ)` between the boundaries tied to its end-points, inverted when `ε(μ) ≠ ε(Δμ)`.

## Main results

* `TauCeti.GenEq.IsTiedTo.dual`: ties are symmetric under passing to the dual base.
* `TauCeti.GenEq.IsFormallyConsistent.isTiedTo_unique`: in a formally consistent generalised
  equation a boundary is tied to at most one boundary.
* `TauCeti.GenEq.IsFormallyConsistent.lt_of_isTiedTo_of_sign_eq`,
  `TauCeti.GenEq.IsFormallyConsistent.lt_of_isTiedTo_of_sign_ne`: the tie is strictly increasing
  for dual bases of equal signs and strictly decreasing for dual bases of opposite signs.
* `TauCeti.GenEq.IsFormallyConsistent.strictMonoOn_tiedBoundary_of_sign_eq`,
  `TauCeti.GenEq.IsFormallyConsistent.strictAntiOn_tiedBoundary_of_sign_ne`,
  `TauCeti.GenEq.IsFormallyConsistent.injOn_tiedBoundary`: monotonicity and injectivity of
  `tiedBoundary μ` on the tied boundaries of `μ`.
* `TauCeti.GenEq.IsFormallyConsistent.lift_mk_segment_eq_of_isTiedTo_of_sign_eq`,
  `TauCeti.GenEq.IsFormallyConsistent.lift_mk_segment_eq_inv_of_isTiedTo_of_sign_ne`: any group
  assignment satisfying the equations of `μ` identifies each segment between tied boundaries of `μ`
  with the corresponding segment of `Δ(μ)` (or its inverse).
* `TauCeti.GenEq.Solution.substituteVars_segment_eq_of_isTiedTo_of_sign_eq`,
  `TauCeti.GenEq.Solution.substituteVars_segment_eq_invRev_of_isTiedTo_of_sign_ne`: the same
  identification as reduced words under a graphical solution.
* `TauCeti.GenEq.min_tiedBoundary_lt_right_dual` shows that the minimum of the two tied
  boundaries lies strictly before the end of the dual base, even without formal consistency.
* `TauCeti.GenEq.IsFormallyConsistent.tiedSegment_of_sign_eq`,
  `TauCeti.GenEq.IsFormallyConsistent.tiedSegment_of_sign_ne`,
  `TauCeti.GenEq.IsFormallyConsistent.tiedSegment_ne_nil`,
  `TauCeti.GenEq.isReduced_substituteVars_tiedSegment`: for an item of `μ` whose end-points are
  tied, in a formally consistent generalised equation, the matched word is the nonempty word
  `h[b(k), b(k + 1)]` or `h[b(k + 1), b(k)]⁻¹`, a factor of the word of `Δ(μ)` or the formal
  inverse of one.
* `TauCeti.GenEq.Solution.prefixLength_of_isTiedTo`: a tie `(p, q)` of `μ` as an identity between
  the positions of `p` and `q` in the words of a solution.
* `TauCeti.GenEq.Solution.adjacent_of_length_word_eq_one_of_isTiedTo`,
  `TauCeti.GenEq.Solution.adjacent_of_mem_constBases`: under a solution, the boundaries to which
  the two end-points of an item with a one-letter word, for instance a constant item, are tied
  through the same base are adjacent. For a constant item and ties by boundary connections this is
  condition 5 of formal consistency (Definition 10(5)).

## References

* O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
  (2005), §4.1, Definition 10, and §5.1, ET2 and ET4.
-/

public section

namespace TauCeti

namespace GenEq

variable {A : Type*} (Ω : GenEq A)

/-- The boundary `p` of the variable base `μ` is tied to the boundary `q` of `Δ(μ)`: either
`(p, μ, q)` is a boundary connection, or `p` is an end-point of `μ` and `q` is the corresponding
end-point of `Δ(μ)`, that is the end-point on the same side when `ε(μ) = ε(Δμ)` and on the
opposite side otherwise. -/
def IsTiedTo (μ : Fin Ω.numBases) (p q : Fin (Ω.numItems + 1)) : Prop :=
  (p, μ, q) ∈ Ω.connections ∨
    (p = Ω.left μ ∧ q = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.left (Ω.dual μ)
      else Ω.right (Ω.dual μ)) ∨
    (p = Ω.right μ ∧ q = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.right (Ω.dual μ)
      else Ω.left (Ω.dual μ))

/-- A boundary is tied through a boundary connection, or as an end-point of the base to the
corresponding end-point of the dual base. -/
theorem isTiedTo_iff {μ : Fin Ω.numBases} {p q : Fin (Ω.numItems + 1)} :
    Ω.IsTiedTo μ p q ↔ (p, μ, q) ∈ Ω.connections ∨
      (p = Ω.left μ ∧ q = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.left (Ω.dual μ)
        else Ω.right (Ω.dual μ)) ∨
      (p = Ω.right μ ∧ q = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.right (Ω.dual μ)
        else Ω.left (Ω.dual μ)) :=
  Iff.rfl

/-- Whether a boundary of `μ` is tied to a boundary of `Δ(μ)` is decidable. -/
instance (μ : Fin Ω.numBases) (p q : Fin (Ω.numItems + 1)) : Decidable (Ω.IsTiedTo μ p q) :=
  decidable_of_iff _ Ω.isTiedTo_iff.symm

variable {Ω} {μ : Fin Ω.numBases} {p p' q q' : Fin (Ω.numItems + 1)}

/-- A boundary connection is a tie. -/
@[grind →]
theorem isTiedTo_of_mem_connections (hc : (p, μ, q) ∈ Ω.connections) : Ω.IsTiedTo μ p q :=
  Or.inl hc

/-- Away from the end-points of `μ`, a boundary is tied exactly through a boundary connection. -/
@[grind =>]
theorem isTiedTo_iff_mem_connections (hp₁ : p ≠ Ω.left μ) (hp₂ : p ≠ Ω.right μ) :
    Ω.IsTiedTo μ p q ↔ (p, μ, q) ∈ Ω.connections := by
  simp [isTiedTo_iff, hp₁, hp₂]

/-- The initial boundary of `μ` is tied exactly to the initial boundary of `Δ(μ)` when
`ε(μ) = ε(Δμ)`, and exactly to its terminal boundary otherwise. -/
@[simp, grind =]
theorem isTiedTo_left_iff : Ω.IsTiedTo μ (Ω.left μ) q ↔
    q = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.left (Ω.dual μ) else Ω.right (Ω.dual μ) := by
  refine ⟨?_, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
  exacts [absurd (Ω.bounds_of_mem_connections _ h).1 (lt_irrefl _), h,
    absurd h (Ω.left_lt_right μ).ne]

/-- The initial boundary of `μ` is tied to the corresponding end-point of `Δ(μ)`: its initial
boundary when `ε(μ) = ε(Δμ)`, and its terminal boundary otherwise. -/
theorem isTiedTo_left : Ω.IsTiedTo μ (Ω.left μ)
    (if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.left (Ω.dual μ) else Ω.right (Ω.dual μ)) :=
  isTiedTo_left_iff.2 rfl

/-- The terminal boundary of `μ` is tied exactly to the terminal boundary of `Δ(μ)` when
`ε(μ) = ε(Δμ)`, and exactly to its initial boundary otherwise. -/
@[simp, grind =]
theorem isTiedTo_right_iff : Ω.IsTiedTo μ (Ω.right μ) q ↔
    q = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.right (Ω.dual μ) else Ω.left (Ω.dual μ) := by
  refine ⟨?_, fun h => Or.inr (Or.inr ⟨rfl, h⟩)⟩
  rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
  exacts [absurd (Ω.bounds_of_mem_connections _ h).2.1 (lt_irrefl _),
    absurd h (Ω.left_lt_right μ).ne', h]

/-- The terminal boundary of `μ` is tied to the corresponding end-point of `Δ(μ)`: its terminal
boundary when `ε(μ) = ε(Δμ)`, and its initial boundary otherwise. -/
theorem isTiedTo_right : Ω.IsTiedTo μ (Ω.right μ)
    (if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.right (Ω.dual μ) else Ω.left (Ω.dual μ)) :=
  isTiedTo_right_iff.2 rfl

/-- A tied boundary of `μ` is not to the left of `μ`. -/
@[grind →]
theorem IsTiedTo.left_le (h : Ω.IsTiedTo μ p q) : Ω.left μ ≤ p := by
  rcases h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [(Ω.bounds_of_mem_connections _ h).1.le, le_rfl, (Ω.left_lt_right μ).le]

/-- A tied boundary of `μ` is not to the right of `μ`. -/
@[grind →]
theorem IsTiedTo.le_right (h : Ω.IsTiedTo μ p q) : p ≤ Ω.right μ := by
  rcases h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [(Ω.bounds_of_mem_connections _ h).2.1.le, (Ω.left_lt_right μ).le, le_rfl]

/-- Ties are symmetric: if `p` is `μ`-tied to `q`, then `q` is `Δ(μ)`-tied to `p`. -/
theorem IsTiedTo.dual (h : Ω.IsTiedTo μ p q) : Ω.IsTiedTo (Ω.dual μ) q p := by
  rw [isTiedTo_iff, Ω.dual_involutive μ]
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (Ω.dual_mem_connections _ h)
  all_goals by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ) <;> simp [hs, eq_comm]

/-- The boundary `q` is `Δ(μ)`-tied to `p` exactly when `p` is `μ`-tied to `q`. -/
theorem isTiedTo_dual_iff : Ω.IsTiedTo (Ω.dual μ) q p ↔ Ω.IsTiedTo μ p q :=
  ⟨fun h => Ω.dual_involutive μ ▸ h.dual, IsTiedTo.dual⟩

/-- A boundary of `μ` is tied to the initial boundary of `Δ(μ)` exactly when it is the initial
boundary of `μ` and `ε(μ) = ε(Δμ)`, or the terminal boundary of `μ` and `ε(μ) ≠ ε(Δμ)`. -/
@[grind =]
theorem isTiedTo_left_dual_iff : Ω.IsTiedTo μ p (Ω.left (Ω.dual μ)) ↔
    p = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.left μ else Ω.right μ := by
  rw [← isTiedTo_dual_iff, isTiedTo_left_iff, Ω.dual_involutive μ]
  grind

/-- A boundary of `μ` is tied to the terminal boundary of `Δ(μ)` exactly when it is the terminal
boundary of `μ` and `ε(μ) = ε(Δμ)`, or the initial boundary of `μ` and `ε(μ) ≠ ε(Δμ)`. -/
@[grind =]
theorem isTiedTo_right_dual_iff : Ω.IsTiedTo μ p (Ω.right (Ω.dual μ)) ↔
    p = if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.right μ else Ω.left μ := by
  rw [← isTiedTo_dual_iff, isTiedTo_right_iff, Ω.dual_involutive μ]
  grind

/-- A boundary to which a boundary of `μ` is tied is not to the left of `Δ(μ)`. -/
@[grind →]
theorem IsTiedTo.left_dual_le (h : Ω.IsTiedTo μ p q) : Ω.left (Ω.dual μ) ≤ q :=
  h.dual.left_le

/-- A boundary to which a boundary of `μ` is tied is not to the right of `Δ(μ)`. -/
@[grind →]
theorem IsTiedTo.le_right_dual (h : Ω.IsTiedTo μ p q) : q ≤ Ω.right (Ω.dual μ) :=
  h.dual.le_right

/-- In a formally consistent generalised equation a boundary of `μ` is tied to at most one
boundary of `Δ(μ)`. -/
@[grind →]
theorem IsFormallyConsistent.isTiedTo_unique (hΩ : Ω.IsFormallyConsistent)
    (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p q') : q = q' := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have h₁ := hΩ.connections_monotone_or_antitone _ h _ h' rfl le_rfl
      have h₂ := hΩ.connections_monotone_or_antitone _ h' _ h rfl le_rfl
      grind
    · exact absurd (Ω.bounds_of_mem_connections _ h).1 (lt_irrefl _)
    · exact absurd (Ω.bounds_of_mem_connections _ h).2.1 (lt_irrefl _)
  · exact (isTiedTo_left_iff.1 h').symm
  · exact (isTiedTo_right_iff.1 h').symm

/-- In a formally consistent generalised equation the ties of a base `μ` with `ε(μ) = ε(Δμ)` are
strictly increasing. -/
@[grind =>]
theorem IsFormallyConsistent.lt_of_isTiedTo_of_sign_eq (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q')
    (hp : p < p') : q < q' := by
  have hne : q ≠ q' := fun hq => hp.ne (hΩ.isTiedTo_unique h.dual (hq ▸ h'.dual))
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h₁ := hΩ.connections_monotone_or_antitone _ h _ h' rfl hp.le
    grind
  all_goals grind [left_lt_right]

/-- In a formally consistent generalised equation the ties of a base `μ` with `ε(μ) ≠ ε(Δμ)` are
strictly decreasing. -/
@[grind =>]
theorem IsFormallyConsistent.lt_of_isTiedTo_of_sign_ne (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q')
    (hp : p < p') : q' < q := by
  have hne : q ≠ q' := fun hq => hp.ne (hΩ.isTiedTo_unique h.dual (hq ▸ h'.dual))
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h₁ := hΩ.connections_monotone_or_antitone _ h _ h' rfl hp.le
    grind
  all_goals grind [left_lt_right]

variable (Ω) in
/-- The boundary of `Δ(μ)` to which the boundary `p` of `μ` is tied; the boundary `p` itself if
`p` is not tied. -/
def tiedBoundary (μ : Fin Ω.numBases) (p : Fin (Ω.numItems + 1)) : Fin (Ω.numItems + 1) :=
  if h : ∃ q, Ω.IsTiedTo μ p q then Fin.find (Ω.IsTiedTo μ p) h else p

/-- A boundary of `μ` is tied to `tiedBoundary μ p` exactly when it is tied to some boundary. -/
@[simp]
theorem isTiedTo_tiedBoundary_iff :
    Ω.IsTiedTo μ p (Ω.tiedBoundary μ p) ↔ ∃ q, Ω.IsTiedTo μ p q := by
  refine ⟨fun h => ⟨_, h⟩, fun h => ?_⟩
  rw [tiedBoundary, dite_eq_left h]
  exact Fin.find_spec h

/-- A boundary of `μ` that is tied to some boundary is tied to `tiedBoundary μ p`. -/
theorem IsTiedTo.isTiedTo_tiedBoundary (h : Ω.IsTiedTo μ p q) :
    Ω.IsTiedTo μ p (Ω.tiedBoundary μ p) :=
  isTiedTo_tiedBoundary_iff.2 ⟨q, h⟩

grind_pattern IsTiedTo.isTiedTo_tiedBoundary => Ω.IsTiedTo μ p q, Ω.tiedBoundary μ p

/-- A boundary of `μ` that is not tied is its own `tiedBoundary`. -/
theorem tiedBoundary_of_not_exists (h : ¬ ∃ q, Ω.IsTiedTo μ p q) : Ω.tiedBoundary μ p = p :=
  dite_eq_right h

/-- The initial boundary of `μ` is tied to the initial boundary of `Δ(μ)` when `ε(μ) = ε(Δμ)`, and
to its terminal boundary otherwise. -/
@[simp, grind =]
theorem tiedBoundary_left : Ω.tiedBoundary μ (Ω.left μ) =
    if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.left (Ω.dual μ) else Ω.right (Ω.dual μ) :=
  isTiedTo_left_iff.1 isTiedTo_left.isTiedTo_tiedBoundary

/-- The terminal boundary of `μ` is tied to the terminal boundary of `Δ(μ)` when `ε(μ) = ε(Δμ)`,
and to its initial boundary otherwise. -/
@[simp, grind =]
theorem tiedBoundary_right : Ω.tiedBoundary μ (Ω.right μ) =
    if Ω.sign μ = Ω.sign (Ω.dual μ) then Ω.right (Ω.dual μ) else Ω.left (Ω.dual μ) :=
  isTiedTo_right_iff.1 isTiedTo_right.isTiedTo_tiedBoundary

/-- In a formally consistent generalised equation, `tiedBoundary` is the boundary to which a
tied boundary is tied. -/
@[grind =>]
theorem IsFormallyConsistent.tiedBoundary_eq (hΩ : Ω.IsFormallyConsistent)
    (h : Ω.IsTiedTo μ p q) : Ω.tiedBoundary μ p = q :=
  hΩ.isTiedTo_unique h.isTiedTo_tiedBoundary h

/-- In a formally consistent generalised equation `tiedBoundary μ` is strictly increasing on the
tied boundaries of a base `μ` with `ε(μ) = ε(Δμ)`. -/
theorem IsFormallyConsistent.strictMonoOn_tiedBoundary_of_sign_eq (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) :
    StrictMonoOn (Ω.tiedBoundary μ) {p | ∃ q, Ω.IsTiedTo μ p q} := fun _ hp _ hp' =>
  hΩ.lt_of_isTiedTo_of_sign_eq hs (isTiedTo_tiedBoundary_iff.2 hp) (isTiedTo_tiedBoundary_iff.2 hp')

/-- In a formally consistent generalised equation `tiedBoundary μ` is strictly decreasing on the
tied boundaries of a base `μ` with `ε(μ) ≠ ε(Δμ)`. -/
theorem IsFormallyConsistent.strictAntiOn_tiedBoundary_of_sign_ne (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) :
    StrictAntiOn (Ω.tiedBoundary μ) {p | ∃ q, Ω.IsTiedTo μ p q} := fun _ hp _ hp' =>
  hΩ.lt_of_isTiedTo_of_sign_ne hs (isTiedTo_tiedBoundary_iff.2 hp) (isTiedTo_tiedBoundary_iff.2 hp')

/-- In a formally consistent generalised equation the ties of a base `μ` with `ε(μ) = ε(Δμ)`
preserve `≤`. -/
theorem IsFormallyConsistent.le_of_isTiedTo_of_sign_eq (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q')
    (hp : p ≤ p') : q ≤ q' := by
  rcases hp.eq_or_lt with rfl | hp
  · exact (hΩ.isTiedTo_unique h h').le
  · exact (hΩ.lt_of_isTiedTo_of_sign_eq hs h h' hp).le

/-- In a formally consistent generalised equation the ties of a base `μ` with `ε(μ) ≠ ε(Δμ)`
reverse `≤`. -/
theorem IsFormallyConsistent.le_of_isTiedTo_of_sign_ne (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q')
    (hp : p ≤ p') : q' ≤ q := by
  rcases hp.eq_or_lt with rfl | hp
  · exact (hΩ.isTiedTo_unique h' h).le
  · exact (hΩ.lt_of_isTiedTo_of_sign_ne hs h h' hp).le

/-- In a formally consistent generalised equation `tiedBoundary μ` is injective on the tied
boundaries of `μ`. -/
theorem IsFormallyConsistent.injOn_tiedBoundary (hΩ : Ω.IsFormallyConsistent) :
    Set.InjOn (Ω.tiedBoundary μ) {p | ∃ q, Ω.IsTiedTo μ p q} := by
  by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ)
  · exact (hΩ.strictMonoOn_tiedBoundary_of_sign_eq hs).injOn
  · exact (hΩ.strictAntiOn_tiedBoundary_of_sign_ne hs).injOn

/-! ### Segments between tied boundaries -/

section Segments

open FreeGroup (substituteVars mk_substituteVars)

/-- If a group assignment satisfies the basic equation of `μ` and the boundary equation of
`(p, μ, q)` (when `(p, μ, q)` is a boundary connection), and `ε(μ) = ε(Δμ)`, then for every tie
`(p, q)` of `μ` the prefix `h[α(μ), p]` evaluates to `h[α(Δμ), q]`. -/
theorem IsTiedTo.lift_mk_segment_left_of_sign_eq {H : Type*} [Group H]
    {f : Fin Ω.numItems ⊕ A → H} (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q)
    (hb : FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).1) =
      FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).2))
    (hc : (p, μ, q) ∈ Ω.connections →
      FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).2)) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left μ) p true)) =
      FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left (Ω.dual μ)) q true)) := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e := hc h
    rwa [boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_eq hs] at e
  · simp only [hs, ite_true, Ω.lift_mk_segment_eq_one f le_rfl]
  · simp only [hs, ite_true]
    exact Ω.lift_mk_segment_eq_of_sign_eq hs hb

/-- If a group assignment satisfies the basic equation of `μ` and the boundary equation of
`(p, μ, q)` (when `(p, μ, q)` is a boundary connection), and `ε(μ) ≠ ε(Δμ)`, then for every tie
`(p, q)` of `μ` the prefix `h[α(μ), p]` evaluates to `h[q, β(Δμ)]⁻¹`. -/
theorem IsTiedTo.lift_mk_segment_left_of_sign_ne {H : Type*} [Group H]
    {f : Fin Ω.numItems ⊕ A → H} (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q)
    (hb : FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).1) =
      FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).2))
    (hc : (p, μ, q) ∈ Ω.connections →
      FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).2)) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left μ) p true)) =
      (FreeGroup.lift f (FreeGroup.mk (Ω.segment q (Ω.right (Ω.dual μ)) true)))⁻¹ := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e := hc h
    rwa [boundaryEquation_fst, Ω.boundaryEquation_snd_of_sign_ne hs, Ω.lift_mk_segment_false] at e
  · simp only [hs, ite_false, Ω.lift_mk_segment_eq_one f le_rfl, inv_one]
  · simp only [hs, ite_false]
    exact Ω.lift_mk_segment_eq_inv_of_sign_ne hs hb

/-- In a formally consistent generalised equation, any group assignment satisfying the basic
equation of `μ` and the boundary equations of `(p, μ, q)` and `(p', μ, q')` (when they are boundary
connections) identifies `h[p, p']` with `h[q, q']` whenever `p, p'` are `μ`-tied to `q, q'` and
`ε(μ) = ε(Δμ)`. -/
theorem IsFormallyConsistent.lift_mk_segment_eq_of_isTiedTo_of_sign_eq {H : Type*} [Group H]
    {f : Fin Ω.numItems ⊕ A → H} (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q')
    (hb : FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).1) =
      FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).2))
    (hc : (p, μ, q) ∈ Ω.connections →
      FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).2))
    (hc' : (p', μ, q') ∈ Ω.connections →
      FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p', μ, q')).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p', μ, q')).2)) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment p p' true)) =
      FreeGroup.lift f (FreeGroup.mk (Ω.segment q q' true)) := by
  rcases le_or_gt p p' with hp | hp
  · have hq : q ≤ q' := hΩ.le_of_isTiedTo_of_sign_eq hs h h' hp
    apply mul_left_cancel (a := FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left μ) p true)))
    rw [← Ω.lift_mk_segment_eq_mul f h.left_le hp,
      h.lift_mk_segment_left_of_sign_eq hs hb hc,
      h'.lift_mk_segment_left_of_sign_eq hs hb hc',
      Ω.lift_mk_segment_eq_mul f h.left_dual_le hq]
  · rw [Ω.lift_mk_segment_eq_one f hp.le,
      Ω.lift_mk_segment_eq_one f (hΩ.lt_of_isTiedTo_of_sign_eq hs h' h hp).le]

/-- In a formally consistent generalised equation, any group assignment satisfying the basic
equation of `μ` and the boundary equations of `(p, μ, q)` and `(p', μ, q')` (when they are boundary
connections) identifies `h[p, p']` with `h[q', q]⁻¹` whenever `p, p'` are `μ`-tied to `q, q'` and
`ε(μ) ≠ ε(Δμ)`. -/
theorem IsFormallyConsistent.lift_mk_segment_eq_inv_of_isTiedTo_of_sign_ne {H : Type*} [Group H]
    {f : Fin Ω.numItems ⊕ A → H} (hΩ : Ω.IsFormallyConsistent)
    (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q')
    (hb : FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).1) =
      FreeGroup.lift f (FreeGroup.mk (Ω.basicEquation μ).2))
    (hc : (p, μ, q) ∈ Ω.connections →
      FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p, μ, q)).2))
    (hc' : (p', μ, q') ∈ Ω.connections →
      FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p', μ, q')).1) =
        FreeGroup.lift f (FreeGroup.mk (Ω.boundaryEquation (p', μ, q')).2)) :
    FreeGroup.lift f (FreeGroup.mk (Ω.segment p p' true)) =
      (FreeGroup.lift f (FreeGroup.mk (Ω.segment q' q true)))⁻¹ := by
  rcases le_or_gt p p' with hp | hp
  · have hq : q' ≤ q := hΩ.le_of_isTiedTo_of_sign_ne hs h h' hp
    apply mul_left_cancel (a := FreeGroup.lift f (FreeGroup.mk (Ω.segment (Ω.left μ) p true)))
    rw [← Ω.lift_mk_segment_eq_mul f h.left_le hp,
      h.lift_mk_segment_left_of_sign_ne hs hb hc,
      h'.lift_mk_segment_left_of_sign_ne hs hb hc',
      Ω.lift_mk_segment_eq_mul f hq h.le_right_dual, mul_inv_rev]
  · rw [Ω.lift_mk_segment_eq_one f hp.le,
      Ω.lift_mk_segment_eq_one f (hΩ.lt_of_isTiedTo_of_sign_ne hs h' h hp).le, inv_one]

/-- Under a solution `U`, a segment `U[p, p']` between `μ`-tied boundaries `(p, q)` and `(p', q')`
equals `U[q, q']` when `ε(μ) = ε(Δμ)`. -/
theorem Solution.substituteVars_segment_eq_of_isTiedTo_of_sign_eq (U : Ω.Solution)
    (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q') :
    substituteVars U.word (Ω.segment p p' true) =
      substituteVars U.word (Ω.segment q q' true) := by
  refine (U.isReduced_substituteVars_segment_of_le μ h.left_le h'.le_right).eq_of_mk_eq
    (U.isReduced_substituteVars_segment_of_le (Ω.dual μ) h.left_dual_le h'.le_right_dual) ?_
  rw [mk_substituteVars, mk_substituteVars]
  exact U.isFormallyConsistent.lift_mk_segment_eq_of_isTiedTo_of_sign_eq hs h h'
    (U.lift_mk_eq_of_mem_equations (Ω.basicEquation_mem_equations μ))
    (fun hc => U.lift_mk_eq_of_mem_equations (Ω.boundaryEquation_mem_equations hc))
    (fun hc' => U.lift_mk_eq_of_mem_equations (Ω.boundaryEquation_mem_equations hc'))

/-- Under a solution `U`, a segment `U[p, p']` between `μ`-tied boundaries `(p, q)` and `(p', q')`
equals the formal inverse of `U[q', q]` when `ε(μ) ≠ ε(Δμ)`. -/
theorem Solution.substituteVars_segment_eq_invRev_of_isTiedTo_of_sign_ne (U : Ω.Solution)
    (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) (h : Ω.IsTiedTo μ p q) (h' : Ω.IsTiedTo μ p' q') :
    substituteVars U.word (Ω.segment p p' true) =
      FreeGroup.invRev (substituteVars U.word (Ω.segment q' q true)) := by
  refine (U.isReduced_substituteVars_segment_of_le μ h.left_le h'.le_right).eq_of_mk_eq
    (U.isReduced_substituteVars_segment_of_le (Ω.dual μ) h'.left_dual_le h.le_right_dual).invRev ?_
  rw [mk_substituteVars, ← FreeGroup.inv_mk, mk_substituteVars]
  exact U.isFormallyConsistent.lift_mk_segment_eq_inv_of_isTiedTo_of_sign_ne hs h h'
    (U.lift_mk_eq_of_mem_equations (Ω.basicEquation_mem_equations μ))
    (fun hc => U.lift_mk_eq_of_mem_equations (Ω.boundaryEquation_mem_equations hc))
    (fun hc' => U.lift_mk_eq_of_mem_equations (Ω.boundaryEquation_mem_equations hc'))

end Segments

/-! ### The segment of `Δ(μ)` matched with an item of `μ` -/

section TiedSegment

variable {k : Fin Ω.numItems}

/-- The segment of `Δ(μ)` matched with an item of `μ` whose end-points are tied starts inside
`Δ(μ)`. -/
theorem left_dual_le_min_tiedBoundary (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) :
    (Ω.left (Ω.dual μ) : ℕ) ≤ min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) :=
  le_min (Fin.le_def.1 h₁.left_dual_le) (Fin.le_def.1 h₂.left_dual_le)

/-- If both end-points of an item are tied, the minimum of their tied boundaries lies strictly
before the end of the dual base. Only one boundary of `μ` can be tied to that end, even without
formal consistency. -/
theorem min_tiedBoundary_lt_right_dual (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) :
    min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) < Ω.right (Ω.dual μ) := by
  by_contra! hle
  obtain ⟨hl, hr⟩ := le_min_iff.mp hle
  rw [h₁.le_right_dual.antisymm (Fin.le_def.mpr hl), isTiedTo_right_dual_iff] at h₁
  rw [h₂.le_right_dual.antisymm (Fin.le_def.mpr hr), isTiedTo_right_dual_iff] at h₂
  exact k.castSucc_lt_succ.ne (h₁.trans h₂.symm)

/-- The segment of `Δ(μ)` matched with an item of `μ` whose end-points are tied ends inside
`Δ(μ)`. -/
theorem max_tiedBoundary_le_right_dual (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) :
    max (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) ≤ Ω.right (Ω.dual μ) :=
  max_le (Fin.le_def.1 h₁.le_right_dual) (Fin.le_def.1 h₂.le_right_dual)

/-- In a formally consistent generalised equation, when `ε(μ) = ε(Δμ)`, the boundaries tied to the
end-points of an item of `μ` come in the same order as the end-points. -/
theorem IsFormallyConsistent.tiedBoundary_castSucc_lt_succ_of_sign_eq
    (hΩ : Ω.IsFormallyConsistent) (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) :
    Ω.tiedBoundary μ k.castSucc < Ω.tiedBoundary μ k.succ :=
  hΩ.lt_of_isTiedTo_of_sign_eq hs h₁ h₂ k.castSucc_lt_succ

/-- In a formally consistent generalised equation, when `ε(μ) ≠ ε(Δμ)`, the boundaries tied to the
end-points of an item of `μ` come in the opposite order. -/
theorem IsFormallyConsistent.tiedBoundary_succ_lt_castSucc_of_sign_ne
    (hΩ : Ω.IsFormallyConsistent) (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) :
    Ω.tiedBoundary μ k.succ < Ω.tiedBoundary μ k.castSucc :=
  hΩ.lt_of_isTiedTo_of_sign_ne hs h₁ h₂ k.castSucc_lt_succ

/-- In a formally consistent generalised equation the boundaries tied to the two end-points of an
item of `μ` are distinct: the segment of `Δ(μ)` between them is nonempty. -/
theorem IsFormallyConsistent.min_lt_max_tiedBoundary (hΩ : Ω.IsFormallyConsistent)
    (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) :
    min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) <
      max (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) := by
  rw [min_lt_max, Ne, ← Fin.ext_iff]
  by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ)
  · exact (hΩ.tiedBoundary_castSucc_lt_succ_of_sign_eq h₁ h₂ hs).ne
  · exact (hΩ.tiedBoundary_succ_lt_castSucc_of_sign_ne h₁ h₂ hs).ne'

variable (Ω μ) in
/-- The *matched word* of the item `k` with respect to the base `μ`: the word
`h[min (b(k), b(k + 1)), max (b(k), b(k + 1))] ^ ±1`, with exponent `+1` when `ε(μ) = ε(Δμ)` and
`-1` otherwise, where `b = Ω.tiedBoundary μ`. Since `tiedBoundary` returns an untied boundary
unchanged, this is defined for every item. When both end-points of `k` are tied and `Ω` is formally
consistent, it is the word `h[b(k), b(k + 1)]` of the segment of `Δ(μ)` matched with `k` when
`ε(μ) = ε(Δμ)` (`TauCeti.GenEq.IsFormallyConsistent.tiedSegment_of_sign_eq`), and the formal
inverse `h[b(k + 1), b(k)]⁻¹` of the word of that segment otherwise
(`TauCeti.GenEq.IsFormallyConsistent.tiedSegment_of_sign_ne`). -/
def tiedSegment (k : Fin Ω.numItems) : List ((Fin Ω.numItems ⊕ A) × Bool) :=
  Ω.segment (min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ))
    (max (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ))
    (decide (Ω.sign μ = Ω.sign (Ω.dual μ)))

variable (Ω μ) in
/-- The matched word of an item, unfolded: the segment between the smaller and the larger of the
boundaries `tiedBoundary μ` assigns to its end-points, inverted when `ε(μ) ≠ ε(Δμ)`. -/
theorem tiedSegment_def (k : Fin Ω.numItems) :
    Ω.tiedSegment μ k =
      Ω.segment (min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ))
        (max (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ))
        (decide (Ω.sign μ = Ω.sign (Ω.dual μ))) :=
  (rfl)

/-- In a formally consistent generalised equation, when `ε(μ) = ε(Δμ)`, the matched word of an
item `hₖ` of `μ` whose end-points are tied is `h[b(k), b(k + 1)]`. -/
theorem IsFormallyConsistent.tiedSegment_of_sign_eq (hΩ : Ω.IsFormallyConsistent)
    (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) (hs : Ω.sign μ = Ω.sign (Ω.dual μ)) :
    Ω.tiedSegment μ k =
      Ω.segment (Ω.tiedBoundary μ k.castSucc) (Ω.tiedBoundary μ k.succ) true := by
  have hlt := Fin.lt_def.1 (hΩ.tiedBoundary_castSucc_lt_succ_of_sign_eq h₁ h₂ hs)
  rw [tiedSegment_def, min_eq_left hlt.le, max_eq_right hlt.le, decide_eq_true hs]

/-- In a formally consistent generalised equation, when `ε(μ) ≠ ε(Δμ)`, the matched word of an
item `hₖ` of `μ` whose end-points are tied is `h[b(k + 1), b(k)]⁻¹`. -/
theorem IsFormallyConsistent.tiedSegment_of_sign_ne (hΩ : Ω.IsFormallyConsistent)
    (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) (hs : Ω.sign μ ≠ Ω.sign (Ω.dual μ)) :
    Ω.tiedSegment μ k =
      Ω.segment (Ω.tiedBoundary μ k.succ) (Ω.tiedBoundary μ k.castSucc) false := by
  have hlt := Fin.lt_def.1 (hΩ.tiedBoundary_succ_lt_castSucc_of_sign_ne h₁ h₂ hs)
  rw [tiedSegment_def, min_eq_right hlt.le, max_eq_left hlt.le, decide_eq_false hs]

/-- In a formally consistent generalised equation the matched word of an item of `μ` whose
end-points are tied is nonempty. -/
theorem IsFormallyConsistent.tiedSegment_ne_nil (hΩ : Ω.IsFormallyConsistent)
    (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) : Ω.tiedSegment μ k ≠ [] := by
  rw [tiedSegment_def, Ne, ← List.length_eq_zero_iff, length_segment]
  have := hΩ.min_lt_max_tiedBoundary h₁ h₂
  have := max_tiedBoundary_le_right_dual h₁ h₂
  have := Fin.is_le (Ω.right (Ω.dual μ))
  lia

/-- If substituting `W` makes the word of `Δ(μ)` reduced as written, it makes the matched word of
every item of `μ` whose end-points are tied reduced as written: this is a factor of the word of
`Δ(μ)`, or the formal inverse of one. -/
theorem isReduced_substituteVars_tiedSegment {W : Fin Ω.numItems → List (A × Bool)}
    (hW : FreeGroup.IsReduced (FreeGroup.substituteVars W
      (Ω.segment (Ω.left (Ω.dual μ)) (Ω.right (Ω.dual μ)) true)))
    (h₁ : Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc))
    (h₂ : Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ)) :
    FreeGroup.IsReduced (FreeGroup.substituteVars W (Ω.tiedSegment μ k)) := by
  rw [tiedSegment_def, isReduced_substituteVars_segment_iff]
  exact Ω.isReduced_substituteVars_segment_of_le_of_le hW (left_dual_le_min_tiedBoundary h₁ h₂)
    (max_tiedBoundary_le_right_dual h₁ h₂)

end TiedSegment

/-! ### Ties under a solution -/

/-- The tie of a boundary `p` of `μ` to a boundary `q` of `Δ(μ)`, as an identity between the
positions of `p` and `q` in the words of a solution: `p` lies as far from the left end of the word
of `μ` as `q` from the left end of the word of `Δ(μ)` when `ε(μ) = ε(Δμ)`, and from its right end
otherwise. -/
theorem Solution.prefixLength_of_isTiedTo (U : Ω.Solution) (h : Ω.IsTiedTo μ p q) :
    if Ω.sign μ = Ω.sign (Ω.dual μ) then
      U.prefixLength p + U.prefixLength (Ω.left (Ω.dual μ)) =
        U.prefixLength q + U.prefixLength (Ω.left μ)
    else
      U.prefixLength p + U.prefixLength q =
        U.prefixLength (Ω.right (Ω.dual μ)) + U.prefixLength (Ω.left μ) := by
  have e := U.prefixLength_right_add_prefixLength_left_dual μ
  rcases Ω.isTiedTo_iff.1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact U.prefixLength_boundary h
  all_goals split_ifs <;> lia

/-- Under a solution, the boundaries to which the two end-points of an item carrying a one-letter
word are tied through the same base are adjacent. -/
theorem Solution.adjacent_of_length_word_eq_one_of_isTiedTo (U : Ω.Solution) {k : Fin Ω.numItems}
    (hk : (U.word k).length = 1) (hq : Ω.IsTiedTo μ k.castSucc q) (hq' : Ω.IsTiedTo μ k.succ q') :
    (q : ℕ) + 1 = q' ∨ (q' : ℕ) + 1 = q :=
  U.adjacent_of_length_word_eq_one_of_prefixLength_eq hk (U.prefixLength_of_isTiedTo hq)
    (U.prefixLength_of_isTiedTo hq')

/-- In a generalised equation with a solution, the boundaries to which the two end-points of a
constant item are tied through the same base are adjacent: the item carries a word of one letter.
For ties by boundary connections this is condition 5 of formal consistency; here the end-points of
the base are allowed as well. -/
theorem Solution.adjacent_of_mem_constBases (U : Ω.Solution) {b : Fin Ω.numItems × (A × Bool)}
    (hb : b ∈ Ω.constBases) (hq : Ω.IsTiedTo μ b.1.castSucc q)
    (hq' : Ω.IsTiedTo μ b.1.succ q') : (q : ℕ) + 1 = q' ∨ (q' : ℕ) + 1 = q :=
  U.adjacent_of_length_word_eq_one_of_isTiedTo
    (by rw [U.word_of_mem_constBases hb, List.length_singleton]) hq hq'

/-! ### Examples -/

/-- The generalised equation with four items, the dual bases `μ = [0, 2]` and `Δ(μ) = [2, 4]` of
signs `+1` and `s`, and the boundary connection `(1, μ, 3)` with its dual. For `s = true` its
equations are `h₀h₁ = h₂h₃` and `h₀ = h₂`; for `s = false` they are `h₀h₁ = (h₂h₃)⁻¹` and
`h₀ = h₃⁻¹`. -/
private abbrev tiedExample (s : Bool) : GenEq (Fin 2) where
  numItems := 4
  numBases := 2
  left := ![0, 2]
  right := ![2, 4]
  left_lt_right := by decide
  sign := ![true, s]
  dual := ![1, 0]
  dual_involutive := by unfold Function.Involutive; decide
  constBases := ∅
  connections := {(1, 0, 3), (3, 1, 1)}
  bounds_of_mem_connections := by decide
  dual_mem_connections := by decide

private theorem isFormallyConsistent_tiedExample (s : Bool) :
    (tiedExample s).IsFormallyConsistent := by
  cases s <;> decide

/-- For equal signs the boundaries `0, 1, 2` of `μ = [0, 2]` are tied to the boundaries `2, 3, 4`
of `Δ(μ) = [2, 4]`, in this order. -/
example : (tiedExample true).tiedBoundary 0 0 = 2 ∧ (tiedExample true).tiedBoundary 0 1 = 3 ∧
    (tiedExample true).tiedBoundary 0 2 = 4 :=
  have hΩ := isFormallyConsistent_tiedExample true
  ⟨hΩ.tiedBoundary_eq isTiedTo_left,
    hΩ.tiedBoundary_eq (isTiedTo_of_mem_connections (by decide)),
    hΩ.tiedBoundary_eq isTiedTo_right⟩

/-- For opposite signs the boundaries `0, 1, 2` of `μ = [0, 2]` are tied to the boundaries
`4, 3, 2` of `Δ(μ) = [2, 4]`: the order is reversed. -/
example : (tiedExample false).tiedBoundary 0 0 = 4 ∧ (tiedExample false).tiedBoundary 0 1 = 3 ∧
    (tiedExample false).tiedBoundary 0 2 = 2 :=
  have hΩ := isFormallyConsistent_tiedExample false
  ⟨hΩ.tiedBoundary_eq isTiedTo_left,
    hΩ.tiedBoundary_eq (isTiedTo_of_mem_connections (by decide)),
    hΩ.tiedBoundary_eq isTiedTo_right⟩

/-- The boundary `3` lies outside `μ = [0, 2]`, so it is not `μ`-tied. -/
example (s : Bool) (q : Fin 5) : ¬ (tiedExample s).IsTiedTo 0 3 q :=
  fun h => absurd h.le_right (by cases s <;> decide)

end GenEq

end TauCeti
