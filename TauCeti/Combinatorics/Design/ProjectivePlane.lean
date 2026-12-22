/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Configuration
public import TauCeti.Combinatorics.Design.Basic

import TauCeti.Combinatorics.Configuration.Basic

/-!
# Projective planes and symmetric designs

A finite projective plane of order `q` (Mathlib's `Configuration.ProjectivePlane`, with
`Configuration.ProjectivePlane.order`) has `q² + q + 1` points and as many lines, every line has
`q + 1` points, and two distinct points lie on exactly one line. Hence its incidence relation
`p ∈ l` is a symmetric `2`-`(q² + q + 1, q + 1, 1)` design.

Conversely, for `q ≥ 2`, a symmetric `2`-`(q² + q + 1, q + 1, 1)` design on `[Membership P L]` is
a projective plane: two distinct points lie on a unique block, two distinct blocks meet in a
unique point because the dual design has the same parameters, and the configuration of three
points and three lines in general position exists because two blocks together cover at most
`2 (q + 1) < q² + q + 1` points. For `q = 1` the triangle is a symmetric `2`-`(3, 2, 1)` design
but not a projective plane, since each of its lines misses only one point.

## Main results

* `TauCeti.Design.isSymmetricDesign_of_projectivePlane`: a projective plane of order `q` with
  finitely many points is a symmetric `2`-`(q² + q + 1, q + 1, 1)` design.
* `TauCeti.Design.nonempty_projectivePlane_of_isSymmetricDesign`: for `q ≥ 2`, a symmetric
  `2`-`(q² + q + 1, q + 1, 1)` design is a projective plane.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207,
  Springer, 2001, §5.10, p. 94.

Both statements and their proofs are adapted from lean-ASGT,
`ASGT/StronglyRegularGraphsAndDesigns/Design.lean` (`isSymmetricDesign_of_projectivePlane`,
`nonempty_projectivePlane_of_isSymmetricDesign`).
-/

public section

namespace TauCeti.Design

variable {P L : Type*} [Membership P L]

/-- **Projective planes are symmetric designs.** A projective plane with finitely many points, of
order `q`, is a symmetric `2`-`(q² + q + 1, q + 1, 1)` design for the incidence relation
`p ∈ l`. -/
theorem isSymmetricDesign_of_projectivePlane [Finite P] [Configuration.ProjectivePlane P L] :
    IsSymmetricDesign (fun (p : P) (l : L) ↦ p ∈ l)
      (Configuration.ProjectivePlane.order P L ^ 2 + Configuration.ProjectivePlane.order P L + 1)
      (Configuration.ProjectivePlane.order P L + 1) 1 := by
  have := Configuration.HasPoints.finite_lines (P := P) (L := L)
  let := Fintype.ofFinite P
  let := Fintype.ofFinite L
  have h1 := Configuration.ProjectivePlane.one_lt_order P L
  refine ⟨⟨?_, Configuration.ProjectivePlane.pointCount_eq P, fun p q hpq ↦ ?_, by omega,
    by nlinarith, one_pos⟩, ?_⟩
  · rw [Nat.card_eq_fintype_card, Configuration.ProjectivePlane.card_points P L]
  · obtain ⟨l, hl, hu⟩ := Configuration.HasLines.existsUnique_line P L p q hpq
    exact Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b ↦ Subtype.ext ((hu a a.property).trans (hu b b.property).symm)⟩, ⟨⟨l, hl⟩⟩⟩
  · rw [Nat.card_eq_fintype_card, Configuration.ProjectivePlane.card_lines P L]

/-- **Symmetric designs with `ℓ = 1` are projective planes.** For `q ≥ 2`, a symmetric
`2`-`(q² + q + 1, q + 1, 1)` design for the incidence relation `p ∈ l` carries the structure of a
projective plane. -/
theorem nonempty_projectivePlane_of_isSymmetricDesign {q : ℕ} (hq : 2 ≤ q)
    (h : IsSymmetricDesign (fun (p : P) (l : L) ↦ p ∈ l) (q ^ 2 + q + 1) (q + 1) 1) :
    Nonempty (Configuration.ProjectivePlane P L) := by
  have hdual := h.flip
  -- A subtype of cardinality one has a unique element.
  have hline (p p' : P) (hp : p ≠ p') : ∃! l : L, p ∈ l ∧ p' ∈ l := by
    obtain ⟨⟨l, hl⟩, hall⟩ := Nat.card_eq_one_iff_exists.1 (h.card_pair p p' hp)
    exact ⟨l, hl, fun l' hl' ↦ congrArg Subtype.val (hall ⟨l', hl'⟩)⟩
  have hpoint (l l' : L) (hl : l ≠ l') : ∃! p : P, p ∈ l ∧ p ∈ l' := by
    obtain ⟨⟨p, hp⟩, hall⟩ := Nat.card_eq_one_iff_exists.1 (hdual.card_pair l l' hl)
    exact ⟨p, hp, fun p' hp' ↦ congrArg Subtype.val (hall ⟨p', hp'⟩)⟩
  have hk : 2 * (q + 1) < q ^ 2 + q + 1 := by nlinarith
  have houtside := h.exists_not_inc_not_inc hk
  have havoids := hdual.exists_not_inc_not_inc hk
  let nd : Configuration.Nondegenerate P L :=
    { exists_point := fun l ↦ (houtside l l).imp fun _ h ↦ h.1
      exists_line := fun p ↦ (havoids p p).imp fun _ h ↦ h.1
      eq_or_eq := fun {p p' l l'} hp hp' hl hl' ↦ or_iff_not_imp_left.2 fun he ↦
        ((hline p p' he).unique ⟨hp, hp'⟩ ⟨hl, hl'⟩) }
  refine ⟨{ nd with
    mkPoint := fun {l l'} hl ↦ (hpoint l l' hl).choose
    mkPoint_ax := fun {l l'} hl ↦ (hpoint l l' hl).choose_spec.1
    mkLine := fun {p p'} hp ↦ (hline p p' hp).choose
    mkLine_ax := fun {p p'} hp ↦ (hline p p' hp).choose_spec.1
    exists_config := ?_ }⟩
  -- Two points `p₂, p₃` on a block `l₂`, a second block `l₃` through `p₂`, a point `p₁` on
  -- neither block and a block `l₁` through neither point are in general position.
  have := h.finite_points
  have := h.finite_blocks
  obtain ⟨l₂⟩ : Nonempty L := (Nat.card_pos_iff.1 (by rw [h.card_blocks_eq]; positivity)).1
  have : Nontrivial {p : P // p ∈ l₂} :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [h.card_points_of_block]; omega)
  obtain ⟨⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩, hp⟩ := exists_pair_ne {p : P // p ∈ l₂}
  have hc : Nat.card {l : L // p₂ ∈ l} = q + 1 := hdual.card_points_of_block p₂
  have : Nontrivial {l : L // p₂ ∈ l} := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨⟨l₃, hl₃⟩, hl⟩ := exists_ne (⟨l₂, hp₂⟩ : {l : L // p₂ ∈ l})
  have hnp : p₃ ∉ l₃ := fun hn ↦ hl (Subtype.ext
    ((nd.eq_or_eq hl₃ hn hp₂ hp₃).resolve_left fun he ↦ hp (Subtype.ext he)))
  obtain ⟨p₁, hp₁₂, hp₁₃⟩ := houtside l₂ l₃
  obtain ⟨l₁, hnp₂, hnp₃⟩ := havoids p₂ p₃
  exact ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hnp₂, hp₂, hl₃, hnp₃, hp₃, hnp⟩

end TauCeti.Design
