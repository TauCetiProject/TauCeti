/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Configuration

/-!
# Collinearity, Desarguesian and Pappian incidence structures

An incidence structure is a type `P` of points, a type `L` of lines and a membership relation
`p ∈ l`, as in Mathlib's `Configuration` API. A set of points is collinear
(`Configuration.PlaneCollinear P L s`) when one line contains all of them.

With this collinearity, `Configuration.IsDesarguesianPlane P L` and
`Configuration.IsPappianPlane P L` say that Desargues' and Pappus' theorems hold in `(P, L)`, in
the form in which `Projectivization.desargues` and `Projectivization.IsPappian` state them for
the projective space of a module. An intersection point is never constructed: a meet of the
lines `AB` and `A'B'` is any point `X` with `{A, B, X}` and `{A', B', X}` collinear, and "`AB`
and `A'B'` lie on distinct lines" says that `{A, B, A', B'}` is not collinear. These are the
properties compared by Hessenberg's theorem in an abstract projective plane
(`Configuration.ProjectivePlane`), where Pappus' theorem implies Desargues' theorem.

## Main definitions

* `Configuration.PlaneCollinear`: a set of points lies on one line.
* `Configuration.IsDesarguesianPlane`: two triangles in perspective from a point, with
  corresponding sides on distinct lines, are in perspective from a line.
* `Configuration.IsPappianPlane`: for collinear triples `A, B, C` and `A', B', C'` whose cross
  joins lie on distinct lines, the three cross meets are collinear.

Each comes with its unfolding lemma. Collinearity of the empty set, of a point, of two distinct
points and of an inserted point is described by `Configuration.planeCollinear_empty`,
`Configuration.planeCollinear_singleton`, `Configuration.planeCollinear_pair` and
`Configuration.planeCollinear_insert`, and the two configuration properties with an eliminator
(`Configuration.IsDesarguesianPlane.planeCollinear`, `Configuration.IsPappianPlane.planeCollinear`).

## References

* R. Hartshorne, *Foundations of Projective Geometry*, axioms P5 and P6 and Proposition 5.8.
* A. Bordg, *Projective Geometry*, Archive of Formal Proofs, 2018, theories `Pappus_Property` and
  `Pappus_Desargues`.
-/

public section

namespace Configuration

variable (P L : Type*) [Membership P L]

/-- A set of points of an incidence structure is collinear when one line contains all of its
points. -/
def PlaneCollinear (s : Set P) : Prop :=
  ∃ l : L, ∀ p ∈ s, p ∈ l

variable {P L} in
/-- The unfolding lemma of `PlaneCollinear`. -/
theorem planeCollinear_def {s : Set P} : PlaneCollinear P L s ↔ ∃ l : L, ∀ p ∈ s, p ∈ l :=
  Iff.rfl

variable {P L} in
/-- A subset of a collinear set of points is collinear. -/
theorem PlaneCollinear.subset {s t : Set P} (hst : s ⊆ t) (h : PlaneCollinear P L t) :
    PlaneCollinear P L s :=
  let ⟨l, hl⟩ := h
  ⟨l, fun p hp => hl p (hst hp)⟩

variable {P L} in
/-- The empty set of points is collinear exactly when there is a line. -/
@[simp]
theorem planeCollinear_empty : PlaneCollinear P L (∅ : Set P) ↔ Nonempty L := by
  simp [planeCollinear_def]

variable {P L} in
/-- A single point is collinear exactly when some line passes through it. -/
@[simp]
theorem planeCollinear_singleton {p : P} : PlaneCollinear P L {p} ↔ ∃ l : L, p ∈ l := by
  simp [planeCollinear_def]

variable {P L} in
/-- Inserting a point into a set of points keeps it collinear exactly when one line contains
the new point and all the old ones. -/
theorem planeCollinear_insert {p : P} {s : Set P} :
    PlaneCollinear P L (insert p s) ↔ ∃ l : L, p ∈ l ∧ ∀ q ∈ s, q ∈ l := by
  simp [planeCollinear_def]

variable {P L} in
/-- Two distinct points are collinear when every two distinct points lie on a line. -/
theorem planeCollinear_pair [HasLines P L] {p q : P} (h : p ≠ q) :
    PlaneCollinear P L {p, q} :=
  planeCollinear_insert.2 ⟨HasLines.mkLine h, (HasLines.mkLine_ax h).1,
    fun _ hr => (Set.mem_singleton_iff.1 hr).symm ▸ (HasLines.mkLine_ax h).2⟩

/-- Desargues' theorem holds in the incidence structure `(P, L)`: two triangles `A, B, C` and
`A', B', C'` in perspective from a point `O`, whose corresponding sides lie on distinct lines,
are in perspective from a line. Here `X`, `Y`, `Z` are meets of `AB` and `A'B'`, of `AC` and
`A'C'`, of `BC` and `B'C'`. -/
def IsDesarguesianPlane : Prop :=
  ∀ O A B C A' B' C' X Y Z : P,
    ¬ PlaneCollinear P L {A, B, C} → ¬ PlaneCollinear P L {A', B', C'} →
    PlaneCollinear P L {O, A, A'} → PlaneCollinear P L {O, B, B'} →
    PlaneCollinear P L {O, C, C'} →
    ¬ PlaneCollinear P L {A, B, A', B'} → ¬ PlaneCollinear P L {A, C, A', C'} →
    ¬ PlaneCollinear P L {B, C, B', C'} →
    PlaneCollinear P L {A, B, X} → PlaneCollinear P L {A', B', X} →
    PlaneCollinear P L {A, C, Y} → PlaneCollinear P L {A', C', Y} →
    PlaneCollinear P L {B, C, Z} → PlaneCollinear P L {B', C', Z} →
    PlaneCollinear P L {X, Y, Z}

/-- Pappus' theorem holds in the incidence structure `(P, L)`: for collinear triples `A, B, C`
and `A', B', C'` whose cross joins `AB'` and `A'B`, `AC'` and `A'C`, `BC'` and `B'C` lie on
distinct lines, the three cross meets `X`, `Y`, `Z` are collinear. -/
def IsPappianPlane : Prop :=
  ∀ A B C A' B' C' X Y Z : P,
    PlaneCollinear P L {A, B, C} → PlaneCollinear P L {A', B', C'} →
    ¬ PlaneCollinear P L {A, B', A', B} → ¬ PlaneCollinear P L {A, C', A', C} →
    ¬ PlaneCollinear P L {B, C', B', C} →
    PlaneCollinear P L {A, B', X} → PlaneCollinear P L {A', B, X} →
    PlaneCollinear P L {A, C', Y} → PlaneCollinear P L {A', C, Y} →
    PlaneCollinear P L {B, C', Z} → PlaneCollinear P L {B', C, Z} →
    PlaneCollinear P L {X, Y, Z}

variable {P L}

/-- The unfolding lemma of `IsDesarguesianPlane`. -/
theorem isDesarguesianPlane_def : IsDesarguesianPlane P L ↔
    ∀ O A B C A' B' C' X Y Z : P,
      ¬ PlaneCollinear P L {A, B, C} → ¬ PlaneCollinear P L {A', B', C'} →
      PlaneCollinear P L {O, A, A'} → PlaneCollinear P L {O, B, B'} →
      PlaneCollinear P L {O, C, C'} →
      ¬ PlaneCollinear P L {A, B, A', B'} → ¬ PlaneCollinear P L {A, C, A', C'} →
      ¬ PlaneCollinear P L {B, C, B', C'} →
      PlaneCollinear P L {A, B, X} → PlaneCollinear P L {A', B', X} →
      PlaneCollinear P L {A, C, Y} → PlaneCollinear P L {A', C', Y} →
      PlaneCollinear P L {B, C, Z} → PlaneCollinear P L {B', C', Z} →
      PlaneCollinear P L {X, Y, Z} :=
  Iff.rfl

/-- Desargues' theorem in a Desarguesian incidence structure: the meets `X`, `Y`, `Z` of the
corresponding sides of two triangles satisfying the hypotheses of `IsDesarguesianPlane` are
collinear. -/
theorem IsDesarguesianPlane.planeCollinear (h : IsDesarguesianPlane P L)
    {O A B C A' B' C' X Y Z : P}
    (hABC : ¬ PlaneCollinear P L {A, B, C}) (hABC' : ¬ PlaneCollinear P L {A', B', C'})
    (hOA : PlaneCollinear P L {O, A, A'}) (hOB : PlaneCollinear P L {O, B, B'})
    (hOC : PlaneCollinear P L {O, C, C'})
    (hAB : ¬ PlaneCollinear P L {A, B, A', B'}) (hAC : ¬ PlaneCollinear P L {A, C, A', C'})
    (hBC : ¬ PlaneCollinear P L {B, C, B', C'})
    (hX : PlaneCollinear P L {A, B, X}) (hX' : PlaneCollinear P L {A', B', X})
    (hY : PlaneCollinear P L {A, C, Y}) (hY' : PlaneCollinear P L {A', C', Y})
    (hZ : PlaneCollinear P L {B, C, Z}) (hZ' : PlaneCollinear P L {B', C', Z}) :
    PlaneCollinear P L {X, Y, Z} :=
  isDesarguesianPlane_def.1 h O A B C A' B' C' X Y Z hABC hABC' hOA hOB hOC hAB hAC hBC hX hX'
    hY hY' hZ hZ'

/-- The unfolding lemma of `IsPappianPlane`. -/
theorem isPappianPlane_def : IsPappianPlane P L ↔
    ∀ A B C A' B' C' X Y Z : P,
      PlaneCollinear P L {A, B, C} → PlaneCollinear P L {A', B', C'} →
      ¬ PlaneCollinear P L {A, B', A', B} → ¬ PlaneCollinear P L {A, C', A', C} →
      ¬ PlaneCollinear P L {B, C', B', C} →
      PlaneCollinear P L {A, B', X} → PlaneCollinear P L {A', B, X} →
      PlaneCollinear P L {A, C', Y} → PlaneCollinear P L {A', C, Y} →
      PlaneCollinear P L {B, C', Z} → PlaneCollinear P L {B', C, Z} →
      PlaneCollinear P L {X, Y, Z} :=
  Iff.rfl

/-- Pappus' theorem in a Pappian incidence structure: the cross meets `X`, `Y`, `Z` of a
configuration satisfying the hypotheses of `IsPappianPlane` are collinear. -/
theorem IsPappianPlane.planeCollinear (h : IsPappianPlane P L) {A B C A' B' C' X Y Z : P}
    (hABC : PlaneCollinear P L {A, B, C}) (hABC' : PlaneCollinear P L {A', B', C'})
    (hAB : ¬ PlaneCollinear P L {A, B', A', B}) (hAC : ¬ PlaneCollinear P L {A, C', A', C})
    (hBC : ¬ PlaneCollinear P L {B, C', B', C})
    (hX : PlaneCollinear P L {A, B', X}) (hX' : PlaneCollinear P L {A', B, X})
    (hY : PlaneCollinear P L {A, C', Y}) (hY' : PlaneCollinear P L {A', C, Y})
    (hZ : PlaneCollinear P L {B, C', Z}) (hZ' : PlaneCollinear P L {B', C, Z}) :
    PlaneCollinear P L {X, Y, Z} :=
  isPappianPlane_def.1 h A B C A' B' C' X Y Z hABC hABC' hAB hAC hBC hX hX' hY hY' hZ hZ'

end Configuration
