/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Configuration.Collinear

/-!
# Hessenberg's theorem

A projective plane in which Pappus' theorem holds is Desarguesian
(`Configuration.IsPappianPlane.isDesarguesianPlane`). In coordinates, this is the incidence form of
the fact that a commutative division ring is in particular a division ring; the proof here uses
incidence only, and applies to abstract planes.

The proof only uses that two distinct points lie on exactly one line and two distinct lines meet in
exactly one point, so the theorem is stated for an incidence structure with
`Configuration.HasPoints` and `Configuration.HasLines`. A projective plane
(`Configuration.ProjectivePlane`) has both.

## Outline

Let `ABC` and `A'B'C'` be triangles in perspective from `O`, and let `X`, `Y`, `Z` be the meets of
`AB, A'B'`, of `AC, A'C'` and of `BC, B'C'`. If `O` is a vertex or two corresponding vertices agree,
the claim is immediate. Otherwise there are two cases.

* If `B` is off `A'C'` and `C'` is off `AB`, Pappus' theorem is applied three times, with the
  auxiliary point `AB ∩ A'C'`. This is the classical argument, as in Hartshorne's book. The same
  argument applies after any permutation of the labels.
* Otherwise one of the triangles is inscribed in the other, say `A` is on `B'C'`, `B` on `A'C'` and
  `C` on `A'B'`. Then the auxiliary points `p = OA ∩ B'Y` and `q = OB ∩ A'Z` lie on the line
  `C'X`, by Pappus' theorem for `O, B, B'` and `Y, C, A` and for `O, A, A'` and `Z, C, B`.
  Pappus' theorem for `A, A', p` and `q, B', B` gives the claim.

## References

* R. Hartshorne, *Foundations of Projective Geometry*, Proposition 5.8.
* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem V.21.
* A. Bordg, *Projective Geometry*, Archive of Formal Proofs, 2018, theory `Pappus_Desargues`, for
  the division into the case of general position and the inscribed case.
-/

public section

namespace Configuration

variable {P L : Type*} [Membership P L]

/-- The triangles `ABC` and `A'B'C'` are in perspective from `O` along the lines `a`, `b`, `c`,
and `X`, `Y`, `Z` are the meets of corresponding sides `ab, ab'`, `ac, ac'`, `bc, bc'`. The point
`O` is not a vertex, corresponding vertices and sides are distinct, and the triangles are
nondegenerate. -/
private structure IsPerspective (O A B C A' B' C' X Y Z : P)
    (a b c ab ac bc ab' ac' bc' : L) : Prop where
  mem_a : O ∈ a ∧ A ∈ a ∧ A' ∈ a
  mem_b : O ∈ b ∧ B ∈ b ∧ B' ∈ b
  mem_c : O ∈ c ∧ C ∈ c ∧ C' ∈ c
  mem_ab : A ∈ ab ∧ B ∈ ab ∧ X ∈ ab
  mem_ab' : A' ∈ ab' ∧ B' ∈ ab' ∧ X ∈ ab'
  mem_ac : A ∈ ac ∧ C ∈ ac ∧ Y ∈ ac
  mem_ac' : A' ∈ ac' ∧ C' ∈ ac' ∧ Y ∈ ac'
  mem_bc : B ∈ bc ∧ C ∈ bc ∧ Z ∈ bc
  mem_bc' : B' ∈ bc' ∧ C' ∈ bc' ∧ Z ∈ bc'
  lines_ne : a ≠ b ∧ a ≠ c ∧ b ≠ c
  sides_ne : ab ≠ ab' ∧ ac ≠ ac' ∧ bc ≠ bc'
  triangle : ab ≠ ac
  triangle' : ab' ≠ ac'
  center_ne : O ≠ A ∧ O ≠ B ∧ O ≠ C
  center_ne' : O ≠ A' ∧ O ≠ B' ∧ O ≠ C'
  vertices_ne : A ≠ A' ∧ B ≠ B' ∧ C ≠ C'

variable {O A B C A' B' C' X Y Z : P} {a b c ab ac bc ab' ac' bc' : L}

/-- Exchanging the two triangles. -/
private theorem IsPerspective.symm
    (H : IsPerspective O A B C A' B' C' X Y Z a b c ab ac bc ab' ac' bc') :
    IsPerspective O A' B' C' A B C X Y Z a b c ab' ac' bc' ab ac bc := by
  cases H; constructor <;> grind

/-- Exchanging the labels `A` and `B`. -/
private theorem IsPerspective.swap_left [Nondegenerate P L]
    (H : IsPerspective O A B C A' B' C' X Y Z a b c ab ac bc ab' ac' bc') :
    IsPerspective O B A C B' A' C' X Z Y b a c ab bc ac ab' bc' ac' := by
  have key := @Nondegenerate.eq_or_eq P L _ _
  cases H; constructor <;> grind

/-- Exchanging the labels `B` and `C`. -/
private theorem IsPerspective.swap_right
    (H : IsPerspective O A B C A' B' C' X Y Z a b c ab ac bc ab' ac' bc') :
    IsPerspective O A C B A' C' B' Y X Z a c b ac ab bc ac' ab' bc' := by
  cases H; constructor <;> grind

/-- Pappus' theorem with all lines named: if `A, B, C` lie on `l` and `A', B', C'` on `l'`, and the
cross joins are `m = AB'`, `m' = A'B`, `n = AC'`, `n' = A'C`, `k = BC'`, `k' = B'C`, then the cross
meets `X`, `Y`, `Z` lie on one line. -/
private theorem IsPappianPlane.exists_line (h : IsPappianPlane P L)
    (A B C A' B' C' : P) (l l' m m' n n' k k' : L) {X Y Z : P}
    (hl : A ∈ l ∧ B ∈ l ∧ C ∈ l := by grind) (hl' : A' ∈ l' ∧ B' ∈ l' ∧ C' ∈ l' := by grind)
    (hm : A ∈ m ∧ B' ∈ m ∧ X ∈ m := by grind) (hm' : A' ∈ m' ∧ B ∈ m' ∧ X ∈ m' := by grind)
    (hn : A ∈ n ∧ C' ∈ n ∧ Y ∈ n := by grind) (hn' : A' ∈ n' ∧ C ∈ n' ∧ Y ∈ n' := by grind)
    (hk : B ∈ k ∧ C' ∈ k ∧ Z ∈ k := by grind) (hk' : B' ∈ k' ∧ C ∈ k' ∧ Z ∈ k' := by grind)
    (hAB : ∀ q : L, A ∈ q → B' ∈ q → A' ∈ q → B ∉ q := by grind)
    (hAC : ∀ q : L, A ∈ q → C' ∈ q → A' ∈ q → C ∉ q := by grind)
    (hBC : ∀ q : L, B ∈ q → C' ∈ q → B' ∈ q → C ∉ q := by grind) :
    ∃ q : L, X ∈ q ∧ Y ∈ q ∧ Z ∈ q := by
  simp only [isPappianPlane_def, planeCollinear_def, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, not_exists, not_and] at h
  exact h A B C A' B' C' X Y Z ⟨l, hl⟩ ⟨l', hl'⟩ hAB hAC hBC ⟨m, hm⟩ ⟨m', hm'⟩ ⟨n, hn⟩ ⟨n', hn'⟩
    ⟨k, hk⟩ ⟨k', hk'⟩

variable [HasPoints P L] [HasLines P L]

/-- Desargues' theorem in general position, by three applications of Pappus' theorem. -/
private theorem IsPerspective.exists_line_of_notMem (h : IsPappianPlane P L)
    (H : IsPerspective O A B C A' B' C' X Y Z a b c ab ac bc ab' ac' bc')
    (hB : B ∉ ac') (hC' : C' ∉ ab) : ∃ q : L, X ∈ q ∧ Y ∈ q ∧ Z ∈ q := by
  have key := @Nondegenerate.eq_or_eq P L _ _
  cases H
  -- The auxiliary point `S = AB ∩ A'C'` and the lines `s = OS`, `u = BC'` through `O` and `B`.
  obtain ⟨S, hS, hS'⟩ := (HasPoints.existsUnique_point P L ab ac' (by grind)).exists
  obtain ⟨s, hOs, hSs⟩ := (HasLines.existsUnique_line P L O S (by grind)).exists
  obtain ⟨u, hBu, hCu⟩ := (HasLines.existsUnique_line P L B C' (by grind)).exists
  obtain ⟨U, hUa, hUu⟩ := (HasPoints.existsUnique_point P L a u (by grind)).exists
  obtain ⟨T, hTs, hTb⟩ := (HasPoints.existsUnique_point P L s bc (by grind)).exists
  obtain ⟨V, hVs, hVb⟩ := (HasPoints.existsUnique_point P L s bc' (by grind)).exists
  -- Pappus for `O, C, C'` and `B, S, A`.
  obtain ⟨q₁, hT, hU, hY⟩ : ∃ q : L, T ∈ q ∧ U ∈ q ∧ Y ∈ q :=
    h.exists_line O C C' B S A c ab s bc a u ac ac'
  -- Pappus for `O, B, B'` and `C', A', S`.
  obtain ⟨q₂, hU', hV, hX⟩ : ∃ q : L, U ∈ q ∧ V ∈ q ∧ X ∈ q :=
    h.exists_line O B B' C' A' S b ac' a u s bc' ab ab'
  -- Pappus for `B, C', U` and `V, T, S`.
  obtain ⟨q, hZq, hXq, hYq⟩ : ∃ q : L, Z ∈ q ∧ X ∈ q ∧ Y ∈ q :=
    h.exists_line B C' U V T S u s bc bc' ab q₂ ac' q₁
  exact ⟨q, hXq, hYq, hZq⟩

/-- Desargues' theorem for a triangle `ABC` inscribed in `A'B'C'`, by three applications of Pappus'
theorem. -/
private theorem IsPerspective.exists_line_of_mem (h : IsPappianPlane P L)
    (H : IsPerspective O A B C A' B' C' X Y Z a b c ab ac bc ab' ac' bc')
    (hA : A ∈ bc') (hB : B ∈ ac') (hC : C ∈ ab') : ∃ q : L, X ∈ q ∧ Y ∈ q ∧ Z ∈ q := by
  have key := @Nondegenerate.eq_or_eq P L _ _
  cases H
  -- The auxiliary points `p = OA ∩ B'Y` and `q = OB ∩ A'Z`.
  obtain ⟨y, hBy, hYy⟩ := (HasLines.existsUnique_line P L B' Y (by grind)).exists
  obtain ⟨z, hAz, hZz⟩ := (HasLines.existsUnique_line P L A' Z (by grind)).exists
  obtain ⟨p, hpa, hpy⟩ := (HasPoints.existsUnique_point P L a y (by grind)).exists
  obtain ⟨q, hqb, hqz⟩ := (HasPoints.existsUnique_point P L b z (by grind)).exists
  -- Pappus for `O, A, A'` and `Z, C, B`, then for `O, B, B'` and `Y, C, A`: the points `p` and
  -- `q` lie on the line `C'X`.
  obtain ⟨r₁, hC₁, hq, hX₁⟩ : ∃ r : L, C' ∈ r ∧ q ∈ r ∧ X ∈ r :=
    h.exists_line O A A' Z C B a bc c bc' b z ab ab'
  obtain ⟨r₂, hC₂, hp, hX₂⟩ : ∃ r : L, C' ∈ r ∧ p ∈ r ∧ X ∈ r :=
    h.exists_line O B B' Y C A b ac c ac' a y ab ab'
  obtain rfl : r₁ = r₂ := by grind
  -- Pappus for `A, A', p` and `q, B', B`.
  obtain ⟨r, hZr, hXr, hYr⟩ : ∃ r : L, Z ∈ r ∧ X ∈ r ∧ Y ∈ r :=
    h.exists_line A A' p q B' B a b bc' z ab r₁ ac' y
  exact ⟨r, hXr, hYr, hZr⟩

/-- Desargues' theorem for nondegenerate triangles in perspective from a point that is not a
vertex. -/
private theorem IsPerspective.exists_line (h : IsPappianPlane P L)
    (H : IsPerspective O A B C A' B' C' X Y Z a b c ab ac bc ab' ac' bc') :
    ∃ q : L, X ∈ q ∧ Y ∈ q ∧ Z ∈ q := by
  have key := @Nondegenerate.eq_or_eq P L _ _
  -- If a vertex of `ABC` lies on the side of `A'B'C'` with the other two labels, no vertex of
  -- `A'B'C'` with a different label lies on the corresponding side of `ABC`. So up to symmetry one
  -- of the two lemmas above applies.
  by_cases hC' : C' ∈ ab
  · have hA : A ∉ bc' := by cases H; grind
    have hB : B ∉ ac' := by cases H; grind
    by_cases hB' : B' ∈ ac
    · by_cases hA' : A' ∈ bc
      · exact H.symm.exists_line_of_mem h hA' hB' hC'
      · obtain ⟨q, hZ, hY, hX⟩ :=
          H.swap_right.swap_left.swap_right.exists_line_of_notMem h hB hA'
        exact ⟨q, hX, hY, hZ⟩
    · obtain ⟨q, hY, hZ, hX⟩ := H.swap_right.swap_left.exists_line_of_notMem h hA hB'
      exact ⟨q, hX, hY, hZ⟩
  by_cases hB : B ∈ ac'
  · by_cases hA : A ∈ bc'
    · have hB' : B' ∉ ac := by cases H; grind
      by_cases hC : C ∈ ab'
      · exact H.exists_line_of_mem h hA hB hC
      · obtain ⟨q, hY, hX, hZ⟩ := H.swap_right.exists_line_of_notMem h hC hB'
        exact ⟨q, hX, hY, hZ⟩
    · obtain ⟨q, hX, hZ, hY⟩ := H.swap_left.exists_line_of_notMem h hA hC'
      exact ⟨q, hX, hY, hZ⟩
  · exact H.exists_line_of_notMem h hB hC'

/-- **Hessenberg's theorem**: a projective plane in which Pappus' theorem holds is Desarguesian.
More generally this holds in every nondegenerate incidence structure (`Configuration.Nondegenerate`)
in which two distinct points lie on a line (`Configuration.HasLines`) and two distinct lines meet in
a point (`Configuration.HasPoints`), without assuming four points in general position. -/
theorem IsPappianPlane.isDesarguesianPlane (h : IsPappianPlane P L) :
    IsDesarguesianPlane P L := by
  simp only [isDesarguesianPlane_def, planeCollinear_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, not_exists, not_and]
  rintro O A B C A' B' C' X Y Z hABC hABC' ⟨a, hOa, hAa, hAa'⟩ ⟨b, hOb, hBb, hBb'⟩
    ⟨c, hOc, hCc, hCc'⟩ hab hac hbc ⟨ab, hAab, hBab, hXab⟩ ⟨ab', hAab', hBab', hXab'⟩
    ⟨ac, hAac, hCac, hYac⟩ ⟨ac', hAac', hCac', hYac'⟩ ⟨bc, hBbc, hCbc, hZbc⟩
    ⟨bc', hBbc', hCbc', hZbc'⟩
  have key := @Nondegenerate.eq_or_eq P L _ _
  have hline (p q : P) (l : L) (hp : p ∈ l) : ∃ l : L, p ∈ l ∧ q ∈ l := by
    by_cases hpq : p = q
    · exact ⟨l, hp, hpq ▸ hp⟩
    · exact (HasLines.existsUnique_line P L p q hpq).exists
  by_cases hA : A = A'
  · obtain ⟨l, hl⟩ := hline A Z ab hAab
    exact ⟨l, by grind⟩
  by_cases hB : B = B'
  · obtain ⟨l, hl⟩ := hline B Y ab hBab
    exact ⟨l, by grind⟩
  by_cases hC : C = C'
  · obtain ⟨l, hl⟩ := hline C X ac hCac
    exact ⟨l, by grind⟩
  by_cases hOA : O = A
  · exact ⟨bc', by grind⟩
  by_cases hOA' : O = A'
  · exact ⟨bc, by grind⟩
  by_cases hOB : O = B
  · exact ⟨ac', by grind⟩
  by_cases hOB' : O = B'
  · exact ⟨ac, by grind⟩
  by_cases hOC : O = C
  · exact ⟨ab', by grind⟩
  by_cases hOC' : O = C'
  · exact ⟨ab, by grind⟩
  exact IsPerspective.exists_line (O := O) (A := A) (B := B) (C := C) (A' := A') (B' := B')
    (C' := C') (a := a) (b := b) (c := c) (ab := ab) (ac := ac) (bc := bc) (ab' := ab')
    (ac' := ac') (bc' := bc') h (by constructor <;> grind)

end Configuration
