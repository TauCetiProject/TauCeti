/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CommSq
public import TauCeti.Algebra.Homology.Homotopy

/-!
# Homotopy-commutative squares and commutative squares

`Homotopy.ofCommSq` transports a homotopy-commutative square of homological complexes to another one
along a cube whose four remaining faces commute strictly, when the edge at the initial vertex is an
isomorphism. The faces are given as `CategoryTheory.CommSq`, so they can be pasted from smaller
squares with `CommSq.horiz_comp` and `CommSq.vert_comp`. Its components are computed by
`Homotopy.ofCommSq_hom`.
-/

public section

open CategoryTheory

namespace Homotopy

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {A B D Z A' B' D' Z' : HomologicalComplex C c} {a : A ⟶ B} {b : B ⟶ Z} {d : A ⟶ D} {z : D ⟶ Z}
  {a' : A' ⟶ B'} {b' : B' ⟶ Z'} {d' : A' ⟶ D'} {z' : D' ⟶ Z'}

/-- **Transport of a homotopy-commutative square along a cube.** Let the square `a ≫ b`, `d ≫ z`
commute up to homotopy, and let `e`, `β`, `δ` and `ζ` map its vertices to those of a square
`a' ≫ b'`, `d' ≫ z'`, so that the four remaining faces of the cube commute. If `e`, the map at the
initial vertex, is an isomorphism, then the second square commutes up to homotopy as well. -/
def ofCommSq (H : Homotopy (a ≫ b) (d ≫ z)) {e : A ≅ A'} {β : B ⟶ B'} {δ : D ⟶ D'} {ζ : Z ⟶ Z'}
    (ha : CommSq e.hom a a' β) (hb : CommSq β b b' ζ) (hd : CommSq e.hom d d' δ)
    (hz : CommSq δ z z' ζ) : Homotopy (a' ≫ b') (d' ≫ z') :=
  H.compLeftRightOfEq e.inv ζ
    (by rw [Iso.eq_inv_comp, (ha.vert_comp hb).w])
    (by rw [Iso.eq_inv_comp, (hd.vert_comp hz).w])

/-- The components of `Homotopy.ofCommSq` are those of the given homotopy, precomposed with the
inverse of the map at the initial vertex and postcomposed with the map at the final one. -/
@[simp]
lemma ofCommSq_hom (H : Homotopy (a ≫ b) (d ≫ z)) {e : A ≅ A'} {β : B ⟶ B'} {δ : D ⟶ D'}
    {ζ : Z ⟶ Z'} (ha : CommSq e.hom a a' β) (hb : CommSq β b b' ζ) (hd : CommSq e.hom d d' δ)
    (hz : CommSq δ z z' ζ) (p q : ι) :
    (H.ofCommSq ha hb hd hz).hom p q = e.inv.f p ≫ H.hom p q ≫ ζ.f q := by
  simp [ofCommSq]

end Homotopy
