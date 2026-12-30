/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Pushout and pullback squares from exact Mayer–Vietoris sequences

For a commutative square
```
P --a--> B
|        |
b        c
v        v
D --d--> Z
```
in a preadditive category, Mathlib attaches two short complexes `P ⟶ B ⊞ D ⟶ Z`:
`CategoryTheory.CommSq.shortComplex`, with maps `(a, -b)` and `(c, d)`, whose cokernel property
is the pushout property (`CategoryTheory.CommSq.isColimitEquivIsColimitCokernelCofork`), and
`CategoryTheory.CommSq.shortComplex'`, with maps `(a, b)` and
`(c, -d)`, whose kernel property is the pullback property
(`CategoryTheory.CommSq.isLimitEquivIsLimitKernelFork`). Changing the sign of the summand `D`
identifies them (`CategoryTheory.CommSq.shortComplexIsoShortComplex'`).

A map of commutative squares induces a map of the first short complexes
(`CategoryTheory.CommSq.shortComplexMap`). Exactness of the second one only depends on the final
corner up to isomorphism (`CategoryTheory.CommSq.exact_shortComplex'_of_comp_iso`).

Mayer–Vietoris sequences have the shape of `CategoryTheory.CommSq.shortComplex`. When this short
complex is exact, the square is
* a pushout if the second map is an epimorphism and the category is balanced
  (`CategoryTheory.IsPushout.of_exact_shortComplex`),
* a pullback if the first map is a monomorphism and the category is abelian
  (`CategoryTheory.IsPullback.of_exact_shortComplex`).
-/

public section

namespace CategoryTheory

open Limits

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- The two short complexes `P ⟶ B ⊞ D ⟶ Z` of a commutative square, with maps `(a, -b)`,
`(c, d)` and with maps `(a, b)`, `(c, -d)`, are isomorphic through the sign change of the summand
`D`. -/
-- The body is exposed so that `simps!` can state its components, among them the sign change
-- `biprod.map (𝟙 B) (-𝟙 D)` on the middle term, as definitional simp lemmas.
@[expose, simps!]
noncomputable def CommSq.shortComplexIsoShortComplex' {P B D Z : C} {a : P ⟶ B} {b : P ⟶ D}
    {c : B ⟶ Z} {d : D ⟶ Z} [HasBinaryBiproduct B D] (sq : CommSq a b c d) :
    sq.shortComplex ≅ sq.shortComplex' :=
  ShortComplex.isoMk (Iso.refl _)
    (show B ⊞ D ≅ B ⊞ D from
      { hom := biprod.map (𝟙 B) (-𝟙 D)
        inv := biprod.map (𝟙 B) (-𝟙 D)
        hom_inv_id := by apply biprod.hom_ext' <;> simp
        inv_hom_id := by apply biprod.hom_ext' <;> simp })
    (Iso.refl _)
    (by dsimp [CommSq.shortComplex, CommSq.shortComplex']; apply biprod.hom_ext <;> simp)
    (by dsimp [CommSq.shortComplex, CommSq.shortComplex']; apply biprod.hom_ext' <;> simp)

/-- The map of short complexes `X₁ ⟶ X₂ ⊞ X₃ ⟶ X₄` induced by a map of commutative squares: it is
`φ₁`, `biprod.map φ₂ φ₃` and `φ₄` on the three terms. -/
-- The body is exposed so that `simps` can state its components as definitional simp lemmas.
@[expose, simps]
noncomputable def CommSq.shortComplexMap {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
    [HasBinaryBiproduct X₂ X₃] [HasBinaryBiproduct Y₂ Y₃] (sq : CommSq t l r b)
    (sq' : CommSq t' l' r' b') {φ₁ : X₁ ⟶ Y₁} {φ₂ : X₂ ⟶ Y₂} {φ₃ : X₃ ⟶ Y₃} {φ₄ : X₄ ⟶ Y₄}
    (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l') (hr : r ≫ φ₄ = φ₂ ≫ r')
    (hb : b ≫ φ₄ = φ₃ ≫ b') : sq.shortComplex ⟶ sq'.shortComplex where
  τ₁ := φ₁
  τ₂ := biprod.map φ₂ φ₃
  τ₃ := φ₄
  comm₁₂ := by apply biprod.hom_ext <;> simp [ht, hl]
  comm₂₃ := by apply biprod.hom_ext' <;> simp [hr, hb]

/-- Exactness of `X₁ ⟶ X₂ ⊞ X₃ ⟶ X₄` only depends on `X₄` up to isomorphism. -/
theorem CommSq.exact_shortComplex'_of_comp_iso {X₁ X₂ X₃ X₄ Y₄ : C} [HasBinaryBiproduct X₂ X₃]
    {f₁ : X₁ ⟶ X₂} {f₂ : X₁ ⟶ X₃} {g₁ : X₂ ⟶ X₄} {g₂ : X₃ ⟶ X₄} {h₁ : X₂ ⟶ Y₄} {h₂ : X₃ ⟶ Y₄}
    (e : X₄ ≅ Y₄) {sq : CommSq f₁ f₂ g₁ g₂} (hsq : sq.shortComplex'.Exact)
    (sq' : CommSq f₁ f₂ h₁ h₂) (h₁e : g₁ ≫ e.hom = h₁) (h₂e : g₂ ≫ e.hom = h₂) :
    sq'.shortComplex'.Exact := by
  subst h₁e h₂e
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := sq.shortComplex')
    (S₂ := sq'.shortComplex') (Iso.refl _) (Iso.refl _) e) hsq

/-- **A pushout square from an exact Mayer–Vietoris sequence.** In a balanced preadditive
category, a commutative square is a pushout if the sequence `P ⟶ B ⊞ D ⟶ Z` with maps
`(a, -b)` and `(c, d)` is exact and ends in an epimorphism. -/
theorem IsPushout.of_exact_shortComplex [Balanced C] {P B D Z : C} {a : P ⟶ B} {b : P ⟶ D}
    {c : B ⟶ Z} {d : D ⟶ Z} [HasBinaryBiproduct B D] (sq : CommSq a b c d)
    (hex : sq.shortComplex.Exact) [Epi sq.shortComplex.g] : IsPushout a b c d :=
  IsPushout.of_isColimit' sq (sq.isColimitEquivIsColimitCokernelCofork.symm hex.gIsCokernel)

end Preadditive

namespace IsPullback

variable {C : Type*} [Category* C] [Abelian C]

/-- **A pullback square from an exact Mayer–Vietoris sequence.** A commutative square with sides
`a`, `b`, `c` and `d` is a pullback square if the sequence `P ⟶ B ⊞ D ⟶ Z` with maps `(a, -b)` and
`(c, d)` (`CategoryTheory.CommSq.shortComplex`) is exact and begins with a monomorphism. -/
theorem of_exact_shortComplex {P B D Z : C} {a : P ⟶ B} {b : P ⟶ D} {c : B ⟶ Z} {d : D ⟶ Z}
    (sq : CommSq a b c d) (hex : sq.shortComplex.Exact) (hmono : Mono sq.shortComplex.f) :
    IsPullback a b c d := by
  obtain ⟨hex', _⟩ :=
    (ShortComplex.exact_and_mono_f_iff_of_iso sq.shortComplexIsoShortComplex').1 ⟨hex, hmono⟩
  exact IsPullback.of_isLimit (sq.isLimitEquivIsLimitKernelFork.symm hex'.fIsKernel)

end IsPullback

end CategoryTheory
