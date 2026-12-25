/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.Preadditive.IsIso
import TauCeti.CategoryTheory.Triangulated.Biproduct

/-!
# Homotopy cartesian squares detected by two classes of objects

A commutative square

```
E  --a-->  E₁
|b         |c
E₂ --d-->  Y
```

in a pretriangulated category is *homotopy cartesian* if `(a, b)` and `(c, -d)` are the first two
morphisms of a distinguished triangle `E ⟶ E₁ ⊞ E₂ ⟶ Y ⟶ E⟦1⟧`. Let `P` and `Q` be classes of
objects stable under the shift by `1`, and `R` a triangulated subcategory closed under isomorphisms,
such that a morphism that is both `P`-local and `Q`-local is `R`-local. Then a square of objects of
`R` is homotopy cartesian as soon as its horizontal morphisms are `P`-local and its vertical
morphisms are `Q`-local
(`CategoryTheory.Pretriangulated.exists_distTriang_of_isLocal`).

This is the formal part of descent for a cover by two closed subsets: if completing along `Z₁` is
the reflection onto `P`, along `Z₂` the reflection onto `Q`, and along `Z₁ ∪ Z₂` the reflection onto
`R`, then the completion along the union is glued from the completions along `Z₁` and `Z₂` over
the iterated completion.
-/

public section

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P Q R : ObjectProperty C}

/-- **Recognition of homotopy cartesian squares.** Let `P` and `Q` be classes of objects stable
under the shift by `1`, and `R` a triangulated subcategory closed under isomorphisms. Suppose that
every morphism that is both `P`-local and `Q`-local is `R`-local. Then a commutative square
`a ≫ c = b ≫ d` of objects of `R` with `a` and `d` `P`-local and `b` and `c` `Q`-local is homotopy
cartesian. -/
theorem Pretriangulated.exists_distTriang_of_isLocal [P.IsStableUnderShiftBy (1 : ℤ)]
    [Q.IsStableUnderShiftBy (1 : ℤ)] [R.IsTriangulated] [R.IsClosedUnderIsomorphisms]
    (hPQR : P.isLocal ⊓ Q.isLocal ≤ R.isLocal) {E E₁ E₂ Y : C} (hE : R E) (hE₁ : R E₁) (hE₂ : R E₂)
    (hY : R Y) {a : E ⟶ E₁} {b : E ⟶ E₂} {c : E₁ ⟶ Y} {d : E₂ ⟶ Y} (ha : P.isLocal a)
    (hb : Q.isLocal b) (hc : Q.isLocal c) (hd : P.isLocal d) (h : a ≫ c = b ≫ d) :
    ∃ δ : Y ⟶ E⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift a b) (biprod.desc c (-d)) δ ∈ distTriang C := by
  obtain ⟨K, k, δ, hT⟩ := distinguished_cocone_triangle₁ (biprod.desc c (-d))
  have hK : R K := ObjectProperty.ext_of_isTriangulatedClosed₁ R _ hT
    (R.prop_biprod_of_isClosedUnderBinaryProducts hE₁ hE₂) hY
  -- The square factors through the fibre `K`, by a morphism `φ` that is `P`-local and `Q`-local.
  obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hT (biprod.lift a b) (by simp [h])
  dsimp at φ hφ
  have hfst : P.isLocal (k ≫ biprod.fst) := isLocal_comp_biprod_fst hT (by
    simpa using P.isLocal.comp_mem _ _ hd (P.isLocal_of_isIso (-𝟙 Y)))
  have hsnd : Q.isLocal (k ≫ biprod.snd) := isLocal_comp_biprod_snd hT (by simpa using hc)
  have hφR : R.isLocal φ := hPQR _
    ⟨P.isLocal.of_postcomp _ _ hfst (by rwa [← Category.assoc, ← hφ, biprod.lift_fst]),
      Q.isLocal.of_postcomp _ _ hsnd (by rwa [← Category.assoc, ← hφ, biprod.lift_snd])⟩
  have := (R.isLocal_iff_isIso φ hE hK).1 hφR
  refine ⟨δ ≫ (inv φ)⟦(1 : ℤ)⟧', ?_⟩
  simpa [← hφ] using distinguished_mk_of_iso₁ hT (asIso φ).symm

end CategoryTheory
