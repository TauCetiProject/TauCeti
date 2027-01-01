/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal

/-!
# Hom-orthogonal families

Isomorphic members of a hom-orthogonal family have the same index, as soon as one of them has more
than one endomorphism.

## Dual families of morphisms through a hom-orthogonal family

Families `p i : S ⟶ X` and `q i : X ⟶ S` of morphisms are dual if `p i ≫ q j` is `𝟙 S` for `i = j`
and `0` otherwise. Dual families can be composed in two steps. Let `T : C ⥤ D` be a functor that
preserves zero morphisms, for instance the tensor product with an object in a preadditive monoidal
category. From dual families between the members of a hom-orthogonal family `S` and `X`, and dual
families between the objects `T (S e)` and `Z`, one gets dual families between `T X` and `Z`,
indexed by the paths `X → S e → Z`. This needs neither bases nor a linear structure.

## Main results

* `CategoryTheory.HomOrthogonal.eq_of_iso`: isomorphic members have the same index;
* `CategoryTheory.HomOrthogonal.comp_map_comp_map_comp`: the composites of two dual families through
  a functor are dual.
-/

public section

open CategoryTheory CategoryTheory.Limits

/-- Isomorphic members of a hom-orthogonal family have the same index, if one of them has more than
one endomorphism. -/
theorem CategoryTheory.HomOrthogonal.eq_of_iso {C : Type*} [Category* C] {ι : Type*} {S : ι → C}
    (hS : HomOrthogonal S) {i j : ι} [Nontrivial (End (S i))] (e : S i ≅ S j) : i = j := by
  by_contra h
  have : Subsingleton (S i ⟶ S j) := hS h
  refine not_subsingleton (End (S i)) ⟨fun f g ↦ End.ext ?_⟩
  rw [← cancel_mono e.hom]
  exact Subsingleton.elim _ _

/-- **Dual composites in two steps.** Let `T` be a functor that preserves zero morphisms, and `S` a
hom-orthogonal family. Let `p e` and `q e` be dual families of morphisms `S e ⟶ X` and `X ⟶ S e`,
and let `r e` and `s e` be dual families of morphisms `Z ⟶ T (S e)` and `T (S e) ⟶ Z`, for every
`e`. Then the composites `Z ⟶ T (S e) ⟶ T X` and `T X ⟶ T (S e) ⟶ Z` are dual families, indexed by
the triples `(e, i, j)`. -/
theorem CategoryTheory.HomOrthogonal.comp_map_comp_map_comp {C D : Type*} [Category* C]
    [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D] {ι : Type*} {S : ι → C}
    (hS : HomOrthogonal S) (T : C ⥤ D) [T.PreservesZeroMorphisms] {X : C} {Z : D}
    {κ μ : ι → Type*} [∀ e, DecidableEq (κ e)] [∀ e, DecidableEq (μ e)]
    [DecidableEq (Σ e, κ e × μ e)] {p : ∀ e, κ e → (S e ⟶ X)} {q : ∀ e, κ e → (X ⟶ S e)}
    (hpq : ∀ e i i', p e i ≫ q e i' = if i = i' then 𝟙 (S e) else 0)
    {r : ∀ e, μ e → (Z ⟶ T.obj (S e))} {s : ∀ e, μ e → (T.obj (S e) ⟶ Z)}
    (hrs : ∀ e j j', r e j ≫ s e j' = if j = j' then 𝟙 Z else 0) (x x' : Σ e, κ e × μ e) :
    (r x.1 x.2.2 ≫ T.map (p x.1 x.2.1)) ≫ T.map (q x'.1 x'.2.1) ≫ s x'.1 x'.2.2 =
      if x = x' then 𝟙 Z else 0 := by
  obtain ⟨e, i, j⟩ := x
  obtain ⟨e', i', j'⟩ := x'
  dsimp only
  rw [Category.assoc, ← T.map_comp_assoc]
  obtain rfl | he := eq_or_ne e e'
  · obtain rfl | hi := eq_or_ne i i'
    · simp [hpq, hrs]
    · simp [hpq, hi]
  · rw [hS.eq_zero he (p e i ≫ q e' i')]
    simp [he]
