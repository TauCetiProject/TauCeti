/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

/-!
# The dual basis of a basis of morphisms to a member of a split simple family

Let `S` be a split simple family (`TauCeti.IsSplitSimpleFamily`) of an `R`-linear category, for a
commutative semiring `R`. Composition is a perfect pairing of `S i ⟶ X` with `X ⟶ S i`, with values
in the scalars, so every finite basis of `X ⟶ S i` has a dual basis of `S i ⟶ X`
(`TauCeti.IsSplitSimpleFamily.exists_homToDual`). This file names it. It is the only family that is
dual to the given basis. Dual bases transform by transposed matrices.

Dual families can also be composed in two steps. Let `T : C ⥤ D` be a functor that preserves zero
morphisms, for instance the tensor product with an object in a preadditive monoidal category. From
dual families between the members of a hom-orthogonal family `S` and `X`, and dual families between
the objects `T (S e)` and `Z`, one gets dual families between `T X` and `Z`, indexed by the paths
`X → S e → Z`. This needs neither bases nor a linear structure.

## Main definitions

* `TauCeti.IsSplitSimpleFamily.homToDual`: the basis of `S i ⟶ X` dual to a basis of `X ⟶ S i`.

## Main results

* `TauCeti.IsSplitSimpleFamily.homToDual_comp`: the duality.
* `TauCeti.IsSplitSimpleFamily.eq_homToDual`: a dual family is the dual basis.
* `TauCeti.IsSplitSimpleFamily.homToDual_comp_of_comp_eq_sum`: if a morphism `X ⟶ Y` has a matrix on
  bases of `Y ⟶ S i` and `X ⟶ S i`, it has the transposed matrix on the dual bases.
* `CategoryTheory.HomOrthogonal.comp_map_comp_map_comp`: the composites of two dual families through
  a functor are dual.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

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

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
  {i : ι} {X : C} {κ : Type*} [Finite κ]

open scoped Classical in
/-- The **dual basis** of a basis `c` of `X ⟶ S i`: the basis of `S i ⟶ X` whose composites with
the members of `c` are `𝟙 (S i)` or `0`. -/
def homToDual (c : Module.Basis κ R (X ⟶ S i)) : Module.Basis κ R (S i ⟶ X) :=
  (hS.exists_homToDual i X c).choose

/-- The dual basis is dual to the given basis under composition. -/
@[reassoc (attr := simp)]
theorem homToDual_comp [DecidableEq κ] (c : Module.Basis κ R (X ⟶ S i)) (j k : κ) :
    hS.homToDual c j ≫ c k = if j = k then 𝟙 (S i) else 0 := by
  rw [homToDual]
  generalize_proofs h
  -- `h` states the duality with the classical decidable equality of `κ`.
  convert h.choose_spec j k

/-- A family dual to a basis of `X ⟶ S i` is its dual basis. -/
theorem eq_homToDual [DecidableEq κ] {c : Module.Basis κ R (X ⟶ S i)} {b : κ → (S i ⟶ X)}
    (h : ∀ j k, b j ≫ c k = if j = k then 𝟙 (S i) else 0) : b = hS.homToDual c :=
  funext fun j ↦ hS.hom_ext_of_basis c fun k ↦ by rw [h, homToDual_comp]

/-- **Transposition.** If `f : X ⟶ Y` carries a basis of `Y ⟶ S i` to combinations of a basis of
`X ⟶ S i`, then it carries the dual basis of the second to combinations of the dual basis of the
first, with the transposed coefficients. -/
theorem homToDual_comp_of_comp_eq_sum {Y : C} {μ μ' : Type*} [Fintype μ] [Fintype μ']
    {c : Module.Basis μ R (X ⟶ S i)} {c' : Module.Basis μ' R (Y ⟶ S i)} {f : X ⟶ Y}
    {M : μ → μ' → R} (h : ∀ k, f ≫ c' k = ∑ j, M j k • c j) (j : μ) :
    hS.homToDual c j ≫ f = ∑ k, M j k • hS.homToDual c' k := by
  classical
  refine hS.hom_ext_of_basis c' fun k ↦ ?_
  rw [Category.assoc, h]
  simp [Preadditive.comp_sum, Preadditive.sum_comp]

end TauCeti.IsSplitSimpleFamily
