/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Orthogonals of families and shift closures

An object lies in the right orthogonal of a family if every map from each member of the
family to that object vanishes. Dually, the left orthogonal is tested by maps to each
member. For a subfamily indexed by the complement of a set, this gives a support test.

In a preadditive category with a shift by `ℤ`, the condition that every map from `X` to every
shift `Y⟦n⟧` vanishes describes the left orthogonal of the shifts of `Y`
(`CategoryTheory.ObjectProperty.leftOrthogonal_shiftClosure_singleton_iff`). Symmetrically, the
right orthogonal of the shifts of the objects satisfying `P` consists of the `Y` such that every
map from such an object to every shift of `Y` vanishes
(`CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_iff`). In a pretriangulated category
both are triangulated subcategories, by Mathlib's `CategoryTheory.Triangulated.Orthogonal`, and in
a derived category they express the vanishing of derived `Hom` complexes, since `Hom(X, Y⟦n⟧)` is
the `n`-th cohomology of `RHom(X, Y)`.

For a linear category, `TauCeti.isZero_of_forall_exists_smul_eq_zero` detects zero objects
using scalars that act as monomorphisms and a class whose right orthogonal consists of zero objects.

Both descriptions rest on `CategoryTheory.forall_shift_hom_eq_zero_iff`: every map `X⟦a⟧ ⟶ Y`
vanishes if and only if every map `X ⟶ Y⟦b⟧` does, where `a + b = 0`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-- To test right orthogonality to a family it suffices to test maps from its members. -/
theorem rightOrthogonal_ofObj_iff {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type*} (P : ι → C) (M : C) :
    (ObjectProperty.ofObj P).rightOrthogonal M ↔ ∀ j (f : P j ⟶ M), f = 0 := by
  refine ⟨fun h j f ↦ h f ⟨j⟩, ?_⟩
  rintro h _ f ⟨j⟩
  exact h j f

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {J : Type*} (E : J → C) (M : C)

/-- Left orthogonality to a family can be checked on its members. -/
theorem leftOrthogonal_ofObj_iff :
    (ObjectProperty.ofObj E).leftOrthogonal M ↔ ∀ j (f : M ⟶ E j), f = 0 := by
  refine ⟨fun h j f ↦ h f ⟨j⟩, ?_⟩
  rintro h _ f ⟨j⟩
  exact h j f

/-- The left orthogonal of the excluded objects consists of objects whose nonzero
maps to the family all have allowed labels. -/
theorem leftOrthogonal_ofObj_compl_iff (s : Set J) :
    (ObjectProperty.ofObj fun j : {j // j ∉ s} ↦ E j).leftOrthogonal M ↔
      ∀ j, (∃ f : M ⟶ E j, f ≠ 0) → j ∈ s := by
  rw [leftOrthogonal_ofObj_iff]
  constructor
  · rintro h j ⟨f, hf⟩
    by_contra hj
    exact hf (h ⟨j, hj⟩ f)
  · intro h j f
    by_contra hf
    exact j.property (h j ⟨f, hf⟩)

/-- Let `Q` be a class of objects whose right orthogonal contains only zero objects. An object `X`
is zero if each morphism from an object of `Q` to `X` is killed by a scalar that acts on `X` as a
monomorphism. -/
theorem isZero_of_forall_exists_smul_eq_zero {C : Type*} [Category* C] [Preadditive C]
    {R : Type*} [Semiring R] [Linear R C] {Q : ObjectProperty C}
    (hQ : Q.rightOrthogonal ≤ IsZero) {X : C}
    (h : ∀ K, Q K → ∀ f : K ⟶ X, ∃ s : R, Mono (s • 𝟙 X) ∧ s • f = 0) : IsZero X := by
  apply hQ
  rw [ObjectProperty.rightOrthogonal_iff]
  intro K f hK
  obtain ⟨s, hs, hf⟩ := h K hK f
  rw [← cancel_mono (s • 𝟙 X), zero_comp, Linear.comp_smul, Category.comp_id, hf]

end TauCeti

namespace CategoryTheory

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]

/-- Every map `X⟦a⟧ ⟶ Y` vanishes if and only if every map `X ⟶ Y⟦b⟧` does, where `a + b = 0`. -/
lemma forall_shift_hom_eq_zero_iff [∀ n : ℤ, (shiftFunctor D n).Additive] (X Y : D) {a b : ℤ}
    (h : a + b = 0) : (∀ φ : X⟦a⟧ ⟶ Y, φ = 0) ↔ ∀ φ : X ⟶ Y⟦b⟧, φ = 0 := by
  let e : Y⟦b⟧⟦a⟧ ≅ Y := (shiftFunctorCompIsoId D b a (by omega)).app Y
  constructor
  · intro H ψ
    apply (shiftFunctor D a).map_injective
    rw [Functor.map_zero, ← cancel_mono e.hom, Limits.zero_comp]
    exact H _
  · intro H φ
    obtain ⟨ψ, hψ⟩ := (shiftFunctor D a).map_surjective (φ ≫ e.inv)
    rw [← cancel_mono e.inv, Limits.zero_comp, ← hψ, H ψ, Functor.map_zero]

namespace ObjectProperty

/-- An object lies in the left orthogonal of the shifts of `Y` if and only if every map from it to
every shift of `Y` vanishes. -/
lemma leftOrthogonal_shiftClosure_singleton_iff (X Y : D) :
    ((singleton Y).shiftClosure ℤ).leftOrthogonal X ↔ ∀ (n : ℤ) (φ : X ⟶ Y⟦n⟧), φ = 0 := by
  refine ⟨fun h n φ ↦ h φ ⟨Y, n, Iso.refl _, by simp⟩, ?_⟩
  rintro h Z φ ⟨_, n, e, ⟨⟩⟩
  rw [← cancel_mono e.hom, Limits.zero_comp]
  exact h n _

/-- An object lies in the right orthogonal of the shifts of the objects satisfying `P` if and only
if every map from such an object to every shift of it vanishes. -/
lemma rightOrthogonal_shiftClosure_iff [∀ n : ℤ, (shiftFunctor D n).Additive]
    (P : ObjectProperty D) (Y : D) :
    (P.shiftClosure ℤ).rightOrthogonal Y ↔ ∀ X, P X → ∀ (n : ℤ) (φ : X ⟶ Y⟦n⟧), φ = 0 := by
  refine ⟨fun h X hX n ↦ (forall_shift_hom_eq_zero_iff X Y (neg_add_cancel n)).1
    fun ψ ↦ h ψ ⟨X, -n, Iso.refl _, hX⟩, ?_⟩
  rintro h Z φ ⟨X, a, e, hX⟩
  rw [← cancel_epi e.inv, Limits.comp_zero]
  exact (forall_shift_hom_eq_zero_iff X Y (add_neg_cancel a)).2 (h X hX (-a)) _

end ObjectProperty

end CategoryTheory
