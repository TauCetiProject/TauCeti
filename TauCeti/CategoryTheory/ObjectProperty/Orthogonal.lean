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
public import TauCeti.CategoryTheory.ObjectProperty.Shift

/-!
# Orthogonals of families and shift closures

An object lies in the right orthogonal of a family if every map from each member of the
family to that object vanishes. Dually, the left orthogonal is tested by maps to each
member. For a subfamily indexed by the complement of a set, this gives a support test.

In a preadditive category with a shift by `ℤ`, the condition that every map from `X` to every
shift `Y⟦n⟧` vanishes describes the left orthogonal of the shifts of `Y`
(`CategoryTheory.ObjectProperty.leftOrthogonal_shiftClosure_singleton_iff`). The condition that
every map from every shift `X⟦n⟧` to `Y` vanishes describes the right orthogonal of the shifts of
`X` (`CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_singleton_iff`). In the full
subcategory of a property stable under the shifts, these maps may be taken in the ambient category
(`CategoryTheory.ObjectProperty.FullSubcategory.rightOrthogonal_shiftClosure_singleton_iff`).
Symmetrically, the right orthogonal of the shifts of the objects satisfying `P` consists of the `Y`
such that every map from such an object to every shift of `Y` vanishes
(`CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_iff`). In a pretriangulated category
both are triangulated subcategories, by Mathlib's `CategoryTheory.Triangulated.Orthogonal`, and in
a derived category they express the vanishing of derived `Hom` complexes, since `Hom(X, Y⟦n⟧)` is
the `n`-th cohomology of `RHom(X, Y)`.

Both descriptions rest on `CategoryTheory.forall_shift_hom_eq_zero_iff`: every map `X⟦a⟧ ⟶ Y`
vanishes if and only if every map `X ⟶ Y⟦b⟧` does, where `a + b = 0`.

For an adjunction `F ⊣ G`, the right orthogonal of the image of `P` under `F` is the inverse image
of the right orthogonal of `P` under `G` (`CategoryTheory.Adjunction.rightOrthogonal_map`). In
particular, the right orthogonal of the essential image of `F` consists of the objects that `G`
sends to zero (`CategoryTheory.Adjunction.rightOrthogonal_essImage_iff`). If `F`
only carries `P` into some class `Q`, then `G` carries the right orthogonal of `Q` into that of `P`
(`CategoryTheory.Adjunction.rightOrthogonal_le_inverseImage`), and dually for left orthogonals
(`CategoryTheory.Adjunction.leftOrthogonal_le_inverseImage`). If only zero objects are right
orthogonal to `P`, then the same holds for the image of `P` if and only if `G` detects zero objects
(`CategoryTheory.Adjunction.rightOrthogonal_map_le_isZero_iff`). If `F` commutes with the shifts,
the same criterion holds for the shifts of `P`
(`CategoryTheory.Adjunction.rightOrthogonal_shiftClosure_map_le_isZero_iff`). It is satisfied if `G`
is faithful (`CategoryTheory.Adjunction.rightOrthogonal_shiftClosure_map_eq_isZero`).

For a linear category, `TauCeti.isZero_of_forall_exists_smul_eq_zero` detects zero objects
using scalars that act as monomorphisms and a class whose right orthogonal consists of zero objects.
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

namespace CategoryTheory

open Limits ObjectProperty

section HasZeroMorphisms

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- An object is left orthogonal to all objects if and only if it is zero. -/
@[simp]
theorem ObjectProperty.leftOrthogonal_top : (⊤ : ObjectProperty C).leftOrthogonal = IsZero := by
  ext X
  rw [leftOrthogonal_iff]
  exact ⟨fun h ↦ (IsZero.iff_id_eq_zero X).mpr (h (𝟙 X) trivial), fun h Y f _ ↦ h.eq_of_src f 0⟩

/-- An object is right orthogonal to all objects if and only if it is zero. -/
@[simp]
theorem ObjectProperty.rightOrthogonal_top : (⊤ : ObjectProperty C).rightOrthogonal = IsZero := by
  ext Y
  rw [rightOrthogonal_iff]
  exact ⟨fun h ↦ (IsZero.iff_id_eq_zero Y).mpr (h (𝟙 Y) trivial), fun h X f _ ↦ h.eq_of_tgt f 0⟩

/-- An object lies in the right orthogonal of the shifts of `X` if and only if every map to it from
every shift of `X` vanishes. -/
theorem ObjectProperty.rightOrthogonal_shiftClosure_singleton_iff {A : Type*} [AddMonoid A]
    [HasShift C A] (X Y : C) :
    ((singleton X).shiftClosure A).rightOrthogonal Y ↔ ∀ (a : A) (φ : X⟦a⟧ ⟶ Y), φ = 0 := by
  refine ⟨fun h a φ ↦ h φ ⟨X, a, Iso.refl _, by simp⟩, ?_⟩
  rintro h Z φ ⟨_, a, e, ⟨⟩⟩
  rw [← cancel_epi e.inv, comp_zero]
  exact h a _

/-- In the full subcategory of a property `P` stable under the shifts, an object `Y` lies in the
right orthogonal of the shifts of `X` if and only if every map in the ambient category from a shift
of `X` to `Y` vanishes. -/
theorem ObjectProperty.FullSubcategory.rightOrthogonal_shiftClosure_singleton_iff {A : Type*}
    [AddMonoid A] [HasShift C A] {P : ObjectProperty C} [P.IsStableUnderShift A]
    (X Y : P.FullSubcategory) :
    ((singleton X).shiftClosure A).rightOrthogonal Y ↔ ∀ (a : A) (φ : X.obj⟦a⟧ ⟶ Y.obj), φ = 0 := by
  rw [ObjectProperty.rightOrthogonal_shiftClosure_singleton_iff]
  refine forall_congr' fun a ↦ ⟨fun h φ ↦ ?_, fun h φ ↦ ?_⟩
  · -- `φ` corresponds to a map `X⟦a⟧ ⟶ Y` of the subcategory through `P.ι.commShiftIso a`.
    let e := (P.ι.commShiftIso a).app X
    rw [← cancel_epi e.hom, comp_zero]
    simpa only [homMk_hom, zero_hom] using congrArg (·.hom) (h (homMk (e.hom ≫ φ)))
  · ext
    rw [zero_hom, ← cancel_epi ((P.ι.commShiftIso a).inv.app X), comp_zero]
    exact h _

/-- If shifts of `X` detect zero objects among objects satisfying `P` in the ambient category,
their right orthogonal in the full subcategory consists exactly of zero objects. -/
theorem ObjectProperty.FullSubcategory.rightOrthogonal_shiftClosure_singleton_eq_isZero
    {A : Type*} [AddMonoid A] [HasShift C A] {P : ObjectProperty C}
    [P.IsStableUnderShift A] (X : P.FullSubcategory)
    (hgen : ∀ Y, P Y → (∀ (a : A) (f : X.obj⟦a⟧ ⟶ Y), f = 0) → IsZero Y) :
    ((singleton X).shiftClosure A).rightOrthogonal = IsZero := by
  ext Y
  rw [rightOrthogonal_shiftClosure_singleton_iff]
  exact ⟨fun h ↦ IsZero.of_full_of_faithful_of_isZero P.ι Y (hgen Y.obj Y.property h),
    fun h a f ↦ (P.ι.map_isZero h).eq_of_tgt f 0⟩

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj in
/-- If a left adjoint functor `F` carries `P` into `Q`, then its right adjoint carries the right
orthogonal of `Q` into the right orthogonal of `P`. -/
theorem Adjunction.rightOrthogonal_le_inverseImage {P : ObjectProperty C} {Q : ObjectProperty D}
    (h : P ≤ Q.inverseImage F) : Q.rightOrthogonal ≤ P.rightOrthogonal.inverseImage G :=
  fun _ hY X _ hX ↦ (adj.homEquiv X _).symm.injective
    ((hY _ (h X hX)).trans (hY _ (h X hX)).symm)

include adj in
/-- If a right adjoint functor `G` carries `Q` into `P`, then its left adjoint carries the left
orthogonal of `P` into the left orthogonal of `Q`. -/
theorem Adjunction.leftOrthogonal_le_inverseImage {P : ObjectProperty C} {Q : ObjectProperty D}
    (h : Q ≤ P.inverseImage G) : P.leftOrthogonal ≤ Q.leftOrthogonal.inverseImage F :=
  fun X hX Y _ hY ↦ (adj.homEquiv X Y).injective ((hX _ (h Y hY)).trans (hX _ (h Y hY)).symm)

include adj in
/-- The objects that are right orthogonal to the image of `P` under a left adjoint functor are the
objects whose image under the right adjoint functor is right orthogonal to `P`. -/
theorem Adjunction.rightOrthogonal_map (P : ObjectProperty C) :
    (P.map F).rightOrthogonal = P.rightOrthogonal.inverseImage G := by
  refine le_antisymm (adj.rightOrthogonal_le_inverseImage fun _ hX ↦ P.prop_map_obj F hX)
    fun Y h Z f hZ ↦ ?_
  obtain ⟨X, hX, ⟨e⟩⟩ := (P.prop_map_iff F Z).mp hZ
  have : Subsingleton (F.obj X ⟶ Y) := (adj.homEquiv X Y).subsingleton_congr.mpr
    (subsingleton_of_forall_eq 0 fun g ↦ h g hX)
  rw [← cancel_epi e.hom]
  exact Subsingleton.elim _ _

include adj in
/-- For an adjunction between categories with zero morphisms, an object is right orthogonal to the
essential image of the left adjoint if and only if the right adjoint sends it to zero. -/
theorem Adjunction.rightOrthogonal_essImage_iff (X : D) :
    F.essImage.rightOrthogonal X ↔ IsZero (G.obj X) := by
  rw [← ObjectProperty.map_top, adj.rightOrthogonal_map, ObjectProperty.rightOrthogonal_top,
    ObjectProperty.prop_inverseImage_iff]

include adj in
/-- Let `F ⊣ G` be an adjunction, and let `P` be a property of objects such that only zero objects
are right orthogonal to `P`. Then only zero objects are right orthogonal to the image of `P` under
`F` if and only if `G` detects zero objects. -/
theorem Adjunction.rightOrthogonal_map_le_isZero_iff {P : ObjectProperty C}
    (hP : P.rightOrthogonal ≤ IsZero) :
    (P.map F).rightOrthogonal ≤ IsZero ↔ ∀ Y : D, IsZero (G.obj Y) → IsZero Y := by
  rw [adj.rightOrthogonal_map]
  exact ⟨fun h Y hY ↦ h Y fun X f _ ↦ hY.eq_of_tgt f 0, fun h Y hY ↦ h Y (hP _ hY)⟩

include adj in
/-- **Weak generators and adjoint functors.** Let `P` be a property of objects of `C` such that only
zero objects are right orthogonal to the shifts of `P`. Let `F : C ⥤ D` be a functor that commutes
with the shifts and has a right adjoint `G`. Then only zero objects are right orthogonal to the
shifts of the image of `P` if and only if `G` detects zero objects. -/
theorem Adjunction.rightOrthogonal_shiftClosure_map_le_isZero_iff {A : Type*} [AddMonoid A]
    [HasShift C A] [HasShift D A] [F.CommShift A] {P : ObjectProperty C}
    (hP : (P.shiftClosure A).rightOrthogonal ≤ IsZero) :
    ((P.map F).shiftClosure A).rightOrthogonal ≤ IsZero ↔
      ∀ Y : D, IsZero (G.obj Y) → IsZero Y := by
  rw [← map_shiftClosure]
  exact adj.rightOrthogonal_map_le_isZero_iff hP

include adj in
/-- Let `F : C ⥤ D` be a functor that commutes with the shifts and has a faithful right adjoint. If
the objects of `C` that are right orthogonal to the shifts of `P` are the zero objects, then the
objects of `D` that are right orthogonal to the shifts of the image of `P` are the zero objects. -/
theorem Adjunction.rightOrthogonal_shiftClosure_map_eq_isZero [G.Faithful] {A : Type*}
    [AddMonoid A] [HasShift C A] [HasShift D A] [F.CommShift A] {P : ObjectProperty C}
    (hP : (P.shiftClosure A).rightOrthogonal = IsZero) :
    ((P.map F).shiftClosure A).rightOrthogonal = IsZero :=
  le_antisymm
    ((adj.rightOrthogonal_shiftClosure_map_le_isZero_iff hP.le).2 fun Y hY ↦
      (IsZero.iff_id_eq_zero Y).2 (G.map_injective (hY.eq_of_src _ _)))
    fun _ hY _ f _ ↦ hY.eq_of_tgt f 0

end HasZeroMorphisms

end CategoryTheory
