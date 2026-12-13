/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Basic

/-!
# Graded cohomology of a t-structure

We equip `t.homologyZero` with Mathlib's tautological shift sequence. Thus
`t.homologyZero.shift n` is the heart-valued cohomology in degree `n`, computed on `X`
as zeroth cohomology of `X⟦n⟧`. The generic `Functor.shiftIso` supplies the coherent shift
isomorphisms, and `Functor.homologySequenceδ` and `Functor.homologySequence_exact₁`,
`Functor.homologySequence_exact₂`, `Functor.homologySequence_exact₃` supply the connecting maps
and long exact sequence, without a second implementation.

Cohomology vanishes outside the t-bounds of an object. Conversely, for an object bounded above,
vanishing in degrees above `n` characterizes the aisle `t.le n`; the dual statement holds for
objects bounded below. In particular, cohomology detects zero objects among bounded objects.
No nondegeneracy assumption on the t-structure is required.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.5–1.3.7.
-/

public section

noncomputable section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- Integer-degree cohomology is zeroth cohomology after shifting the source. -/
instance homologyZeroShiftSequence : t.homologyZero.ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ _

/-- Zeroth cohomology is zero exactly when its underlying composite truncation is zero. -/
lemma isZero_homologyZero_obj_iff (X : C) :
    IsZero (t.homologyZero.obj X) ↔ IsZero ((t.truncGELE 0 0).obj X) := by
  rw [← (t.homologyZeroCompHeartιIso.app X).isZero_iff]
  exact ⟨t.heart.ι.map_isZero,
    IsZero.of_full_of_faithful_of_isZero t.heart.ι _⟩

/-- Restricted to the heart, zeroth cohomology is naturally the identity. -/
def heartιCompHomologyZeroIso : t.heart.ι ⋙ t.homologyZero ≅ 𝟭 t.heart.FullSubcategory := by
  have : IsIso (Functor.whiskerLeft t.heart.ι (t.truncLEι 0)) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro X
    have : t.IsLE X.obj 0 := ⟨X.property.1⟩
    exact inferInstanceAs (IsIso ((t.truncLEι 0).app X.obj))
  have : IsIso (Functor.whiskerLeft t.heart.ι (t.truncGEπ 0)) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro X
    have : t.IsGE X.obj 0 := ⟨X.property.2⟩
    exact inferInstanceAs (IsIso ((t.truncGEπ 0).app X.obj))
  let eLE : t.heart.ι ⋙ t.truncLE 0 ≅ t.heart.ι :=
    asIso (Functor.whiskerLeft t.heart.ι (t.truncLEι 0)) ≪≫ t.heart.ι.rightUnitor
  let eGE : t.heart.ι ⋙ t.truncGE 0 ≅ t.heart.ι :=
    (asIso (Functor.whiskerLeft t.heart.ι (t.truncGEπ 0))).symm ≪≫ t.heart.ι.rightUnitor
  exact (t.heart.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft t.heart.ι
      t.homologyZeroCompHeartιIso ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eLE (t.truncGE 0) ≪≫ eGE ≪≫ t.heart.ι.leftUnitor.symm)

/-- The identification with the identity on the heart is induced by the truncation maps,
transported along the underlying-object equality for zeroth cohomology. -/
@[reassoc (attr := simp)]
lemma heartιCompHomologyZeroIso_hom_app_hom_comp (X : t.heart.FullSubcategory) :
    (t.heartιCompHomologyZeroIso.hom.app X).hom ≫ (t.truncGEπ 0).app X.obj =
      eqToHom (t.homologyZero_obj_obj X.obj) ≫
        (t.truncGE 0).map ((t.truncLEι 0).app X.obj) := by
  have : t.IsGE X.obj 0 := ⟨X.property.2⟩
  simp [heartιCompHomologyZeroIso]

/-- Above an upper t-bound, cohomology vanishes. -/
lemma isZero_homologyZero_shift_obj_of_isLE (X : C) (a n : ℤ) [t.IsLE X a]
    (h : a < n) : IsZero ((t.homologyZero.shift n).obj X) := by
  apply ((t.homologyZero.isoShift n).app X).isZero_iff.mp
  rw [Functor.comp_obj, isZero_homologyZero_obj_iff]
  have : t.IsLE X (n - 1) := t.isLE_of_le X a (n - 1) (by omega)
  have : t.IsLE (X⟦n⟧) (-1) := t.isLE_shift X (n - 1) n (-1)
  exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by omega) _

/-- Below a lower t-bound, cohomology vanishes. -/
lemma isZero_homologyZero_shift_obj_of_isGE (X : C) (a n : ℤ) [t.IsGE X a]
    (h : n < a) : IsZero ((t.homologyZero.shift n).obj X) := by
  apply ((t.homologyZero.isoShift n).app X).isZero_iff.mp
  rw [Functor.comp_obj, isZero_homologyZero_obj_iff]
  have : t.IsGE X (n + 1) := t.isGE_of_ge X (n + 1) a (by omega)
  have : t.IsGE (X⟦n⟧) 1 := t.isGE_shift X (n + 1) n 1
  exact (t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 (by omega) _)

/-- For an object bounded above by `n`, vanishing in degree `n` lowers that bound by one. -/
lemma isLE_of_isZero_homologyZero_shift_obj (X : C) (n : ℤ) [t.IsLE X n]
    (h : IsZero ((t.homologyZero.shift n).obj X)) : t.IsLE X (n - 1) := by
  have : t.IsLE (X⟦n⟧) 0 := t.isLE_shift X n n 0
  have hz := (t.isZero_homologyZero_obj_iff _).mp
    (((t.homologyZero.isoShift n).app X).isZero_iff.mpr h)
  have hz' : IsZero ((t.truncGE 0).obj (X⟦n⟧)) := hz.of_iso
    ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app (X⟦n⟧)))).symm
  have := (t.isLE_iff_isZero_truncGE_obj (-1) 0 (by omega) _).mpr hz'
  exact t.isLE_of_shift X (n - 1) n (-1)

variable [IsTriangulated C]

/-- For an object bounded below by `n`, vanishing in degree `n` raises that bound by one. -/
lemma isGE_of_isZero_homologyZero_shift_obj (X : C) (n : ℤ) [t.IsGE X n]
    (h : IsZero ((t.homologyZero.shift n).obj X)) : t.IsGE X (n + 1) := by
  have : t.IsGE (X⟦n⟧) 0 := t.isGE_shift X n n 0
  have hz := (t.isZero_homologyZero_obj_iff _).mp
    (((t.homologyZero.isoShift n).app X).isZero_iff.mpr h)
  have hz' : IsZero ((t.truncLE 0).obj (X⟦n⟧)) := hz.of_iso
    (((t.truncLE 0).mapIso (asIso ((t.truncGEπ 0).app (X⟦n⟧)))) ≪≫
      ((t.truncGELEIsoLEGE 0 0).app (X⟦n⟧)).symm)
  have := (t.isGE_iff_isZero_truncLE_obj 0 1 (by omega) _).mpr hz'
  exact t.isGE_of_shift X (n + 1) n 1

omit [IsTriangulated C] in
/-- For a bounded-above object, vanishing above `n` characterizes the upper t-bound `n`. -/
lemma isLE_iff_isZero_homologyZero_shift_obj (X : C) (hX : t.minus X) (n : ℤ) :
    t.IsLE X n ↔ ∀ m : ℤ, n < m → IsZero ((t.homologyZero.shift m).obj X) := by
  refine ⟨fun _ m hm ↦ t.isZero_homologyZero_shift_obj_of_isLE X n m hm, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := hX
  suffices H : ∀ k : ℕ, t.IsLE X (n + k) → t.IsLE X n by
    exact H (a - n).toNat (t.isLE_of_le X a _ (by omega))
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have := t.isLE_of_isZero_homologyZero_shift_obj X (n + (k + 1 : ℕ))
      (h _ (by omega))
    exact ih (t.isLE_of_le X (n + (k + 1 : ℕ) - 1) (n + k) (by omega))

/-- For a bounded-below object, vanishing below `n` characterizes the lower t-bound `n`. -/
lemma isGE_iff_isZero_homologyZero_shift_obj (X : C) (hX : t.plus X) (n : ℤ) :
    t.IsGE X n ↔ ∀ m : ℤ, m < n → IsZero ((t.homologyZero.shift m).obj X) := by
  refine ⟨fun _ m hm ↦ t.isZero_homologyZero_shift_obj_of_isGE X n m hm, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := hX
  suffices H : ∀ k : ℕ, t.IsGE X (n - k) → t.IsGE X n by
    exact H (n - a).toNat (t.isGE_of_ge X _ a (by omega))
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have := t.isGE_of_isZero_homologyZero_shift_obj X (n - (k + 1 : ℕ))
      (h _ (by omega))
    exact ih (t.isGE_of_ge X (n - k) (n - (k + 1 : ℕ) + 1) (by omega))

omit [IsTriangulated C] in
/-- On bounded objects, all cohomology objects vanish exactly for zero objects. -/
lemma isZero_iff_isZero_homologyZero_shift_obj (X : C) (hX : t.bounded X) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((t.homologyZero.shift n).obj X) := by
  refine ⟨fun h n ↦ (t.homologyZero.shift n).map_isZero h, fun h ↦ ?_⟩
  obtain ⟨b, hb⟩ := hX.1
  have := (t.isLE_iff_isZero_homologyZero_shift_obj X hX.2 (b - 1)).mpr
    (fun n _ ↦ h n)
  exact t.isZero X (b - 1) b

end CategoryTheory.Triangulated.TStructure
