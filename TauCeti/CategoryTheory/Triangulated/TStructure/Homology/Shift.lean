/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds
public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Basic

/-!
# Graded cohomology of a t-structure

We equip `t.homologyZero` with Mathlib's tautological shift sequence. Thus
`t.homologyZero.shift n` is the heart-valued cohomology in degree `n`, computed on `X`
as zeroth cohomology of `X⟦n⟧`. The generic `Functor.shiftIso` supplies the coherent shift
isomorphisms. When `C` also satisfies the octahedral axiom (`[IsTriangulated C]`), the heart is
abelian and `t.homologyZero` is homological (`TStructure.isHomological_homologyZero`); then
`Functor.homologySequenceδ` and `Functor.homologySequence_exact₁`,
`Functor.homologySequence_exact₂`, `Functor.homologySequence_exact₃` supply the connecting maps
and long exact sequence, without a second implementation.

The vanishing and detection results proved here hold for any pretriangulated `C`.
Cohomology vanishes outside the t-bounds of an object, so a bounded object has cohomology in only
finitely many degrees. Conversely, for an object bounded above,
vanishing in degrees above `n` characterizes the aisle `t.le n`; the dual statement holds for
objects bounded below. In particular, cohomology detects zero objects among bounded objects.
No nondegeneracy assumption on the t-structure is required.

With the octahedral axiom, the long exact sequence of the truncation triangle
`τ_{<n} X ⟶ X ⟶ τ_{≥n} X ⟶ …` shows that `X ⟶ τ_{≥n} X` induces an isomorphism on cohomology in
degrees `m ≥ n` and `τ_{<n} X ⟶ X` one in degrees `m < n`.

## Main results

* `CategoryTheory.Triangulated.TStructure.isZero_homologyZero_shift_obj_of_isLE` and
  `CategoryTheory.Triangulated.TStructure.isZero_homologyZero_shift_obj_of_isGE`: cohomology
  vanishes outside the t-bounds of an object.
* `CategoryTheory.Triangulated.TStructure.le_le_inverseImage_homologyZero_shift` and
  `CategoryTheory.Triangulated.TStructure.ge_le_inverseImage_homologyZero_shift`: hence, in those
  degrees, it is in every isomorphism-closed class of objects of the heart which contains a zero
  object.
* `CategoryTheory.Triangulated.TStructure.homologyZero_shift_map_bijective`: for `X ≤ n` and
  `Y ≥ n`, the functor `Hⁿ` is a bijection from the morphisms `X ⟶ Y` to those of `Hⁿ X ⟶ Hⁿ Y`.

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

/-- Cohomology in degree `n` vanishes exactly when the composite truncation `t.truncGELE 0 0`
of the shifted object `X⟦n⟧` does. -/
lemma isZero_homologyZero_shift_obj_iff (X : C) (n : ℤ) :
    IsZero ((t.homologyZero.shift n).obj X) ↔ IsZero ((t.truncGELE 0 0).obj (X⟦n⟧)) :=
  ((t.homologyZero.isoShift n).app X).isZero_iff.symm.trans (t.isZero_homologyZero_obj_iff _)

/-- For `X ≤ n` and `Y ≥ n`, the functor `Hⁿ` is a bijection from the morphisms `X ⟶ Y` to the
morphisms `Hⁿ X ⟶ Hⁿ Y`. -/
lemma homologyZero_shift_map_bijective (X Y : C) (n : ℤ) [t.IsLE X n] [t.IsGE Y n] :
    Function.Bijective ((t.homologyZero.shift n).map : (X ⟶ Y) → _) := by
  have : t.IsLE (X⟦n⟧) 0 := t.isLE_shift X n n 0
  have : t.IsGE (Y⟦n⟧) 0 := t.isGE_shift Y n n 0
  let e := t.homologyZero.isoShift n
  convert ((e.app X).homCongr (e.app Y)).bijective.comp
    ((t.homologyZero_map_bijective (X⟦n⟧) (Y⟦n⟧)).comp
      ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).map_bijective X Y)) using 1
  ext f
  simp [e, Functor.isoShift_hom_naturality]

/-- Above an upper t-bound, cohomology vanishes. -/
lemma isZero_homologyZero_shift_obj_of_isLE (X : C) (a n : ℤ) [t.IsLE X a]
    (h : a < n) : IsZero ((t.homologyZero.shift n).obj X) := by
  rw [isZero_homologyZero_shift_obj_iff]
  have : t.IsLE X (n - 1) := t.isLE_of_le X a (n - 1) (by omega)
  have : t.IsLE (X⟦n⟧) (-1) := t.isLE_shift X (n - 1) n (-1)
  exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by omega) _

/-- Below a lower t-bound, cohomology vanishes. -/
lemma isZero_homologyZero_shift_obj_of_isGE (X : C) (a n : ℤ) [t.IsGE X a]
    (h : n < a) : IsZero ((t.homologyZero.shift n).obj X) :=
  t.isZero_shift_obj_of_isGE t.homologyZero (b := 1) (fun Y _ ↦
    (t.isZero_homologyZero_obj_iff Y).mpr
      ((t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 (by omega) Y))) X (a := a)
    (by omega)

/-- Let `P` be an isomorphism-closed class of objects of the heart of `t` which contains a zero
object. The cohomology of an object `≤ n` in a degree `m > n` is in `P`. -/
lemma le_le_inverseImage_homologyZero_shift (P : ObjectProperty t.heart.FullSubcategory)
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] {n m : ℤ} (h : n < m) :
    t.le n ≤ P.inverseImage (t.homologyZero.shift m) := fun X hX ↦
  have : t.IsLE X n := ⟨hX⟩
  P.prop_of_isZero (t.isZero_homologyZero_shift_obj_of_isLE X n m h)

/-- Let `P` be an isomorphism-closed class of objects of the heart of `t` which contains a zero
object. The cohomology of an object `≥ n` in a degree `m < n` is in `P`. -/
lemma ge_le_inverseImage_homologyZero_shift (P : ObjectProperty t.heart.FullSubcategory)
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] {n m : ℤ} (h : m < n) :
    t.ge n ≤ P.inverseImage (t.homologyZero.shift m) := fun X hX ↦
  have : t.IsGE X n := ⟨hX⟩
  P.prop_of_isZero (t.isZero_homologyZero_shift_obj_of_isGE X n m h)

/-- An object which is both `≤ a` and `≥ a` has cohomology only in degree `a`. -/
lemma isZero_homologyZero_shift_obj_of_ne (X : C) (a n : ℤ) [t.IsLE X a] [t.IsGE X a]
    (h : n ≠ a) : IsZero ((t.homologyZero.shift n).obj X) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact t.isZero_homologyZero_shift_obj_of_isGE X a n h
  · exact t.isZero_homologyZero_shift_obj_of_isLE X a n h

/-- For an object bounded above by `n`, vanishing in degree `n` lowers that bound by one. -/
lemma isLE_of_isZero_homologyZero_shift_obj (X : C) (n : ℤ) [t.IsLE X n]
    (h : IsZero ((t.homologyZero.shift n).obj X)) : t.IsLE X (n - 1) := by
  have : t.IsLE (X⟦n⟧) 0 := t.isLE_shift X n n 0
  have hz := (t.isZero_homologyZero_shift_obj_iff X n).mp h
  have hz' : IsZero ((t.truncGE 0).obj (X⟦n⟧)) := hz.of_iso
    ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app (X⟦n⟧)))).symm
  have := (t.isLE_iff_isZero_truncGE_obj (-1) 0 (by omega) _).mpr hz'
  exact t.isLE_of_shift X (n - 1) n (-1)

/-- For an object bounded below by `n`, vanishing in degree `n` raises that bound by one. -/
lemma isGE_of_isZero_homologyZero_shift_obj (X : C) (n : ℤ) [t.IsGE X n]
    (h : IsZero ((t.homologyZero.shift n).obj X)) : t.IsGE X (n + 1) := by
  have hY : t.IsGE (X⟦n⟧) 0 := t.isGE_shift X n n 0
  have hz := (t.isZero_homologyZero_shift_obj_iff X n).mp h
  -- The truncation triangle `τ_{≤0} Y ⟶ Y ⟶ τ_{≥1} Y` puts `τ_{≤0} Y` in `t.ge 0`.
  have : t.IsGE ((t.truncLE 0).obj (X⟦n⟧)) 0 :=
    t.isGE₁ _ (t.triangleLEGE_distinguished 0 1 (by omega) (X⟦n⟧)) 0 hY
      (t.isGE_of_ge ((t.truncGE 1).obj (X⟦n⟧)) (0 - 1) 1 (by omega))
  have hz' : IsZero ((t.truncLE 0).obj (X⟦n⟧)) :=
    hz.of_iso (asIso ((t.truncGEπ 0).app ((t.truncLE 0).obj (X⟦n⟧))))
  have := (t.isGE_iff_isZero_truncLE_obj 0 1 (by omega) _).mpr hz'
  exact t.isGE_of_shift X (n + 1) n 1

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

/-- On bounded objects, all cohomology objects vanish exactly for zero objects. -/
lemma isZero_iff_isZero_homologyZero_shift_obj (X : C) (hX : t.bounded X) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((t.homologyZero.shift n).obj X) := by
  refine ⟨fun h n ↦ (t.homologyZero.shift n).map_isZero h, fun h ↦ ?_⟩
  obtain ⟨b, hb⟩ := hX.1
  have := (t.isLE_iff_isZero_homologyZero_shift_obj X hX.2 (b - 1)).mpr
    (fun n _ ↦ h n)
  exact t.isZero X (b - 1) b

/-- A bounded object has cohomology in only finitely many degrees. -/
lemma exists_finset_isZero_homologyZero_shift_obj (X : C) (hX : t.bounded X) :
    ∃ s : Finset ℤ, ∀ n ∉ s, IsZero ((t.homologyZero.shift n).obj X) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX
  refine ⟨Finset.Icc a b, fun n hn ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hn | hn
  · exact t.isZero_homologyZero_shift_obj_of_isGE X a n hn
  · exact t.isZero_homologyZero_shift_obj_of_isLE X b n hn

section

variable [IsTriangulated C]

/-- For `n ≤ m`, the truncation morphism `X ⟶ τ_{≥n} X` induces an isomorphism on cohomology in
degree `m`. -/
lemma isIso_homologyZero_shift_map_truncGEπ_app (X : C) (n m : ℤ) (h : n ≤ m) :
    IsIso ((t.homologyZero.shift m).map ((t.truncGEπ n).app X)) := by
  -- In the long exact sequence of `τ_{<n} X ⟶ X ⟶ τ_{≥n} X ⟶ …`, the cohomology of `τ_{<n} X`
  -- vanishes in the degrees `m` and `m + 1` adjacent to `X ⟶ τ_{≥n} X`.
  let T := (t.triangleLTGE n).obj X
  have hT : T ∈ distTriang C := t.triangleLTGE_distinguished n X
  have : Mono ((t.homologyZero.shift m).map T.mor₂) :=
    (t.homologyZero.homologySequence_mono_shift_map_mor₂_iff T hT m).2
      ((t.isZero_homologyZero_shift_obj_of_isLE T.obj₁ (n - 1) m (by omega)).eq_of_src _ _)
  have : Epi ((t.homologyZero.shift m).map T.mor₂) :=
    (t.homologyZero.homologySequence_epi_shift_map_mor₂_iff T hT m (m + 1) rfl).2
      ((t.isZero_homologyZero_shift_obj_of_isLE T.obj₁ (n - 1) (m + 1) (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((t.homologyZero.shift m).map T.mor₂)

/-- For `m < n`, the truncation morphism `τ_{<n} X ⟶ X` induces an isomorphism on cohomology in
degree `m`. -/
lemma isIso_homologyZero_shift_map_truncLTι_app (X : C) (n m : ℤ) (h : m < n) :
    IsIso ((t.homologyZero.shift m).map ((t.truncLTι n).app X)) := by
  -- In the long exact sequence of `τ_{<n} X ⟶ X ⟶ τ_{≥n} X ⟶ …`, the cohomology of `τ_{≥n} X`
  -- vanishes in the degrees `m - 1` and `m` adjacent to `τ_{<n} X ⟶ X`.
  let T := (t.triangleLTGE n).obj X
  have hT : T ∈ distTriang C := t.triangleLTGE_distinguished n X
  have : Mono ((t.homologyZero.shift m).map T.mor₁) :=
    (t.homologyZero.homologySequence_mono_shift_map_mor₁_iff T hT (m - 1) m (by omega)).2
      ((t.isZero_homologyZero_shift_obj_of_isGE T.obj₃ n (m - 1) (by omega)).eq_of_src _ _)
  have : Epi ((t.homologyZero.shift m).map T.mor₁) :=
    (t.homologyZero.homologySequence_epi_shift_map_mor₁_iff T hT m).2
      ((t.isZero_homologyZero_shift_obj_of_isGE T.obj₃ n m h).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((t.homologyZero.shift m).map T.mor₁)

end

end CategoryTheory.Triangulated.TStructure
