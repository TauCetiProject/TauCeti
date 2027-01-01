/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Tilt.Basic
import TauCeti.CategoryTheory.ObjectProperty.Shift

/-!
# The heart of the Happel–Reiten–Smalø tilt

Let `t` be a t-structure on a triangulated category `C`, with heart `A`, and let `(T, F)` be a
torsion pair of `A`. The tilt `t.tilt h` of `t` along `(T, F)` follows Juteau's convention; the
t-structure of Happel, Reiten and Smalø is its shift `(t.tilt h).shift (-1)`, whose objects `≤ 0`
are the objects `X ≤ 0` for `t` with `H⁰ X` in `T`. Its heart `A♯` is the tilted heart. This file
describes `A♯` in the three ways of Happel, Reiten and Smalø:

* an object `X` lies in `A♯` if and only if it is `≤ 0` and `≥ -1` for `t`, with `H⁰ X` in `T` and
  `H⁻¹ X` in `F`; when `X` is bounded for `t`, the condition on the bounds says that the other
  cohomology objects `Hⁱ X` vanish;
* the objects of `F[1]`, that is the objects `Y` with `Y⟦-1⟧` in `F`, and the objects of `T` form a
  torsion pair `(F[1], T)` of `A♯`;
* hence `A♯` consists of the objects `X` sitting in a distinguished triangle
  `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` in `F[1]` and `Z` in `T`.

By `CategoryTheory.Triangulated.TStructure.bounded_tilt` and
`CategoryTheory.Triangulated.TStructure.bounded_shift`, when `t` is bounded, so is
`(t.tilt h).shift (-1)`, and then `A♯` is the heart of a bounded t-structure.

## Main results

* `CategoryTheory.Triangulated.TStructure.mem_heart_shift_neg_one_tilt_iff`: the bounds and the
  cohomology of the objects of `A♯`.
* `CategoryTheory.Triangulated.TStructure.mem_heart_shift_neg_one_tilt_iff_of_bounded`: a bounded
  object lies in `A♯` if and only if its cohomology is concentrated in degrees `-1` and `0`, with
  `H⁻¹` in `F` and `H⁰` in `T`.
* `CategoryTheory.Triangulated.TStructure.torsionPair_heart_shift_neg_one_tilt`: the torsion pair
  `(F[1], T)` of `A♯`.
* `CategoryTheory.Triangulated.TStructure.heart_shift_neg_one_tilt_eq_extensionProduct`: `A♯` is
  the class of extensions of objects of `T` by objects of `F[1]`.

## References

* D. Happel, I. Reiten and S. O. Smalø, *Tilting in abelian categories and quasitilted algebras*,
  Memoirs of the AMS 120 (1996), no. 575, Chapter I, Proposition 2.1.
* D. Huybrechts, *Introduction to stability conditions*, in *Moduli Spaces*, LMS Lecture Note
  Series 411 (2014), §1.4 and Proposition 1.17.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Abelian Limits Pretriangulated ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C) {T F : ObjectProperty t.heart.FullSubcategory} (h : TorsionPair T F)

/-- An object `X` lies in the heart of the Happel–Reiten–Smalø tilt `(t.tilt h).shift (-1)` if and
only if it is `≤ 0` and `≥ -1` for `t`, its cohomology `H⁰ X` is in the torsion class `T`, and its
cohomology `H⁻¹ X` is in the torsion-free class `F`. -/
theorem mem_heart_shift_neg_one_tilt_iff (X : C) :
    ((t.tilt h).shift (-1)).heart X ↔ (t.IsLE X 0 ∧ t.IsGE X (-1)) ∧
      T (t.homologyZero.obj X) ∧ F ((t.homologyZero.shift (-1)).obj X) := by
  have := h.isTorsionClass
  rw [mem_heart_iff, shift_isLE_iff, shift_isGE_iff, tilt_isLE_iff, tilt_isGE_iff,
    show -1 + 0 + 1 = (0 : ℤ) by rfl, show -1 + 0 = (-1 : ℤ) by rfl,
    t.homologyZero.prop_shift_zero_obj_iff T X]
  tauto

/-- An object `X` which is bounded for `t` lies in the heart of the Happel–Reiten–Smalø tilt
`(t.tilt h).shift (-1)` if and only if its cohomology `Hⁱ X` vanishes in every degree `i` other than
`-1` and `0`, `H⁰ X` is in the torsion class `T`, and `H⁻¹ X` is in the torsion-free class `F`. -/
theorem mem_heart_shift_neg_one_tilt_iff_of_bounded {X : C} (hX : t.bounded X) :
    ((t.tilt h).shift (-1)).heart X ↔
      (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero ((t.homologyZero.shift n).obj X)) ∧
        T (t.homologyZero.obj X) ∧ F ((t.homologyZero.shift (-1)).obj X) := by
  rw [mem_heart_shift_neg_one_tilt_iff, t.isLE_iff_isZero_homologyZero_shift_obj X hX.2,
    t.isGE_iff_isZero_homologyZero_shift_obj X hX.1]
  refine and_congr_left' ⟨fun ⟨h₁, h₂⟩ n hn hn' ↦ ?_, fun H ↦
    ⟨fun m hm ↦ H m (by lia) (by lia), fun m hm ↦ H m (by lia) (by lia)⟩⟩
  rcases lt_or_gt_of_ne hn' with hn' | hn'
  · exact h₂ n (by lia)
  · exact h₁ n hn'

/-- An object of the torsion class `T` lies in the heart of `(t.tilt h).shift (-1)`. -/
lemma map_heart_ι_torsion_le_heart_shift_neg_one_tilt :
    T.map t.heart.ι ≤ ((t.tilt h).shift (-1)).heart := by
  have := h.isTorsionClass
  have := h.isTorsionFreeClass
  intro X hX
  obtain ⟨hX₀, hX₁⟩ := (t.map_heart_ι_iff T X).1 hX
  obtain ⟨_, _⟩ := (t.mem_heart_iff X).1 hX₀
  -- `H⁻¹ X` vanishes, so it lies in `F`.
  have hZ := t.isZero_homologyZero_shift_obj_of_isGE X 0 (-1) (by lia)
  exact (t.mem_heart_shift_neg_one_tilt_iff h X).2 ⟨⟨inferInstance, t.isGE_of_ge X (-1) 0 (by lia)⟩,
    hX₁, (h.torsionFree_iff _).2 fun _ _ _ ↦ hZ.eq_of_tgt _ _⟩

/-- An object `Y` with `Y⟦-1⟧` in the torsion-free class `F` lies in the heart of
`(t.tilt h).shift (-1)`. -/
lemma shift_map_heart_ι_torsionFree_le_heart_shift_neg_one_tilt :
    (F.map t.heart.ι).shift (-1) ≤ ((t.tilt h).shift (-1)).heart := by
  have := h.isTorsionClass
  have := h.isTorsionFreeClass
  intro X hX
  rw [prop_shift_iff] at hX
  obtain ⟨hX₀, hX₁⟩ := (t.map_heart_ι_iff F _).1 hX
  obtain ⟨hX₂, hX₃⟩ := (t.mem_heart_iff _).1 hX₀
  have : t.IsLE X (-1) := (t.isLE_shift_iff X (-1) (-1) 0 (by lia)).1 hX₂
  have : t.IsGE X (-1) := (t.isGE_shift_iff X (-1) (-1) 0 (by lia)).1 hX₃
  -- `H⁰ X` vanishes, so it lies in `T`.
  have hZ := t.isZero_homologyZero_shift_obj_of_isLE X (-1) 0 (by lia)
  refine (t.mem_heart_shift_neg_one_tilt_iff h X).2 ⟨⟨t.isLE_of_le X (-1) 0 (by lia), ‹_›⟩,
    (t.homologyZero.prop_shift_zero_obj_iff T X).1
      ((h.torsion_iff _).2 fun _ _ _ ↦ hZ.eq_of_src _ _),
    (t.homologyZero.prop_shift_obj_shift_iff F (add_zero (-1 : ℤ)) X).1
      ((t.homologyZero.prop_shift_zero_obj_iff F _).2 hX₁)⟩

/-- An object `X` of the heart of `(t.tilt h).shift (-1)` is isomorphic to an object of the torsion
class `T` if and only if it is `≥ 0` for `t`. -/
lemma map_heart_ι_torsion_iff_isGE_of_mem_heart_shift_neg_one_tilt {X : C}
    (hX : ((t.tilt h).shift (-1)).heart X) : T.map t.heart.ι X ↔ t.IsGE X 0 := by
  have := h.isTorsionClass
  obtain ⟨⟨_, _⟩, hT, -⟩ := (t.mem_heart_shift_neg_one_tilt_iff h X).1 hX
  rw [map_heart_ι_iff, mem_heart_iff]
  tauto

/-- An object `X` of the heart of `(t.tilt h).shift (-1)` is isomorphic to `Y⟦1⟧` for an object `Y`
of the torsion-free class `F` if and only if it is `≤ -1` for `t`. -/
lemma shift_map_heart_ι_torsionFree_iff_isLE_of_mem_heart_shift_neg_one_tilt {X : C}
    (hX : ((t.tilt h).shift (-1)).heart X) : (F.map t.heart.ι).shift (-1) X ↔ t.IsLE X (-1) := by
  have := h.isTorsionFreeClass
  obtain ⟨⟨_, _⟩, -, hF⟩ := (t.mem_heart_shift_neg_one_tilt_iff h X).1 hX
  rw [prop_shift_iff, map_heart_ι_iff, mem_heart_iff, t.isLE_shift_iff X (-1) (-1) 0 (by lia),
    t.isGE_shift_iff X (-1) (-1) 0 (by lia), ← t.homologyZero.prop_shift_zero_obj_iff F,
    t.homologyZero.prop_shift_obj_shift_iff F (add_zero (-1 : ℤ)) X]
  tauto

/-- **The torsion pair `(F[1], T)` of the tilted heart.** In the heart `A♯` of the
Happel–Reiten–Smalø tilt `(t.tilt h).shift (-1)`, the objects `Y` with `Y⟦-1⟧` in the torsion-free
class `F` and the objects of the torsion class `T` form a torsion pair. -/
theorem torsionPair_heart_shift_neg_one_tilt :
    TorsionPair (((F.map t.heart.ι).shift (-1)).inverseImage ((t.tilt h).shift (-1)).heart.ι)
      ((T.map t.heart.ι).inverseImage ((t.tilt h).shift (-1)).heart.ι) := by
  -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition.
  let := ((t.tilt h).shift (-1)).hasHeartFullSubcategory
  convert torsionPair_inverseImage_ιHeart (t := t.shift (-1)) (s := (t.tilt h).shift (-1))
    (H := ((t.tilt h).shift (-1)).heart.FullSubcategory)
    (by rw [shift_le_eq, shift_le_eq]; exact t.le_le_tilt_le h _)
    (by rw [shift_ge_eq, shift_ge_eq, show (-1 : ℤ) + 0 = -1 by rfl]; exact t.ge_le_tilt_ge h _)
    using 1
  · ext X
    rw [prop_inverseImage_iff, prop_inverseImage_iff, shift_le_eq, le_iff_isLE]
    exact t.shift_map_heart_ι_torsionFree_iff_isLE_of_mem_heart_shift_neg_one_tilt h X.property
  · ext X
    rw [prop_inverseImage_iff, prop_inverseImage_iff, shift_ge_eq, ge_iff_isGE]
    exact t.map_heart_ι_torsion_iff_isGE_of_mem_heart_shift_neg_one_tilt h X.property

/-- **The tilted heart as extensions.** An object `X` lies in the heart `A♯` of the
Happel–Reiten–Smalø tilt `(t.tilt h).shift (-1)` if and only if it sits in a distinguished triangle
`Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y⟦-1⟧` isomorphic to an object of the torsion-free class `F` and `Z`
isomorphic to an object of the torsion class `T`. -/
theorem heart_shift_neg_one_tilt_eq_extensionProduct :
    ((t.tilt h).shift (-1)).heart =
      ((F.map t.heart.ι).shift (-1)).extensionProduct (T.map t.heart.ι) := by
  -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition.
  let := ((t.tilt h).shift (-1)).hasHeartFullSubcategory
  rw [heart_eq_extensionProduct (t.torsionPair_heart_shift_neg_one_tilt h)]
  -- Replace `ιHeart` by `heart.ι`, which it is by definition, to match the torsion pair.
  change ((((F.map t.heart.ι).shift (-1)).inverseImage ((t.tilt h).shift (-1)).heart.ι).map
      ((t.tilt h).shift (-1)).heart.ι).extensionProduct
    (((T.map t.heart.ι).inverseImage ((t.tilt h).shift (-1)).heart.ι).map
      ((t.tilt h).shift (-1)).heart.ι) = _
  rw [map_inverseImage, map_inverseImage, essImage_ι, isoClosure_eq_self,
    inf_eq_left.2 (t.shift_map_heart_ι_torsionFree_le_heart_shift_neg_one_tilt h),
    inf_eq_left.2 (t.map_heart_ι_torsion_le_heart_shift_neg_one_tilt h)]

end CategoryTheory.Triangulated.TStructure
