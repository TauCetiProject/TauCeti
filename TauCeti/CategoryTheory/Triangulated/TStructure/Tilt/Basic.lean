/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.TorsionPair
public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift
public import TauCeti.CategoryTheory.Triangulated.TStructure.Shift
import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.CategoryTheory.ObjectProperty.Shift
import TauCeti.CategoryTheory.Triangulated.TStructure.Comparison

/-!
# The tilt of a t-structure along a torsion pair of its heart

Let `t` be a t-structure on a triangulated category and let `(T, F)` be a torsion pair of its heart.
The *tilt* of `t` along `(T, F)` is the t-structure `t⁺` with

* `t⁺.le 0 = {X ∈ t.le 1 : H¹ X ∈ T}`,
* `t⁺.ge 0 = {X ∈ t.ge 0 : H⁰ X ∈ F}`.

It lies between `t` and its shift: `t.le 0 ≤ t⁺.le 0 ≤ t.le 1` and `t.ge 1 ≤ t⁺.ge 0 ≤ t.ge 0`. The
heart of `t⁺` has the torsion pair `(F, T[-1])`, and the tilt of `t⁺` along it is the shift of `t`
by one, whose aisle `≤ 0` is `t.le 1`.

This is the convention of Juteau. Happel, Reiten and Smalø tilt to the t-structure whose objects
`≤ 0` are the `X ≤ 0` for `t` with `H⁰ X ∈ T`, and whose heart contains `F[1]` and `T`. It is
`(t.tilt h).shift (-1)`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.tilt`: the tilt of a t-structure along a torsion pair of
  its heart.

## Main results

* `CategoryTheory.Triangulated.TStructure.tilt_le` and
  `CategoryTheory.Triangulated.TStructure.tilt_ge`: the aisles and the coaisles of the tilt, in
  every degree.
* `CategoryTheory.Triangulated.TStructure.le_le_tilt_le`,
  `CategoryTheory.Triangulated.TStructure.tilt_le_le`,
  `CategoryTheory.Triangulated.TStructure.ge_le_tilt_ge` and
  `CategoryTheory.Triangulated.TStructure.tilt_ge_le`: the inclusions between the aisles and the
  coaisles of `t` and of its tilt.
* `CategoryTheory.Triangulated.TStructure.bounded_tilt`: `t` and its tilt have the same bounded
  objects; in particular the tilt of a bounded t-structure is bounded.
* `CategoryTheory.Triangulated.TStructure.torsionPair_tilt`: the torsion pair `(F, T[-1])` of the
  heart of the tilt.
* `CategoryTheory.Triangulated.TStructure.tilt_eq_shift_one`: if `t.le 0 ≤ s.le 0 ≤ t.le 1`, then
  the tilt of `s` along a torsion pair `(T, F)` of its heart is `t` shifted by one, as soon as `T`
  contains the objects of the heart which are `≤ 0` for `t`, and `F` those which are `≥ 1` for `t`.
* `CategoryTheory.Triangulated.TStructure.tilt_tilt`: tilting twice, the second time along
  `(F, T[-1])`, shifts `t` by one.
* `CategoryTheory.Triangulated.TStructure.tilt_eq_self_of_torsion_le_isZero` and
  `CategoryTheory.Triangulated.TStructure.tilt_eq_shift_one_of_torsionFree_le_isZero`: the tilt is
  `t` if `T` is zero, and `t` shifted by one if `F` is zero.

## References

* D. Juteau, *Correspondance de Springer modulaire et matrices de décomposition*, thesis,
  Université Paris 7 (2007), Proposition 1.3.6 and the paragraphs after it.
* D. Happel, I. Reiten and S. O. Smalø, *Tilting in abelian categories and quasitilted algebras*,
  Memoirs of the AMS 120 (1996), no. 575, Chapter I, Proposition 2.1.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `Weak/Tilting/TorsionPair/Heart.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/` (MIT licence), whose
  `HeartTorsionPair.tilt` is the counterpart of `(t.tilt h).shift (-1)`.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Abelian Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C) {T F : ObjectProperty t.heart.FullSubcategory}

/-- Every object `A` is an extension of an object `Y ≥ 0` with `H⁰ Y` in `F` by an object `X ≤ 0`
with `H⁰ X` in `T`. -/
private lemma exists_triangle_of_torsionPair (h : TorsionPair T F) (A : C) :
    ∃ (X Y : C) (f : X ⟶ A) (g : A ⟶ Y) (δ : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang C ∧
      (t.IsLE X 0 ∧ T (t.homologyZero.obj X)) ∧ t.IsGE Y 0 ∧ F (t.homologyZero.obj Y) := by
  have := h.isTorsionClass
  have := h.isTorsionFreeClass
  -- The object `τ_{≥0} τ_{≤0} A` of the heart has a torsion sequence `T₀ ⟶ τ_{≥0} τ_{≤0} A ⟶ F₀`,
  -- which is a distinguished triangle.
  let B := (t.truncLE 0).obj A
  obtain ⟨T₀, F₀, i, p, w, hS, hT₀, hF₀⟩ :=
    h.exists_shortExact ⟨(t.truncGE 0).obj B, (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩
  -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition.
  let := t.hasHeartFullSubcategory
  obtain ⟨δ, hδ⟩ := t.exists_distTriang_of_shortExact hS
  let e (Z : t.heart.FullSubcategory) : t.homologyZero.obj Z.obj ≅ Z :=
    t.heartιCompHomologyZeroIso.app Z
  -- The fibre `X` of `τ_{≤0} A ⟶ F₀` is an extension of `T₀` by `τ_{<0} τ_{≤0} A`.
  obtain ⟨X, x, x', hX⟩ := distinguished_cocone_triangle₁ ((t.truncGEπ 0).app B ≫ p.hom)
  let o := someOctahedron' rfl (t.triangleLTGE_distinguished 0 B) hδ hX
  -- The cone `Y` of `X ⟶ A` is an extension of `τ_{≥1} A` by `F₀`.
  obtain ⟨Y, y, y', hY⟩ := distinguished_cocone_triangle (x ≫ (t.truncLEι 0).app A)
  let o' := someOctahedron rfl hX (t.triangleLEGE_distinguished 0 1 rfl A) hY
  -- The target `(𝟭 C).obj A` of `(t.truncLEι 0).app A` is `A` by definition.
  refine ⟨X, Y, _, y, y', hY, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact t.isLE₂ _ o.mem 0 (t.isLE_truncLT_obj B 0 0) (inferInstanceAs (t.IsLE T₀.obj 0))
  · have : IsIso ((t.truncGE 0).map o.m₃) :=
      t.isIso₂_truncGE_map_of_isLE _ o.mem (-1) 0 rfl (t.isLE_truncLT_obj B 0 (-1))
    have := t.isIso_homologyZero_map_of_isIso_truncGE_map o.m₃
    exact T.prop_of_iso (asIso (t.homologyZero.map o.m₃) ≪≫ e T₀).symm hT₀
  · exact t.isGE₂ _ o'.mem 0 (inferInstanceAs (t.IsGE F₀.obj 0)) (t.isGE_truncGE_obj A 1 0)
  · have : IsIso ((t.truncLE 0).map o'.m₁) :=
      t.isIso₁_truncLE_map_of_isGE _ o'.mem 0 1 rfl (t.isGE_truncGE_obj A 1 1)
    have := t.isIso_homologyZero_map_of_isIso_truncLE_map o'.m₁
    exact F.prop_of_iso ((e F₀).symm ≪≫ asIso (t.homologyZero.map o'.m₁)) hF₀

/-- **The tilt of a t-structure** `t` along a torsion pair `(T, F)` of its heart. An object `X` is
`≤ n` for the tilt if it is `≤ n + 1` for `t` and `Hⁿ⁺¹ X` is in `T`, and it is `≥ n` for the tilt
if it is `≥ n` for `t` and `Hⁿ X` is in `F`. -/
def tilt (h : TorsionPair T F) : TStructure C where
  le n := t.le (n + 1) ⊓ T.inverseImage (t.homologyZero.shift (n + 1))
  ge n := t.ge n ⊓ F.inverseImage (t.homologyZero.shift n)
  le_isClosedUnderIsomorphisms _ :=
    have := h.isTorsionClass
    inferInstance
  ge_isClosedUnderIsomorphisms _ :=
    have := h.isTorsionFreeClass
    inferInstance
  le_shift n a n' hn X hX :=
    have := h.isTorsionClass
    ⟨t.le_shift (n + 1) a (n' + 1) (by lia) X hX.1,
      (t.homologyZero.prop_shift_obj_shift_iff T (by lia) X).2 hX.2⟩
  ge_shift n a n' hn X hX :=
    have := h.isTorsionFreeClass
    ⟨t.ge_shift n a n' hn X hX.1, (t.homologyZero.prop_shift_obj_shift_iff F hn X).2 hX.2⟩
  zero' X Y f hX hY := by
    simp only [zero_add] at hX
    have : t.IsLE X 1 := ⟨hX.1⟩
    have : t.IsGE Y 1 := ⟨hY.1⟩
    -- `H¹ f` is a morphism from an object of `T` to an object of `F`.
    refine (t.homologyZero_shift_map_bijective X Y 1).1 ?_
    rw [Functor.map_zero]
    exact (h.torsionFree_iff _).1 hY.2 _ hX.2
  le_zero_le :=
    have := h.isTorsionClass
    le_inf (inf_le_left.trans (t.le_monotone (by lia)))
      (inf_le_left.trans (t.le_le_inverseImage_homologyZero_shift T (by lia)))
  ge_one_le :=
    have := h.isTorsionFreeClass
    le_inf (inf_le_left.trans (t.ge_antitone (by lia)))
      (inf_le_left.trans (t.ge_le_inverseImage_homologyZero_shift F (by lia)))
  exists_triangle_zero_one A := by
    have := h.isTorsionClass
    have := h.isTorsionFreeClass
    obtain ⟨X, Y, f, g, δ, hT, ⟨hX, hX'⟩, hY, hY'⟩ :=
      t.exists_triangle_of_torsionPair h (A⟦(1 : ℤ)⟧)
    exact ⟨X⟦(-1 : ℤ)⟧, Y⟦(-1 : ℤ)⟧,
      ⟨(t.isLE_shift X 0 (-1) (0 + 1)).le, (t.homologyZero.prop_shift_obj_shift_iff T (by lia) X).2
        ((t.homologyZero.prop_shift_zero_obj_iff T X).2 hX')⟩,
      ⟨(t.isGE_shift Y 0 (-1) 1).ge, (t.homologyZero.prop_shift_obj_shift_iff F (by lia) Y).2
        ((t.homologyZero.prop_shift_zero_obj_iff F Y).2 hY')⟩, _, _, _,
      distinguished_mk_of_iso (Triangle.shift_distinguished _ hT (-1)) (Iso.refl _)
        ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by lia)).app A) (Iso.refl _)⟩

variable (h : TorsionPair T F)

/-- The aisle `≤ n` of the tilt: the objects `X ≤ n + 1` for `t` with `Hⁿ⁺¹ X` in the torsion
class. -/
@[simp]
lemma tilt_le (n : ℤ) :
    (t.tilt h).le n = t.le (n + 1) ⊓ T.inverseImage (t.homologyZero.shift (n + 1)) :=
  (rfl)

/-- The coaisle `≥ n` of the tilt: the objects `X ≥ n` for `t` with `Hⁿ X` in the torsion-free
class. -/
@[simp]
lemma tilt_ge (n : ℤ) : (t.tilt h).ge n = t.ge n ⊓ F.inverseImage (t.homologyZero.shift n) :=
  (rfl)

/-- An object `X` is `≤ n` for the tilt if and only if it is `≤ n + 1` for `t` and `Hⁿ⁺¹ X` is in
the torsion class. -/
@[simp]
lemma tilt_isLE_iff (X : C) (n : ℤ) :
    (t.tilt h).IsLE X n ↔ t.IsLE X (n + 1) ∧ T ((t.homologyZero.shift (n + 1)).obj X) := by
  simp [← le_iff_isLE]

/-- An object `X` is `≥ n` for the tilt if and only if it is `≥ n` for `t` and `Hⁿ X` is in the
torsion-free class. -/
@[simp]
lemma tilt_isGE_iff (X : C) (n : ℤ) :
    (t.tilt h).IsGE X n ↔ t.IsGE X n ∧ F ((t.homologyZero.shift n).obj X) := by
  simp [← ge_iff_isGE]

/-- The aisle `≤ n` of `t` is contained in the aisle `≤ n` of the tilt. -/
lemma le_le_tilt_le (n : ℤ) : t.le n ≤ (t.tilt h).le n :=
  have := h.isTorsionClass
  (le_inf (t.le_monotone (by lia)) (t.le_le_inverseImage_homologyZero_shift T (by lia))).trans_eq
    (t.tilt_le h n).symm

/-- The aisle `≤ n` of the tilt is contained in the aisle `≤ n + 1` of `t`. -/
lemma tilt_le_le (n : ℤ) : (t.tilt h).le n ≤ t.le (n + 1) :=
  (t.tilt_le h n).trans_le inf_le_left

/-- The coaisle `≥ n + 1` of `t` is contained in the coaisle `≥ n` of the tilt. -/
lemma ge_le_tilt_ge (n : ℤ) : t.ge (n + 1) ≤ (t.tilt h).ge n :=
  have := h.isTorsionFreeClass
  (le_inf (t.ge_antitone (by lia)) (t.ge_le_inverseImage_homologyZero_shift F (by lia))).trans_eq
    (t.tilt_ge h n).symm

/-- The coaisle `≥ n` of the tilt is contained in the coaisle `≥ n` of `t`. -/
lemma tilt_ge_le (n : ℤ) : (t.tilt h).ge n ≤ t.ge n :=
  (t.tilt_ge h n).trans_le inf_le_left

/-- The tilt of `t` and `t` have the same bounded objects. In particular, the tilt of a bounded
t-structure is bounded. -/
@[simp]
theorem bounded_tilt : (t.tilt h).bounded = t.bounded := by
  ext X
  refine ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨⟨m, ?_⟩, ⟨n + 1, ?_⟩⟩,
    fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨⟨m - 1, ?_⟩, ⟨n, ?_⟩⟩⟩
  · exact ⟨t.tilt_ge_le h m X hm.ge⟩
  · exact ⟨t.tilt_le_le h n X hn.le⟩
  · exact ⟨t.ge_le_tilt_ge h (m - 1) X (by simpa using hm.ge)⟩
  · exact ⟨t.le_le_tilt_le h n X hn.le⟩

/-- **Tilting back.** Let `t` and `s` be t-structures such that `t.le 0 ≤ s.le 0` and
`t.ge 1 ≤ s.ge 0`, and let `(T, F)` be a torsion pair of the heart of `s`. If `T` contains the
objects of the heart of `s` which are `≤ 0` for `t`, and `F` contains those which are `≥ 1` for `t`,
then the tilt of `s` along `(T, F)` is `t` shifted by one. -/
theorem tilt_eq_shift_one {t s : TStructure C} {T F : ObjectProperty s.heart.FullSubcategory}
    (h : TorsionPair T F) (hle : t.le 0 ≤ s.le 0) (hge : t.ge 1 ≤ s.ge 0)
    (hT : (t.le 0).inverseImage s.heart.ι ≤ T) (hF : (t.ge 1).inverseImage s.heart.ι ≤ F) :
    s.tilt h = t.shift 1 := by
  have := h.isTorsionClass
  have := h.isTorsionFreeClass
  have hle' : s.le (-1) ≤ t.le (0 + 1) :=
    ((le_le_le_iff_ge_le_ge (neg_add_cancel 1) (zero_add 1)).2 hge).trans (t.le_monotone (by lia))
  have hge' : s.ge 1 ≤ t.ge (1 - 1) :=
    ((le_le_le_iff_ge_le_ge (zero_add 1) (zero_add 1)).1 hle).trans (t.ge_antitone (by lia))
  refine (eq_of_le_le_of_ge_le (-1) (fun X hX ↦ ?_) fun X hX ↦ ?_).symm
  · have : t.IsLE X 0 := by simpa using (⟨hX⟩ : (t.shift 1).IsLE X (-1))
    have : s.IsLE X 0 := ⟨hle X (t.le_of_isLE X 0)⟩
    refine ((s.tilt_isLE_iff h X (-1)).2 ?_).le
    rw [neg_add_cancel]
    exact ⟨‹_›, (s.homologyZero.prop_shift_zero_obj_iff T X).2
      (hT _ (s.isLE_homologyZero_obj hle' X).le)⟩
  · have : t.IsGE X 1 := by simpa using (⟨hX⟩ : (t.shift 1).IsGE X (-1 + 1))
    have : s.IsGE X 0 := ⟨hge X (t.ge_of_isGE X 1)⟩
    exact ((s.tilt_isGE_iff h X 0).2 ⟨‹_›, (s.homologyZero.prop_shift_zero_obj_iff F X).2
      (hF _ (s.isGE_homologyZero_obj hge' X).ge)⟩).ge

/-- An object `X` which is `≥ 0` for the tilt, for instance one of its heart, is isomorphic to an
object of the torsion-free class `F` if and only if it is `≤ 0` for `t`. -/
lemma map_heart_ι_torsionFree_iff_isLE_of_isGE_tilt (X : C) [(t.tilt h).IsGE X 0] :
    F.map t.heart.ι X ↔ t.IsLE X 0 := by
  have := h.isTorsionFreeClass
  obtain ⟨hX₀, hX₁⟩ := (t.tilt_isGE_iff h X 0).1 inferInstance
  rw [map_heart_ι_iff, mem_heart_iff]
  exact ⟨fun H ↦ H.1.1, fun H ↦ ⟨⟨H, hX₀⟩, (t.homologyZero.prop_shift_zero_obj_iff F X).1 hX₁⟩⟩

/-- An object `X` which is `≤ 0` for the tilt, for instance one of its heart, is isomorphic to an
object of `T[-1]`, for the torsion class `T`, if and only if it is `≥ 1` for `t`. -/
lemma shift_map_heart_ι_torsion_iff_isGE_of_isLE_tilt (X : C) [(t.tilt h).IsLE X 0] :
    (T.map t.heart.ι).shift (1 : ℤ) X ↔ t.IsGE X 1 := by
  have := h.isTorsionClass
  obtain ⟨hX₀, hX₁⟩ : t.IsLE X 1 ∧ T ((t.homologyZero.shift (1 : ℤ)).obj X) := by
    simpa using (inferInstance : (t.tilt h).IsLE X 0)
  rw [ObjectProperty.prop_shift_iff, map_heart_ι_iff, mem_heart_iff, t.isLE_shift_iff X 1 1 0,
    t.isGE_shift_iff X 1 1 0]
  exact ⟨fun H ↦ H.1.2, fun H ↦ ⟨⟨hX₀, H⟩,
    (t.homologyZero.prop_shift_zero_obj_iff T _).1
      ((t.homologyZero.prop_shift_obj_shift_iff T (by lia) X).2 hX₁)⟩⟩

/-- **The torsion pair `(F, T[-1])` of the tilted heart.** -/
theorem torsionPair_tilt :
    TorsionPair ((F.map t.heart.ι).inverseImage (t.tilt h).heart.ι)
      (((T.map t.heart.ι).shift (1 : ℤ)).inverseImage (t.tilt h).heart.ι) := by
  -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition.
  let := (t.tilt h).hasHeartFullSubcategory
  convert torsionPair_inverseImage_ιHeart (H := (t.tilt h).heart.FullSubcategory)
    (t.le_le_tilt_le h 0) (by simpa only [zero_add] using t.ge_le_tilt_ge h 0) using 1
  · ext X
    exact (t.map_heart_ι_torsionFree_iff_isLE_of_isGE_tilt h X.obj).trans
      (t.le_iff_isLE _ _).symm
  · ext X
    exact (t.shift_map_heart_ι_torsion_iff_isGE_of_isLE_tilt h X.obj).trans
      (t.ge_iff_isGE _ _).symm

/-- Tilting the tilt of `t` along the torsion pair `(F, T[-1])` of its heart gives `t` shifted by
one. -/
@[simp]
theorem tilt_tilt : (t.tilt h).tilt (t.torsionPair_tilt h) = t.shift 1 :=
  tilt_eq_shift_one _ (t.le_le_tilt_le h 0) (by simpa only [zero_add] using t.ge_le_tilt_ge h 0)
    (fun X hX ↦ (t.map_heart_ι_torsionFree_iff_isLE_of_isGE_tilt h X.obj).2 ⟨hX⟩)
    fun X hX ↦ (t.shift_map_heart_ι_torsion_iff_isGE_of_isLE_tilt h X.obj).2 ⟨hX⟩

/-- If the torsion-free class is zero, then the tilt of `t` is `t` shifted by one. -/
theorem tilt_eq_shift_one_of_torsionFree_le_isZero (hF : F ≤ IsZero) : t.tilt h = t.shift 1 :=
  tilt_eq_shift_one h le_rfl t.ge_one_le
    (fun _ _ ↦ (h.torsion_iff _).2 fun Y _ hY ↦ (hF Y hY).eq_of_tgt _ _)
    -- An object `≥ 1` receives no nonzero morphism from the heart.
    fun _ hX ↦ (h.torsionFree_iff _).2 fun Y f _ ↦
      ObjectProperty.hom_ext _ (t.zero' f.hom ((t.mem_heart_iff _).1 Y.property).1.le hX)

/-- If the torsion class is zero, then the tilt of `t` is `t`. -/
theorem tilt_eq_self_of_torsion_le_isZero (hT : T ≤ IsZero) : t.tilt h = t :=
  (eq_of_le_le_of_ge_le 0 (t.le_le_tilt_le h 0) fun X hX ↦ ((t.tilt_isGE_iff h X (0 + 1)).2
    ⟨⟨hX⟩, (h.torsionFree_iff _).2 fun Y _ hY ↦ (hT Y hY).eq_of_src _ _⟩).ge).symm

end CategoryTheory.Triangulated.TStructure
