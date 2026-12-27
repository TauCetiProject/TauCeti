/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-!
# Direct summands and sums of triangles in a pretriangulated category

Facts about binary biproducts in a pretriangulated category `C`.

* A retract is a direct summand: if `X` is a retract of `Y`, then `Y ≅ X ⊞ Z` for some `Z`.
  The pretriangulated category need not be idempotent complete; the complement `Z` is the cone of
  the split monomorphism `X ⟶ Y`, whose distinguished triangle has zero connecting morphism.
  Consequently, for an isomorphism-closed property `P`, an object `X` satisfies
  `P.retractClosure` exactly when `X ⊞ Y` satisfies `P` for some `Y`. If `P` is dense, that is
  `P.retractClosure = ⊤`, every object has such a complement `Y`.
* Distinguished triangles are closed under binary direct sums: for distinguished `T₁` and `T₂`,
  the triangle `T₁.biprod T₂`, whose vertices are the biproducts of the corresponding vertices and
  whose morphisms are those of `T₁` and `T₂` on the summands, is distinguished. It is isomorphic
  to the product triangle of the pair.
* A distinguished triangle `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` whose second morphism is invertible on one
  summand identifies `K` with the other summand: it is isomorphic to a split triangle. The same
  holds after applying a triangulated functor. This is how a glued object is identified with its
  pieces.

The first two are used to manipulate objects up to direct summands in a dense triangulated
subcategory, where every object is a summand of an object of the subcategory.

## Main definitions

* `CategoryTheory.Pretriangulated.Triangle.biprod`: the vertexwise direct sum of two triangles.

## Main results

* `CategoryTheory.Pretriangulated.exists_iso_biprod_of_mono`: every monomorphism in a
  pretriangulated category splits as a binary biproduct summand.
* `CategoryTheory.Retract.exists_iso_biprod`: a retract of `Y` is a biproduct summand of `Y`.
* `CategoryTheory.ObjectProperty.prop_retractClosure_iff_exists_biprod`: the retract closure of
  an isomorphism-closed property consists of the summands of its objects.
* `CategoryTheory.ObjectProperty.exists_prop_biprod_of_retractClosure_eq_top`: for a dense
  isomorphism-closed property, every object has a complement whose biproduct with it lies in the
  property.
* `CategoryTheory.Pretriangulated.Triangle.biprod_distinguished`: the direct sum of two
  distinguished triangles is distinguished.
* `CategoryTheory.Pretriangulated.isLocal_comp_biprod_fst`,
  `CategoryTheory.Pretriangulated.isLocal_comp_biprod_snd`: in a distinguished triangle
  `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧`, if the second morphism is local on one summand for a class of objects
  stable under the shift by `1`, then so is the projection of `K` to the other summand.
* `CategoryTheory.Pretriangulated.isIso_comp_biprod_fst`: in a distinguished triangle
  `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` whose second morphism is invertible on `X₂`, the projection
  `K ⟶ X₁` is an isomorphism; `CategoryTheory.Pretriangulated.isIso_comp_biprod_snd` is the
  symmetric statement.
* `CategoryTheory.Functor.map_distTriang_biprod`: the image under a triangulated functor of a
  distinguished triangle `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧`, with middle vertex rewritten to
  `F X₁ ⊞ F X₂` through `F.mapBiprod`, is distinguished.
* `CategoryTheory.Functor.isIso_map_comp_biprod_fst` and
  `CategoryTheory.Functor.isIso_map_comp_biprod_snd`: the same after applying a triangulated
  functor, when only the image of the second morphism is invertible on a summand.
-/

public section

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Splitting of monomorphisms in a pretriangulated category**: every monomorphism `f : X ⟶ Y`
identifies `Y` with a binary biproduct `X ⊞ Z` compatibly with `biprod.inl`. -/
theorem Pretriangulated.exists_iso_biprod_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    ∃ (Z : C) (e : Y ≅ X ⊞ Z), f ≫ e.hom = biprod.inl := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  obtain ⟨e, he, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT
    (Triangle.mor₃_eq_zero_of_mono₁ _ hT ‹_›)
  exact ⟨Z, e, he⟩

/-- **A retract is a direct summand** in a pretriangulated category: if `X` is a retract of `Y`,
then `Y` is isomorphic to `X ⊞ Z` for some object `Z`. -/
theorem Retract.exists_iso_biprod {X Y : C} (h : Retract X Y) :
    ∃ Z : C, Nonempty (Y ≅ X ⊞ Z) := by
  obtain ⟨Z, e, -⟩ := Pretriangulated.exists_iso_biprod_of_mono h.i
  exact ⟨Z, ⟨e⟩⟩

/-- In a pretriangulated category, an object lies in the retract closure of an
isomorphism-closed property `P` exactly when it becomes an object satisfying `P` after adding a
direct summand. -/
theorem ObjectProperty.prop_retractClosure_iff_exists_biprod (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] (X : C) : P.retractClosure X ↔ ∃ Y : C, P (X ⊞ Y) := by
  refine ⟨fun ⟨Y, hY, ⟨r⟩⟩ => ?_, fun ⟨Y, hY⟩ => P.prop_retractClosure hY
    { i := biprod.inl, r := biprod.fst }⟩
  obtain ⟨Z, ⟨e⟩⟩ := r.exists_iso_biprod
  exact ⟨Z, P.prop_of_iso e hY⟩

/-- In a pretriangulated category, every object has a complement for a dense isomorphism-closed
property `P`: a summand whose biproduct with the object satisfies `P`. -/
theorem ObjectProperty.exists_prop_biprod_of_retractClosure_eq_top (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] (hP : P.retractClosure = ⊤) (X : C) : ∃ Y : C, P (X ⊞ Y) :=
  (P.prop_retractClosure_iff_exists_biprod X).1 (by rw [hP]; trivial)

namespace Pretriangulated

omit [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The vertexwise direct sum of two triangles `T₁` and `T₂`: the triangle
`T₁.obj₁ ⊞ T₂.obj₁ ⟶ T₁.obj₂ ⊞ T₂.obj₂ ⟶ T₁.obj₃ ⊞ T₂.obj₃ ⟶ (T₁.obj₁ ⊞ T₂.obj₁)⟦1⟧` whose
morphisms are those of `T₁` and `T₂` on the summands. -/
@[expose, simps!, implicit_reducible]
noncomputable def Triangle.biprod [HasBinaryBiproducts C] (T₁ T₂ : Triangle C) : Triangle C :=
  Triangle.mk (Limits.biprod.map T₁.mor₁ T₂.mor₁) (Limits.biprod.map T₁.mor₂ T₂.mor₂)
    (Limits.biprod.desc (T₁.mor₃ ≫ Limits.biprod.inl⟦(1 : ℤ)⟧')
      (T₂.mor₃ ≫ Limits.biprod.inr⟦(1 : ℤ)⟧'))

omit [HasZeroObject C] [Pretriangulated C] in
/-- The first component of a morphism into a shifted biproduct assembled from the shifted
inclusions, such as the third morphism of `Triangle.biprod`. -/
@[reassoc (attr := simp)]
theorem biprod_desc_comp_shift_fst [HasBinaryBiproducts C] {Z₁ Z₂ X₁ X₂ : C}
    (a : Z₁ ⟶ X₁⟦(1 : ℤ)⟧) (b : Z₂ ⟶ X₂⟦(1 : ℤ)⟧) :
    biprod.desc (a ≫ biprod.inl⟦(1 : ℤ)⟧') (b ≫ biprod.inr⟦(1 : ℤ)⟧') ≫
      (biprod.fst : X₁ ⊞ X₂ ⟶ X₁)⟦(1 : ℤ)⟧' = biprod.fst ≫ a := by
  ext <;> simp [← Functor.map_comp]

omit [HasZeroObject C] [Pretriangulated C] in
/-- The second component of a morphism into a shifted biproduct assembled from the shifted
inclusions, such as the third morphism of `Triangle.biprod`. -/
@[reassoc (attr := simp)]
theorem biprod_desc_comp_shift_snd [HasBinaryBiproducts C] {Z₁ Z₂ X₁ X₂ : C}
    (a : Z₁ ⟶ X₁⟦(1 : ℤ)⟧) (b : Z₂ ⟶ X₂⟦(1 : ℤ)⟧) :
    biprod.desc (a ≫ biprod.inl⟦(1 : ℤ)⟧') (b ≫ biprod.inr⟦(1 : ℤ)⟧') ≫
      (biprod.snd : X₁ ⊞ X₂ ⟶ X₂)⟦(1 : ℤ)⟧' = biprod.snd ≫ b := by
  ext <;> simp [← Functor.map_comp]

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The pair of triangles `T₁`, `T₂` as a family indexed by `WalkingPair`. Unlike Mathlib's
`CategoryTheory.Limits.pairFunction`, it is reducible, so that `simp` sees its values at `.left` and
`.right` as `T₁` and `T₂`. -/
private abbrev pairTriangle (T₁ T₂ : Triangle C) : WalkingPair → Triangle C :=
  fun j ↦ WalkingPair.casesOn j T₁ T₂

/-- **Direct sums of distinguished triangles** are distinguished. -/
theorem Triangle.biprod_distinguished {T₁ T₂ : Triangle C} (h₁ : T₁ ∈ distTriang C)
    (h₂ : T₂ ∈ distTriang C) : T₁.biprod T₂ ∈ distTriang C := by
  -- A product over `WalkingPair` is the binary biproduct of its two factors.
  let e (X : WalkingPair → C) : X .left ⊞ X .right ≅ ∏ᶜ X :=
    biprod.isoProd _ _ ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair (Discrete.functor X))).symm
  refine isomorphic_distinguished _
    (productTriangle_distinguished (pairTriangle T₁ T₂) (by rintro (_ | _) <;> assumption)) _
    (Triangle.isoMk _ _ (e fun j ↦ (pairTriangle T₁ T₂ j).obj₁)
      (e fun j ↦ (pairTriangle T₁ T₂ j).obj₂) (e fun j ↦ (pairTriangle T₁ T₂ j).obj₃) ?_ ?_ ?_)
  · dsimp [e]
    ext j <;> cases j <;> simp
  · dsimp [e]
    ext j <;> cases j <;> simp
  · dsimp [e]
    rw [← cancel_mono (piComparison _ _)]
    ext j <;> cases j <;> simp [← Functor.map_comp]

/-- **A distinguished triangle whose second morphism is local on a summand.** Let `P` be a class of
objects stable under the shift by `1`, and `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` a distinguished triangle. If the
restriction `X₂ ⟶ Y` of the second morphism is `P`-local, then so is the component `K ⟶ X₁` of the
first. -/
theorem isLocal_comp_biprod_fst {P : ObjectProperty C} [P.IsStableUnderShiftBy (1 : ℤ)]
    {K X₁ X₂ Y : C} {k : K ⟶ X₁ ⊞ X₂} {Φ : X₁ ⊞ X₂ ⟶ Y} {δ : Y ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k Φ δ ∈ distTriang C) (h : P.isLocal (biprod.inr ≫ Φ)) :
    P.isLocal (k ≫ biprod.fst) := by
  intro N hN
  refine ⟨(injective_iff_map_eq_zero (Preadditive.leftComp N (k ≫ biprod.fst))).2 fun g hg ↦ ?_,
    fun g ↦ ?_⟩
  · -- `fst ≫ g` factors through `Φ`, by a morphism that vanishes on `X₂` and hence on `Y`.
    obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ hT (biprod.fst ≫ g) (by
      simpa [Preadditive.leftComp] using hg)
    dsimp at a ha
    have ha₀ : a = 0 := (h N hN).1 (by simp [← ha])
    simpa [ha₀] using congrArg (biprod.inl ≫ ·) ha
  · -- `g` extends to `X₁ ⊞ X₂`, since the obstruction `Y ⟶ N⟦1⟧` vanishes on `X₂`.
    obtain ⟨a, rfl⟩ : ∃ a : X₁ ⊞ X₂ ⟶ N, k ≫ a = g := by
      have hδ : δ ≫ g⟦(1 : ℤ)⟧' = 0 := (h _ (P.le_shift (1 : ℤ) N hN)).1 (by
        have h₂₃ : Φ ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
        simp [reassoc_of% h₂₃])
      obtain ⟨a', ha'⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ hδ
      obtain ⟨a, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective a'
      exact ⟨-a, (shiftFunctor C (1 : ℤ)).map_injective (by simpa using ha'.symm)⟩
    -- Correct the extension by a morphism from `Y`, so that it vanishes on `X₂`.
    obtain ⟨b, hb⟩ := (h N hN).2 (biprod.inr ≫ a)
    have h₁₂ : k ≫ Φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
    refine ⟨biprod.inl ≫ (a - Φ ≫ b), ?_⟩
    have hfst : biprod.fst ≫ biprod.inl ≫ (a - Φ ≫ b) = a - Φ ≫ b := by
      ext
      · simp
      · simpa [eq_comm (a := (0 : X₂ ⟶ N)), sub_eq_zero] using hb.symm
    dsimp only
    rw [Category.assoc, hfst, Preadditive.comp_sub, reassoc_of% h₁₂, zero_comp, sub_zero]

/-- **A distinguished triangle whose second morphism is local on a summand.** Let `P` be a class of
objects stable under the shift by `1`, and `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` a distinguished triangle. If the
restriction `X₁ ⟶ Y` of the second morphism is `P`-local, then so is the component `K ⟶ X₂` of the
first. -/
theorem isLocal_comp_biprod_snd {P : ObjectProperty C} [P.IsStableUnderShiftBy (1 : ℤ)]
    {K X₁ X₂ Y : C} {k : K ⟶ X₁ ⊞ X₂} {Φ : X₁ ⊞ X₂ ⟶ Y} {δ : Y ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k Φ δ ∈ distTriang C) (h : P.isLocal (biprod.inl ≫ Φ)) :
    P.isLocal (k ≫ biprod.snd) := by
  have hT' : Triangle.mk (k ≫ (biprod.braiding X₁ X₂).hom) ((biprod.braiding X₁ X₂).inv ≫ Φ) δ ∈
      distTriang C :=
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _)
      (biprod.braiding X₁ X₂).symm (Iso.refl _) (by simp) (by simp) (by simp))
  have hinr : biprod.inr ≫ (biprod.braiding X₁ X₂).inv = biprod.inl := by ext <;> simp
  simpa using isLocal_comp_biprod_fst hT' (by rwa [reassoc_of% hinr])

/-- **A distinguished triangle with an invertible summand of its second morphism**: in a
distinguished triangle `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` whose second morphism is invertible on the
summand `X₂`, the first morphism followed by the projection to `X₁` is an isomorphism
`K ≅ X₁`. The triangle is isomorphic to the split triangle `X₁ ⟶ X₁ ⊞ X₂ ⟶ X₂ ⟶ X₁⟦1⟧`. -/
theorem isIso_comp_biprod_fst {K X₁ X₂ Y : C} {k : K ⟶ X₁ ⊞ X₂} {Φ : X₁ ⊞ X₂ ⟶ Y}
    {δ : Y ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk k Φ δ ∈ distTriang C) [IsIso (biprod.inr ≫ Φ)] :
    IsIso (k ≫ biprod.fst) :=
  ((⊤ : ObjectProperty C).isLocal_iff_isIso _ trivial trivial).1
    (isLocal_comp_biprod_fst hT (ObjectProperty.isLocal_of_isIso _ _))

/-- **A distinguished triangle with an invertible summand of its second morphism**: in a
distinguished triangle `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` whose second morphism is invertible on the
summand `X₁`, the first morphism followed by the projection to `X₂` is an isomorphism
`K ≅ X₂`. -/
theorem isIso_comp_biprod_snd {K X₁ X₂ Y : C} {k : K ⟶ X₁ ⊞ X₂} {Φ : X₁ ⊞ X₂ ⟶ Y}
    {δ : Y ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk k Φ δ ∈ distTriang C) [IsIso (biprod.inl ≫ Φ)] :
    IsIso (k ≫ biprod.snd) :=
  ((⊤ : ObjectProperty C).isLocal_iff_isIso _ trivial trivial).1
    (isLocal_comp_biprod_snd hT (ObjectProperty.isLocal_of_isIso _ _))

end Pretriangulated

section Functor

-- An additive functor, such as a triangulated functor, preserves binary biproducts.
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]
  [F.IsTriangulated] {K X₁ X₂ Y : C} {k : K ⟶ X₁ ⊞ X₂} {Φ : X₁ ⊞ X₂ ⟶ Y} {δ : Y ⟶ K⟦(1 : ℤ)⟧}

/-- The image of a distinguished triangle `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` under a triangulated functor
`F`, with middle vertex `F X₁ ⊞ F X₂`, is distinguished. -/
theorem Functor.map_distTriang_biprod (hT : Triangle.mk k Φ δ ∈ distTriang C) :
    Triangle.mk (F.map k ≫ (F.mapBiprod X₁ X₂).hom) ((F.mapBiprod X₁ X₂).inv ≫ F.map Φ)
      (F.map δ ≫ (F.commShiftIso (1 : ℤ)).hom.app K) ∈ distTriang D := by
  simpa using distinguished_mk_of_iso (F.map_distinguished _ hT) (Iso.refl _) (F.mapBiprod _ _)
    (Iso.refl _)

/-- **A triangulated functor and an invertible summand of the second morphism**: for a
triangulated functor `F` and a distinguished triangle `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` whose second
morphism becomes invertible on the summand `X₂` after applying `F`, the image under `F` of the
first morphism followed by the projection to `X₁` is an isomorphism `F K ≅ F X₁`. -/
theorem Functor.isIso_map_comp_biprod_fst (hT : Triangle.mk k Φ δ ∈ distTriang C)
    [IsIso (F.map (biprod.inr ≫ Φ))] : IsIso (F.map (k ≫ biprod.fst)) := by
  have : IsIso (biprod.inr ≫ (F.mapBiprod X₁ X₂).inv ≫ F.map Φ) := by
    rwa [mapBiprod_inv, biprod.inr_desc_assoc, ← F.map_comp]
  simpa only [Category.assoc, mapBiprod_hom, biprod.lift_fst, ← F.map_comp] using
    isIso_comp_biprod_fst (F.map_distTriang_biprod hT)

/-- **A triangulated functor and an invertible summand of the second morphism**: for a
triangulated functor `F` and a distinguished triangle `K ⟶ X₁ ⊞ X₂ ⟶ Y ⟶ K⟦1⟧` whose second
morphism becomes invertible on the summand `X₁` after applying `F`, the image under `F` of the
first morphism followed by the projection to `X₂` is an isomorphism `F K ≅ F X₂`. -/
theorem Functor.isIso_map_comp_biprod_snd (hT : Triangle.mk k Φ δ ∈ distTriang C)
    [IsIso (F.map (biprod.inl ≫ Φ))] : IsIso (F.map (k ≫ biprod.snd)) := by
  have : IsIso (biprod.inl ≫ (F.mapBiprod X₁ X₂).inv ≫ F.map Φ) := by
    rwa [mapBiprod_inv, biprod.inl_desc_assoc, ← F.map_comp]
  simpa only [Category.assoc, mapBiprod_hom, biprod.lift_snd, ← F.map_comp] using
    isIso_comp_biprod_snd (F.map_distTriang_biprod hT)

end Functor

end CategoryTheory
