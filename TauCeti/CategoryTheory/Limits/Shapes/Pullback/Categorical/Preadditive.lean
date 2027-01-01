/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Map
public import Mathlib.CategoryTheory.Preadditive.Comma
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Preadditive structure and biproducts on categorical pullbacks

For additive functors `F : A ⥤ B` and `G : C ⥤ B` between preadditive categories, the categorical
pullback `F ⊡ G` inherits a preadditive structure with componentwise addition and zero morphisms,
and both projections `π₁ F G` and `π₂ F G` are additive. A functor into `F ⊡ G` is additive
whenever its compositions with both projections are additive; in particular the functor
`CategoricalPullback.map` induced by a transformation of cospans is additive when its two outer
functors are, and preserves zero morphisms when they do. The componentwise bicone is a bilimit under
preservation of zero morphisms and of the two relevant biproducts, without additivity. When `A` and
`C` have zero objects (respectively binary biproducts), so does `F ⊡ G`, computed componentwise
using the preserved zero objects (respectively biproducts) in `B`. Biproducts of the two families of
components, the first of them preserved by `F`, and a compatible isomorphism in `B` form a biproduct
in `F ⊡ G` (`CategoryTheory.Limits.CategoricalPullback.biconeMkIsBilimit`). The fully faithful
embedding `toComma F G` into the comma category is additive.
-/

public section

open scoped ZeroObject

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  (F : A ⥤ B) (G : C ⥤ B)

section Zero

variable [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

instance instHomZero {x y : F ⊡ G} : Zero (x ⟶ y) where
  zero := ⟨0, 0, by simp⟩

instance instHasZeroMorphisms : HasZeroMorphisms (F ⊡ G) where
  zero _ _ := inferInstance
  comp_zero _ _ := hom_ext Limits.comp_zero Limits.comp_zero
  zero_comp _ _ _ _ := hom_ext Limits.zero_comp Limits.zero_comp

instance instPreservesZeroMorphismsπ₁ : (π₁ F G).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance instPreservesZeroMorphismsπ₂ : (π₂ F G).PreservesZeroMorphisms where
  map_zero _ _ := rfl

variable {F G}

@[simp] lemma zero_fst (x y : F ⊡ G) : (0 : x ⟶ y).fst = 0 := (rfl)
@[simp] lemma zero_snd (x y : F ⊡ G) : (0 : x ⟶ y).snd = 0 := (rfl)

/-- The functor induced by a transformation of cospans preserves zero morphisms when its two outer
functors do. -/
instance preservesZeroMorphisms_map {A' : Type u₄} {B' : Type u₅} {C' : Type u₆} [Category.{v₄} A']
    [Category.{v₅} B'] [Category.{v₆} C'] [HasZeroMorphisms A'] [HasZeroMorphisms B']
    [HasZeroMorphisms C'] {F' : A' ⥤ B'} {G' : C' ⥤ B'} [F'.PreservesZeroMorphisms]
    [G'.PreservesZeroMorphisms] (ψ : CatCospanTransform F G F' G') [ψ.left.PreservesZeroMorphisms]
    [ψ.right.PreservesZeroMorphisms] : (map ψ).PreservesZeroMorphisms where
  -- The components of `(map ψ).map 0` are `ψ.left.map 0` and `ψ.right.map 0`, by `map_map_fst` and
  -- `map_map_snd`.
  map_zero _ _ := hom_ext (ψ.left.map_zero _ _) (ψ.right.map_zero _ _)

section Bicone

variable {J : Type*} {x : J → F ⊡ G} (b₁ : Bicone fun j ↦ (x j).fst) (b₂ : Bicone fun j ↦ (x j).snd)
  (w : F.obj b₁.pt ≅ G.obj b₂.pt)
  (hπ : ∀ j, F.map (b₁.π j) ≫ (x j).iso.hom = w.hom ≫ G.map (b₂.π j))
  (hι : ∀ j, F.map (b₁.ι j) ≫ w.hom = (x j).iso.hom ≫ G.map (b₂.ι j))

/-- A bicone in `F ⊡ G` from bicones of the two families of components and an isomorphism of the
images of their points that is compatible with the projections and inclusions. -/
-- As for `binaryBicone`, its point must reduce in the types of the formulas for the arrows.
@[expose, simps]
def biconeMk : Bicone x where
  pt := ⟨b₁.pt, b₂.pt, w⟩
  π j := ⟨b₁.π j, b₂.π j, hπ j⟩
  ι j := ⟨b₁.ι j, b₂.ι j, hι j⟩
  ι_π i j := by
    obtain rfl | h := eq_or_ne i j
    · simpa using hom_ext (bicone_ι_π_self b₁ i) (bicone_ι_π_self b₂ i)
    · simpa [h] using hom_ext (bicone_ι_π_ne b₁ h) (bicone_ι_π_ne b₂ h)

variable {b₁ b₂} [PreservesBiproduct (fun j ↦ (x j).fst) F]

omit [G.PreservesZeroMorphisms] in
include hπ in
/-- Compatibility with the isomorphisms of a pair of morphisms into the points of the components can
be checked after composing with the projections. -/
private theorem map_comp_eq_of_comp_π {y : F ⊡ G} (hb₁ : b₁.IsBilimit) (f₁ : y.fst ⟶ b₁.pt)
    (f₂ : y.snd ⟶ b₂.pt) (h : ∀ k, F.map (f₁ ≫ b₁.π k) ≫ (x k).iso.hom =
      y.iso.hom ≫ G.map (f₂ ≫ b₂.π k)) :
    F.map f₁ ≫ w.hom = y.iso.hom ≫ G.map f₂ := by
  -- The summands of `F.mapBicone b₁` are the objects `F.obj (x k).fst` only by unfolding a
  -- composite of functions, so the type of the goal is given.
  refine (Iso.eq_comp_inv w).1 <| (isBilimitOfPreserves F hb₁).isLimit.hom_ext fun ⟨k⟩ ↦
    (?_ : F.map f₁ ≫ F.map (b₁.π k) = _ ≫ F.map (b₁.π k))
  rw [← cancel_mono (x k).iso.hom, ← F.map_comp, h, Category.assoc, hπ, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, G.map_comp]

omit [G.PreservesZeroMorphisms] in
include hι in
/-- Compatibility with the isomorphisms of a pair of morphisms out of the points of the components
can be checked after composing with the inclusions. -/
private theorem map_comp_eq_of_ι_comp {y : F ⊡ G} (hb₁ : b₁.IsBilimit) (f₁ : b₁.pt ⟶ y.fst)
    (f₂ : b₂.pt ⟶ y.snd) (h : ∀ k, F.map (b₁.ι k ≫ f₁) ≫ y.iso.hom =
      (x k).iso.hom ≫ G.map (b₂.ι k ≫ f₂)) :
    F.map f₁ ≫ y.iso.hom = w.hom ≫ G.map f₂ := by
  -- As above, the type of the goal is given because of the summands of `F.mapBicone b₁`.
  refine (isBilimitOfPreserves F hb₁).isColimit.hom_ext fun ⟨k⟩ ↦
    (?_ : F.map (b₁.ι k) ≫ _ = F.map (b₁.ι k) ≫ _)
  rw [← F.map_comp_assoc, h, reassoc_of% hι k, G.map_comp]

omit [G.PreservesZeroMorphisms] in
include hπ in
/-- For biproducts, the first of them preserved by `F`, compatibility of the isomorphism `w` with
the projections implies its compatibility with the inclusions, the last hypothesis of
`CategoryTheory.Limits.CategoricalPullback.biconeMk`. -/
theorem map_ι_comp_eq_of_map_π_comp_eq (hb₁ : b₁.IsBilimit) (j : J) :
    F.map (b₁.ι j) ≫ w.hom = (x j).iso.hom ≫ G.map (b₂.ι j) := by
  refine map_comp_eq_of_comp_π w hπ hb₁ _ _ fun k ↦ ?_
  obtain rfl | h := eq_or_ne j k
  · simp
  -- `G` sends the zero morphism between the summands `j` and `k` to zero, since the zero morphism
  -- from `b₂.pt` to the summand `k` factors through both of their projections.
  have h₀ : (x j).iso.hom ≫ G.map (0 : (x j).snd ⟶ (x k).snd) = 0 := by
    have hG : G.map (b₂.π j) ≫ G.map (0 : (x j).snd ⟶ (x k).snd) =
        G.map (b₂.π k) ≫ G.map (0 : (x k).snd ⟶ (x k).snd) := by
      rw [← G.map_comp, ← G.map_comp, comp_zero, comp_zero]
    have hF (i : J) : F.map (b₁.ι j) ≫ w.hom ≫ G.map (b₂.π i) =
        F.map (b₁.ι j ≫ b₁.π i) ≫ (x i).iso.hom := by
      rw [← hπ, F.map_comp_assoc]
    have := congrArg (F.map (b₁.ι j) ≫ w.hom ≫ ·) hG
    simpa [reassoc_of% hF, bicone_ι_π_ne b₁ h] using this
  rw [bicone_ι_π_ne b₁ h, bicone_ι_π_ne b₂ h, h₀, F.map_zero, zero_comp]

private noncomputable def biconeMkIsLimit (hb₁ : b₁.IsBilimit) (hb₂ : b₂.IsBilimit) :
    IsLimit (biconeMk b₁ b₂ w hπ hι).toCone :=
  let s₁ (s : Cone (Discrete.functor x)) := Fan.mk s.pt.fst fun j ↦ (s.π.app ⟨j⟩).fst
  let s₂ (s : Cone (Discrete.functor x)) := Fan.mk s.pt.snd fun j ↦ (s.π.app ⟨j⟩).snd
  { lift s := ⟨hb₁.isLimit.lift (s₁ s), hb₂.isLimit.lift (s₂ s),
      map_comp_eq_of_comp_π w hπ hb₁ _ _ fun k ↦
        (congrArg (F.map · ≫ (x k).iso.hom) (hb₁.isLimit.fac (s₁ s) ⟨k⟩)).trans <|
          (s.π.app ⟨k⟩).w.trans <|
            congrArg (s.pt.iso.hom ≫ G.map ·) (hb₂.isLimit.fac (s₂ s) ⟨k⟩).symm⟩
    fac s j := hom_ext (hb₁.isLimit.fac (s₁ s) j) (hb₂.isLimit.fac (s₂ s) j)
    uniq s m h := hom_ext
      (hb₁.isLimit.uniq (s₁ s) m.fst fun j ↦ congrArg Hom.fst (h j))
      (hb₂.isLimit.uniq (s₂ s) m.snd fun j ↦ congrArg Hom.snd (h j)) }

private noncomputable def biconeMkIsColimit (hb₁ : b₁.IsBilimit) (hb₂ : b₂.IsBilimit) :
    IsColimit (biconeMk b₁ b₂ w hπ hι).toCocone :=
  let s₁ (s : Cocone (Discrete.functor x)) := Cofan.mk s.pt.fst fun j ↦ (s.ι.app ⟨j⟩).fst
  let s₂ (s : Cocone (Discrete.functor x)) := Cofan.mk s.pt.snd fun j ↦ (s.ι.app ⟨j⟩).snd
  { desc s := ⟨hb₁.isColimit.desc (s₁ s), hb₂.isColimit.desc (s₂ s),
      map_comp_eq_of_ι_comp w hι hb₁ _ _ fun k ↦
        (congrArg (F.map · ≫ s.pt.iso.hom) (hb₁.isColimit.fac (s₁ s) ⟨k⟩)).trans <|
          (s.ι.app ⟨k⟩).w.trans <|
            congrArg ((x k).iso.hom ≫ G.map ·) (hb₂.isColimit.fac (s₂ s) ⟨k⟩).symm⟩
    fac s j := hom_ext (hb₁.isColimit.fac (s₁ s) j) (hb₂.isColimit.fac (s₂ s) j)
    uniq s m h := hom_ext
      (hb₁.isColimit.uniq (s₁ s) m.fst fun j ↦ congrArg Hom.fst (h j))
      (hb₂.isColimit.uniq (s₂ s) m.snd fun j ↦ congrArg Hom.snd (h j)) }

/-- A bicone in `F ⊡ G` is a biproduct when its two components are, if `F` preserves the first of
them. Then `G` preserves the second, by the compatibility of `w`. -/
noncomputable def biconeMkIsBilimit (hb₁ : b₁.IsBilimit) (hb₂ : b₂.IsBilimit) :
    (biconeMk b₁ b₂ w hπ hι).IsBilimit where
  isLimit := biconeMkIsLimit w hπ hι hb₁ hb₂
  isColimit := biconeMkIsColimit w hπ hι hb₁ hb₂

end Bicone

section BinaryBicone

variable (x y : F ⊡ G) [HasBinaryBiproduct x.fst y.fst] [HasBinaryBiproduct x.snd y.snd]
  [PreservesBinaryBiproduct x.fst y.fst F] [PreservesBinaryBiproduct x.snd y.snd G]

/-- The componentwise binary bicone in `F ⊡ G`. -/
-- Its point must reduce in the types of the comparison and four biproduct arrow formulas.
@[expose] noncomputable def binaryBicone : BinaryBicone x y :=
  { pt := ⟨x.fst ⊞ y.fst, x.snd ⊞ y.snd, Functor.mapBiprodIso x.iso y.iso⟩
    fst := ⟨biprod.fst, biprod.fst, (Functor.mapBiprodIso_hom_map_fst x.iso y.iso).symm⟩
    snd := ⟨biprod.snd, biprod.snd, (Functor.mapBiprodIso_hom_map_snd x.iso y.iso).symm⟩
    inl := ⟨biprod.inl, biprod.inl, Functor.map_inl_mapBiprodIso_hom x.iso y.iso⟩
    inr := ⟨biprod.inr, biprod.inr, Functor.map_inr_mapBiprodIso_hom x.iso y.iso⟩
    inl_fst := hom_ext biprod.inl_fst biprod.inl_fst
    inl_snd := hom_ext biprod.inl_snd biprod.inl_snd
    inr_fst := hom_ext biprod.inr_fst biprod.inr_fst
    inr_snd := hom_ext biprod.inr_snd biprod.inr_snd }

@[simp] theorem binaryBicone_pt_fst :
    (binaryBicone x y).pt.fst = (x.fst ⊞ y.fst) := (rfl)

@[simp] theorem binaryBicone_pt_snd :
    (binaryBicone x y).pt.snd = (x.snd ⊞ y.snd) := (rfl)

theorem binaryBicone_pt_iso :
    (binaryBicone x y).pt.iso =
      Functor.mapBiprodIso x.iso y.iso :=
  (rfl)

@[simp] theorem binaryBicone_fst_fst :
    (binaryBicone x y).fst.fst = biprod.fst := (rfl)

@[simp] theorem binaryBicone_fst_snd :
    (binaryBicone x y).fst.snd = biprod.fst := (rfl)

@[simp] theorem binaryBicone_snd_fst :
    (binaryBicone x y).snd.fst = biprod.snd := (rfl)

@[simp] theorem binaryBicone_snd_snd :
    (binaryBicone x y).snd.snd = biprod.snd := (rfl)

@[simp] theorem binaryBicone_inl_fst :
    (binaryBicone x y).inl.fst = biprod.inl := (rfl)

@[simp] theorem binaryBicone_inl_snd :
    (binaryBicone x y).inl.snd = biprod.inl := (rfl)

@[simp] theorem binaryBicone_inr_fst :
    (binaryBicone x y).inr.fst = biprod.inr := (rfl)

@[simp] theorem binaryBicone_inr_snd :
    (binaryBicone x y).inr.snd = biprod.inr := (rfl)

@[reassoc (attr := simp)]
theorem binaryBicone_pt_iso_hom_map_fst :
    (binaryBicone x y).pt.iso.hom ≫ G.map biprod.fst = F.map biprod.fst ≫ x.iso.hom :=
  Functor.mapBiprodIso_hom_map_fst x.iso y.iso

@[reassoc (attr := simp)]
theorem binaryBicone_pt_iso_hom_map_snd :
    (binaryBicone x y).pt.iso.hom ≫ G.map biprod.snd = F.map biprod.snd ≫ y.iso.hom :=
  Functor.mapBiprodIso_hom_map_snd x.iso y.iso

@[reassoc, simp]
theorem map_inl_binaryBicone_pt_iso_hom :
    F.map biprod.inl ≫ (binaryBicone x y).pt.iso.hom = x.iso.hom ≫ G.map biprod.inl :=
  Functor.map_inl_mapBiprodIso_hom x.iso y.iso

@[reassoc, simp]
theorem map_inr_binaryBicone_pt_iso_hom :
    F.map biprod.inr ≫ (binaryBicone x y).pt.iso.hom = y.iso.hom ≫ G.map biprod.inr :=
  Functor.map_inr_mapBiprodIso_hom x.iso y.iso

private noncomputable def binaryBiconeIsLimit : IsLimit (binaryBicone x y).toCone :=
  BinaryFan.isLimitMk
    (fun s ↦ ⟨biprod.lift s.fst.fst s.snd.fst, biprod.lift s.fst.snd s.snd.snd, by
      -- Expose the mapped projections of the chosen bicone. The pullback points reduce
      -- to biproducts only at default transparency, so reassociate with erw before simp.
      apply BinaryFan.IsLimit.hom_ext
        (isBinaryBilimitOfPreserves G (BinaryBiproduct.isBilimit x.snd y.snd)).isLimit
      · change (F.map (biprod.lift s.fst.fst s.snd.fst) ≫ (binaryBicone x y).pt.iso.hom) ≫
            G.map biprod.fst =
          (s.pt.iso.hom ≫ G.map (biprod.lift s.fst.snd s.snd.snd)) ≫ G.map biprod.fst
        erw [Category.assoc, binaryBicone_pt_iso_hom_map_fst]
        simp only [Category.assoc, ← F.map_comp_assoc,
          biprod.lift_fst, ← G.map_comp, s.fst.w]
      · change (F.map (biprod.lift s.fst.fst s.snd.fst) ≫ (binaryBicone x y).pt.iso.hom) ≫
            G.map biprod.snd =
          (s.pt.iso.hom ≫ G.map (biprod.lift s.fst.snd s.snd.snd)) ≫ G.map biprod.snd
        erw [Category.assoc, binaryBicone_pt_iso_hom_map_snd]
        simp only [Category.assoc, ← F.map_comp_assoc,
          biprod.lift_snd, ← G.map_comp, s.snd.w]⟩)
    (fun _ ↦ hom_ext (biprod.lift_fst ..) (biprod.lift_fst ..))
    (fun _ ↦ hom_ext (biprod.lift_snd ..) (biprod.lift_snd ..))
    (fun _ _ h₁ h₂ ↦ hom_ext
      (biprod.hom_ext _ _ (by rw [biprod.lift_fst]; exact congrArg Hom.fst h₁)
        (by rw [biprod.lift_snd]; exact congrArg Hom.fst h₂))
      (biprod.hom_ext _ _ (by rw [biprod.lift_fst]; exact congrArg Hom.snd h₁)
        (by rw [biprod.lift_snd]; exact congrArg Hom.snd h₂)))

private noncomputable def binaryBiconeIsColimit : IsColimit (binaryBicone x y).toCocone :=
  BinaryCofan.isColimitMk
    (fun s ↦ ⟨biprod.desc s.inl.fst s.inr.fst, biprod.desc s.inl.snd s.inr.snd, by
      -- As above, the injections have codomain the underlying biproduct only after
      -- unfolding the point of the bicone. Reassociate just the right side at that type.
      apply BinaryCofan.IsColimit.hom_ext
        (isBinaryBilimitOfPreserves F (BinaryBiproduct.isBilimit x.fst y.fst)).isColimit
      · change F.map biprod.inl ≫ F.map (biprod.desc s.inl.fst s.inr.fst) ≫ s.pt.iso.hom =
          F.map biprod.inl ≫ (binaryBicone x y).pt.iso.hom ≫
            G.map (biprod.desc s.inl.snd s.inr.snd)
        conv_rhs => erw [← Category.assoc, map_inl_binaryBicone_pt_iso_hom,
          Category.assoc, ← G.map_comp]
        simp only [← F.map_comp_assoc, biprod.inl_desc, s.inl.w]
      · change F.map biprod.inr ≫ F.map (biprod.desc s.inl.fst s.inr.fst) ≫ s.pt.iso.hom =
          F.map biprod.inr ≫ (binaryBicone x y).pt.iso.hom ≫
            G.map (biprod.desc s.inl.snd s.inr.snd)
        conv_rhs => erw [← Category.assoc, map_inr_binaryBicone_pt_iso_hom,
          Category.assoc, ← G.map_comp]
        simp only [← F.map_comp_assoc, biprod.inr_desc, s.inr.w]⟩)
    (fun _ ↦ hom_ext (biprod.inl_desc ..) (biprod.inl_desc ..))
    (fun _ ↦ hom_ext (biprod.inr_desc ..) (biprod.inr_desc ..))
    (fun _ _ h₁ h₂ ↦ hom_ext
      (biprod.hom_ext' _ _ (by rw [biprod.inl_desc]; exact congrArg Hom.fst h₁)
        (by rw [biprod.inr_desc]; exact congrArg Hom.fst h₂))
      (biprod.hom_ext' _ _ (by rw [biprod.inl_desc]; exact congrArg Hom.snd h₁)
        (by rw [biprod.inr_desc]; exact congrArg Hom.snd h₂)))

/-- The componentwise binary bicone is a bilimit when both functors preserve this pair. -/
noncomputable def binaryBiconeIsBilimit : (binaryBicone x y).IsBilimit where
  isLimit := binaryBiconeIsLimit x y
  isColimit := binaryBiconeIsColimit x y

instance preservesBinaryBiproductπ₁ : PreservesBinaryBiproduct x y (π₁ F G) :=
  preservesBinaryBiproduct_of_mapBinaryBicone _ (binaryBiconeIsBilimit x y)
    (BinaryBiproduct.isBilimit x.fst y.fst)

instance preservesBinaryBiproductπ₂ : PreservesBinaryBiproduct x y (π₂ F G) :=
  preservesBinaryBiproduct_of_mapBinaryBicone _ (binaryBiconeIsBilimit x y)
    (BinaryBiproduct.isBilimit x.snd y.snd)

end BinaryBicone

section BinaryBiproducts

variable [PreservesBinaryBiproducts F] [PreservesBinaryBiproducts G]

/-- Pullbacks of functors preserving binary biproducts have componentwise binary biproducts. -/
instance instHasBinaryBiproducts [HasBinaryBiproducts A] [HasBinaryBiproducts C] :
    HasBinaryBiproducts (F ⊡ G) where
  has_binary_biproduct x y :=
    HasBinaryBiproduct.mk ⟨binaryBicone x y, binaryBiconeIsBilimit x y⟩

/-- The comparison of the canonical binary biproduct is the biproduct of the two comparisons,
transported along the projection and functor biproduct isomorphisms. -/
@[simp] theorem biprod_iso [HasBinaryBiproducts A] [HasBinaryBiproducts C] (x y : F ⊡ G) :
    (x ⊞ y).iso =
      (F.mapIso ((π₁ F G).mapBiprod x y) ≪≫ F.mapBiprod x.fst y.fst) ≪≫
        biprod.mapIso x.iso y.iso ≪≫
        (G.mapIso ((π₂ F G).mapBiprod x y) ≪≫ G.mapBiprod x.snd y.snd).symm := by
  have he : (x ⊞ y).iso =
      Functor.mapBiprodIso (F := π₁ F G ⋙ F) (G := π₂ F G ⋙ G) (X := x) (Y := y)
        (X' := x) (Y' := y) x.iso y.iso := by
    apply Iso.ext
    refine Functor.map_biprod_hom_ext (F := π₂ F G ⋙ G) (X := x) (Y := y) ?_ ?_
    -- The components x.iso and y.iso use F.obj and G.obj on the two projections,
    -- which are the values of the composite functors by definition.
    · erw [Functor.mapBiprodIso_hom_map_fst]
      exact (biprod.fst : x ⊞ y ⟶ x).w.symm
    · erw [Functor.mapBiprodIso_hom_map_snd]
      exact (biprod.snd : x ⊞ y ⟶ y).w.symm
  -- Unfold the composite functor values back to the component notation.
  erw [he, Functor.mapBiprodIso_def, Functor.mapBiprod_comp, Functor.mapBiprod_comp]
  rfl

end BinaryBiproducts

/-- An object of the categorical pullback is zero exactly when its two components are zero. -/
theorem isZero_iff {x : F ⊡ G} : IsZero x ↔ IsZero x.fst ∧ IsZero x.snd := by
  refine ⟨fun h ↦ ⟨(π₁ F G).map_isZero h, (π₂ F G).map_isZero h⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  exact (IsZero.iff_id_eq_zero x).mpr
    (hom_ext ((IsZero.iff_id_eq_zero _).mp h₁) ((IsZero.iff_id_eq_zero _).mp h₂))

variable [HasZeroObject A] [HasZeroObject C]

/-- The categorical pullback of zero-preserving functors between categories with zero objects
has a zero object, formed from the component zero objects. -/
instance instHasZeroObject : HasZeroObject (F ⊡ G) := by
  let z : F ⊡ G :=
    ⟨0, 0, (F.map_isZero (isZero_zero A)).iso (G.map_isZero (isZero_zero C))⟩
  exact (isZero_iff.mpr ⟨isZero_zero A, isZero_zero C⟩ : IsZero z).hasZeroObject

end Zero

variable [Preadditive A] [Preadditive B] [Preadditive C] [F.Additive] [G.Additive]

variable {F G}

/-- The embedding into the comma category preserves the componentwise zero morphism. -/
theorem toComma_map_zero {x y : F ⊡ G} : (toComma F G).map (0 : x ⟶ y) = 0 := by
  refine Comma.hom_ext _ _ ?_ ?_
  · rw [toComma_map_left, zero_fst, ← Comma.fst_map]
    exact ((Comma.fst F G).map_zero ((toComma F G).obj x) ((toComma F G).obj y)).symm
  · rw [toComma_map_right, zero_snd, ← Comma.snd_map]
    exact ((Comma.snd F G).map_zero ((toComma F G).obj x) ((toComma F G).obj y)).symm

/-- The fully faithful comma embedding transports the hom group while keeping the
componentwise zero from the zero-morphism structure. -/
instance instHomAddCommGroup {x y : F ⊡ G} : AddCommGroup (x ⟶ y) := by
  let e := (fullyFaithfulToComma F G).homEquiv (X := x) (Y := y)
  letI := e.add
  letI := e.Neg
  letI := e.sub
  letI := e.smul ℕ
  letI := e.smul ℤ
  refine e.injective.addCommGroup e ?_ (fun _ _ ↦ e.apply_symm_apply _)
    (fun _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)
    (fun _ _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)
  simp only [e, Functor.FullyFaithful.homEquiv_apply, toComma_map_zero]

private theorem toComma_map_add_aux {x y : F ⊡ G} (f g : x ⟶ y) :
    (toComma F G).map (f + g) = (toComma F G).map f + (toComma F G).map g :=
  (fullyFaithfulToComma F G).homEquiv.apply_symm_apply _

variable (F G)

/-- The categorical pullback of additive functors has componentwise preadditive structure. -/
instance instPreadditive : Preadditive (F ⊡ G) where
  add_comp _ _ _ _ _ _ := (toComma F G).map_injective (by
    simp only [Functor.map_comp, toComma_map_add_aux, Preadditive.add_comp])
  comp_add _ _ _ _ _ _ := (toComma F G).map_injective (by
    simp only [Functor.map_comp, toComma_map_add_aux, Preadditive.comp_add])

example : instHasZeroMorphisms F G = Preadditive.preadditiveHasZeroMorphisms := by
  with_reducible_and_instances rfl

/-- The embedding into the comma category preserves componentwise addition. -/
instance : (toComma F G).Additive where
  map_add := toComma_map_add_aux _ _

/-- The first projection from the categorical pullback of additive functors is additive. -/
instance instAdditiveπ₁ : (π₁ F G).Additive := by
  rw [← toComma_comp_fst]
  infer_instance

/-- The second projection from the categorical pullback of additive functors is additive. -/
instance instAdditiveπ₂ : (π₂ F G).Additive := by
  rw [← toComma_comp_snd]
  infer_instance

variable {F G}

@[simp] lemma add_fst {x y : F ⊡ G} (f g : x ⟶ y) : (f + g).fst = f.fst + g.fst :=
  (π₁ F G).map_add
@[simp] lemma add_snd {x y : F ⊡ G} (f g : x ⟶ y) : (f + g).snd = f.snd + g.snd :=
  (π₂ F G).map_add
@[simp] lemma neg_fst {x y : F ⊡ G} (f : x ⟶ y) : (-f).fst = -f.fst :=
  (π₁ F G).map_neg
@[simp] lemma neg_snd {x y : F ⊡ G} (f : x ⟶ y) : (-f).snd = -f.snd :=
  (π₂ F G).map_neg
@[simp] lemma sub_fst {x y : F ⊡ G} (f g : x ⟶ y) : (f - g).fst = f.fst - g.fst :=
  (π₁ F G).map_sub
@[simp] lemma sub_snd {x y : F ⊡ G} (f g : x ⟶ y) : (f - g).snd = f.snd - g.snd :=
  (π₂ F G).map_sub
@[simp] lemma nsmul_fst {x y : F ⊡ G} (n : ℕ) (f : x ⟶ y) : (n • f).fst = n • f.fst :=
  (π₁ F G).map_nsmul
@[simp] lemma nsmul_snd {x y : F ⊡ G} (n : ℕ) (f : x ⟶ y) : (n • f).snd = n • f.snd :=
  (π₂ F G).map_nsmul
@[simp] lemma zsmul_fst {x y : F ⊡ G} (n : ℤ) (f : x ⟶ y) : (n • f).fst = n • f.fst :=
  (π₁ F G).map_zsmul
@[simp] lemma zsmul_snd {x y : F ⊡ G} (n : ℤ) (f : x ⟶ y) : (n • f).snd = n • f.snd :=
  (π₂ F G).map_zsmul

/-- A functor into `F ⊡ G` is additive when its compositions with both projections are. -/
theorem _root_.CategoryTheory.Functor.additive_of_comp_π₁_of_comp_π₂
    {X : Type u₄} [Category.{v₄} X] [Preadditive X] (K : X ⥤ F ⊡ G)
    [(K ⋙ π₁ F G).Additive] [(K ⋙ π₂ F G).Additive] : K.Additive where
  map_add {x y f g} := hom_ext
    (by
      rw [add_fst]
      exact (K ⋙ π₁ F G).map_add (f := f) (g := g))
    (by
      rw [add_snd]
      exact (K ⋙ π₂ F G).map_add (f := f) (g := g))

section Map

variable {A' : Type u₄} {B' : Type u₅} {C' : Type u₆} [Category.{v₄} A'] [Category.{v₅} B']
  [Category.{v₆} C'] {F' : A' ⥤ B'} {G' : C' ⥤ B'} (ψ : CatCospanTransform F G F' G')

/-- The functor induced by a transformation of cospans of additive functors is additive when its
two outer functors are. -/
instance additive_map [Preadditive A'] [Preadditive B'] [Preadditive C'] [F'.Additive]
    [G'.Additive] [ψ.left.Additive] [ψ.right.Additive] : (map ψ).Additive :=
  -- The projections of `map ψ` are `π₁ F G ⋙ ψ.left` and `π₂ F G ⋙ ψ.right` by definition.
  have : (map ψ ⋙ π₁ F' G').Additive := inferInstanceAs (π₁ F G ⋙ ψ.left).Additive
  have : (map ψ ⋙ π₂ F' G').Additive := inferInstanceAs (π₂ F G ⋙ ψ.right).Additive
  Functor.additive_of_comp_π₁_of_comp_π₂ _

end Map

end CategoryTheory.Limits.CategoricalPullback
