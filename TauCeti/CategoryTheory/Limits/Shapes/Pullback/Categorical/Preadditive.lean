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
using the preserved zero objects (respectively biproducts) in `B`. The fully faithful embedding
`toComma F G` into the comma category is additive.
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

section BinaryBicone

variable (x y : F ⊡ G) [HasBinaryBiproduct x.fst y.fst] [HasBinaryBiproduct x.snd y.snd]
  [PreservesBinaryBiproduct x.fst y.fst F] [PreservesBinaryBiproduct x.snd y.snd G]

/-- The componentwise binary bicone in `F ⊡ G`. -/
-- Its point must reduce in the types of the comparison and four biproduct arrow formulas.
@[expose] noncomputable def binaryBicone : BinaryBicone x y :=
  let isoF := F.mapBiprod x.fst y.fst
  let isoG := (G.mapBiprod x.snd y.snd).symm
  { pt := ⟨x.fst ⊞ y.fst, x.snd ⊞ y.snd, isoF ≪≫ biprod.mapIso x.iso y.iso ≪≫ isoG⟩
    fst := ⟨biprod.fst, biprod.fst, by simp [isoF, isoG]⟩
    snd := ⟨biprod.snd, biprod.snd, by simp [isoF, isoG]⟩
    inl := ⟨biprod.inl, biprod.inl, by simp [isoF, isoG]⟩
    inr := ⟨biprod.inr, biprod.inr, by simp [isoF, isoG]⟩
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
      F.mapBiprod x.fst y.fst ≪≫ biprod.mapIso x.iso y.iso ≪≫ (G.mapBiprod x.snd y.snd).symm :=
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
  (binaryBicone x y).fst.w.symm

@[reassoc (attr := simp)]
theorem binaryBicone_pt_iso_hom_map_snd :
    (binaryBicone x y).pt.iso.hom ≫ G.map biprod.snd = F.map biprod.snd ≫ y.iso.hom :=
  (binaryBicone x y).snd.w.symm

@[reassoc, simp]
theorem map_inl_binaryBicone_pt_iso_hom :
    F.map biprod.inl ≫ (binaryBicone x y).pt.iso.hom = x.iso.hom ≫ G.map biprod.inl :=
  (binaryBicone x y).inl.w

@[reassoc, simp]
theorem map_inr_binaryBicone_pt_iso_hom :
    F.map biprod.inr ≫ (binaryBicone x y).pt.iso.hom = y.iso.hom ≫ G.map biprod.inr :=
  (binaryBicone x y).inr.w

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
  let eF : F.obj (x ⊞ y).fst ≅ F.obj x.fst ⊞ F.obj y.fst := (π₁ F G ⋙ F).mapBiprod x y
  let eG : G.obj (x ⊞ y).snd ≅ G.obj x.snd ⊞ G.obj y.snd := (π₂ F G ⋙ G).mapBiprod x y
  refine Eq.trans (b := eF ≪≫ biprod.mapIso x.iso y.iso ≪≫ eG.symm) ?_ ?_
  swap
  · exact congrArg₂ (fun a b ↦ a ≪≫ biprod.mapIso x.iso y.iso ≪≫ b.symm)
      ((π₁ F G).mapBiprod_comp F x y)
      ((π₂ F G).mapBiprod_comp G x y)
  apply Iso.ext
  apply (cancel_mono eG.hom).mp
  -- Express the composite isomorphism as the three underlying comparison maps.
  change _ ≫ eG.hom = (eF.hom ≫ (biprod.mapIso x.iso y.iso).hom ≫ eG.inv) ≫ eG.hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hF₁ : eF.hom ≫ biprod.fst = F.map (biprod.fst : x ⊞ y ⟶ x).fst :=
    biprod.lift_fst (F.map (biprod.fst : x ⊞ y ⟶ x).fst) (F.map (biprod.snd : x ⊞ y ⟶ y).fst)
  have hF₂ : eF.hom ≫ biprod.snd = F.map (biprod.snd : x ⊞ y ⟶ y).fst :=
    biprod.lift_snd (F.map (biprod.fst : x ⊞ y ⟶ x).fst) (F.map (biprod.snd : x ⊞ y ⟶ y).fst)
  have hG₁ : eG.hom ≫ biprod.fst = G.map (biprod.fst : x ⊞ y ⟶ x).snd :=
    biprod.lift_fst (G.map (biprod.fst : x ⊞ y ⟶ x).snd) (G.map (biprod.snd : x ⊞ y ⟶ y).snd)
  have hG₂ : eG.hom ≫ biprod.snd = G.map (biprod.snd : x ⊞ y ⟶ y).snd :=
    biprod.lift_snd (G.map (biprod.fst : x ⊞ y ⟶ x).snd) (G.map (biprod.snd : x ⊞ y ⟶ y).snd)
  apply biprod.hom_ext
  · rw [Category.assoc, hG₁, Category.assoc, biprod.mapIso_hom, biprod.map_fst,
      ← Category.assoc, hF₁]
    exact (biprod.fst : x ⊞ y ⟶ x).w.symm
  · rw [Category.assoc, hG₂, Category.assoc, biprod.mapIso_hom, biprod.map_snd,
      ← Category.assoc, hF₂]
    exact (biprod.snd : x ⊞ y ⟶ y).w.symm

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
