/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CosetSheaf.Action
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct

/-!
# The contracted product with a coset sheaf is an orbit sheaf

Let `G` be a sheaf of groups on a site, `i : K ⟶ G` a morphism of sheaves of groups and `P` a
`G`-torsor. The contracted product `P ×^G G/K` with the coset sheaf is the orbit sheaf `K\P`, the
sheafification of `U ↦ K(U)\P(U)`: the class of `p` corresponds to `[p, K]`, and `[p, gK]`
corresponds to the class of `g⁻¹ • p`. The torsor is a left torsor; for a right torsor with
`g • p = p g⁻¹` this is the identification `P/K ≅ P ×^G G/K`.

## Main definitions

* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheaf`: the orbit sheaf of a sheaf with an action of
  `G` by the image of `i : K ⟶ G`.
* `CategoryTheory.Sheaf.Torsor.orbitSheafIsoContractedProduct`: the isomorphism
  `K\P ≅ P ×^G G/K`.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{w}}

namespace MulActionSheaf

variable (X : MulActionSheaf G) (i : K ⟶ G)

/-- The presheaf of orbits `U ↦ K(U)\X(U)` of the sections of `X` under the image of
`i : K ⟶ G`. -/
def orbitPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := MulAction.orbitRel.Quotient (i.hom.app U).hom.range (X.sheaf.obj.obj U)
  map {U V} f := ↾Quotient.map' (X.sheaf.obj.map f) fun x y h ↦ by
    obtain ⟨⟨_, k, rfl⟩, rfl⟩ := h
    refine ⟨⟨_, K.obj.map f k, rfl⟩, ?_⟩
    change i.hom.app V (K.obj.map f k) • X.sheaf.obj.map f y =
      X.sheaf.obj.map f (i.hom.app U k • y)
    rw [X.map_smul, NatTrans.naturality_apply]
  map_id U := by
    ext q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg Quotient.mk'' (by simp)
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg Quotient.mk'' (by simp)

variable [HasWeakSheafify J (Type w)]

/-- The orbit sheaf `K\X`: the sheafification of the presheaf of orbits. -/
def orbitSheaf : Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (X.orbitPresheaf i)

/-- The class in the orbit sheaf of a section of `X`. -/
def orbitSheafMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) : (X.orbitSheaf i).obj.obj U :=
  (toSheafify J (X.orbitPresheaf i)).app U (Quotient.mk'' x)

variable {X i}

/-- Restriction of the class of a section is the class of the restricted section. -/
@[simp]
theorem orbitSheaf_map_orbitSheafMk {U V : Cᵒᵖ} (f : U ⟶ V) (x : X.sheaf.obj.obj U) :
    (X.orbitSheaf i).obj.map f (X.orbitSheafMk i x) =
      X.orbitSheafMk i (X.sheaf.obj.map f x) :=
  (NatTrans.naturality_apply (toSheafify J (X.orbitPresheaf i)) f (Quotient.mk'' x)).symm

/-- A section of `K` does not change the class in the orbit sheaf. -/
@[simp]
theorem orbitSheafMk_smul {U : Cᵒᵖ} (k : K.obj.obj U) (x : X.sheaf.obj.obj U) :
    X.orbitSheafMk i (i.hom.app U k • x) = X.orbitSheafMk i x :=
  congrArg ((toSheafify J (X.orbitPresheaf i)).app U) (Quotient.sound' ⟨⟨_, k, rfl⟩, rfl⟩)

/-- Two maps out of the orbit sheaf are equal if they agree on the classes of sections. -/
theorem orbitSheaf_hom_ext {Y : Sheaf J (Type w)} {f f' : X.orbitSheaf i ⟶ Y}
    (h : ∀ (U : Cᵒᵖ) (x : X.sheaf.obj.obj U),
      f.hom.app U (X.orbitSheafMk i x) = f'.hom.app U (X.orbitSheafMk i x)) : f = f' := by
  refine ObjectProperty.hom_ext _ (sheafify_hom_ext J _ _ Y.property ?_)
  ext U q
  induction q using Quotient.inductionOn with
  | h x => exact h U x

end MulActionSheaf

namespace Torsor

variable (P : Torsor G) (i : K ⟶ G)

variable [HasWeakSheafify J (Type w)] [(J.W (A := Type w)).IsMonoidal]

/-- The coset sheaf `G/K` with the left action of `G`. -/
@[expose] def _root_.CategoryTheory.Sheaf.MulActionSheaf.coset (i : K ⟶ G) : MulActionSheaf G where
  sheaf := cosetSheaf.{w} J i.hom
  mulAction U := cosetSheaf.instMulAction J i.hom U
  map_smul _ _ f g x := cosetSheaf.map_smul J i.hom f g x

/-- The class of the neutral element in the coset sheaf. -/
private def base (U : Cᵒᵖ) : (cosetSheaf.{w} J i.hom).obj.obj U :=
  (cosetSheaf.π J i.hom).app U (ULift.up 1)

private lemma smul_base {U : Cᵒᵖ} (g : G.obj.obj U) :
    g • base i U = (cosetSheaf.π J i.hom).app U (ULift.up g) := by
  rw [base, cosetSheaf.smul_π_app, mul_one]

/-- The map `K\P ⟶ P ×^G G/K` on the presheaf of orbits: `p ↦ [p, K]`. -/
private def toContracted :
    ((toMulActionSheaf G).obj P).orbitPresheaf i ⟶
      (P.contractedProduct (MulActionSheaf.coset i)).obj where
  app U := ↾_root_.Quotient.lift
    (fun p ↦ contractedProductMk (X := MulActionSheaf.coset i) p (base i U)) fun p q (h :
        MulAction.orbitRel (i.hom.app U).hom.range (P.sheaf.obj.obj U) p q) ↦ by
      obtain ⟨⟨_, k, rfl⟩, rfl⟩ := h
      have hk : i.hom.app U k • base i U = base i U := by
        rw [smul_base, base, ← one_mul (i.hom.app U k)]
        exact cosetSheaf.π_app_mul_of_mem J i.hom 1 ⟨k, rfl⟩
      have h := contractedProductMk_smul (X := MulActionSheaf.coset i) (i.hom.app U k) q
        (base i U)
      rwa [show i.hom.app U k • (show (MulActionSheaf.coset i).sheaf.obj.obj U from base i U) =
        base i U from hk] at h
  naturality U V f := by
    ext q
    induction q using Quotient.inductionOn with
    | h p =>
      have hb : (cosetSheaf.{w} J i.hom).obj.map f (base i U) = base i V := by
        rw [base, cosetSheaf.map_π_app, map_one, base]
      refine Eq.trans ?_ (contractedProduct_map_contractedProductMk
        (X := MulActionSheaf.coset i) f p (base i U)).symm
      exact congrArg (contractedProductMk (X := MulActionSheaf.coset i)
        (P.sheaf.obj.map f p)) hb.symm

/-- The value `g⁻¹ • p` in the orbit sheaf, which depends only on the coset `gK`. -/
private def ofCosetFun (U : Cᵒᵖ) (p : P.sheaf.obj.obj U)
    (c : G.obj.obj U ⧸ (i.hom.app U).hom.range) :
    (((toMulActionSheaf G).obj P).orbitSheaf i).obj.obj U :=
  _root_.Quotient.lift
    (fun g : G.obj.obj U ↦ ((toMulActionSheaf G).obj P).orbitSheafMk i (g⁻¹ • p))
    (fun g h (hgh : QuotientGroup.leftRel (i.hom.app U).hom.range g h) ↦ by
      obtain ⟨k, hk⟩ := QuotientGroup.leftRel_apply.mp hgh
      have : h⁻¹ • p = i.hom.app U k⁻¹ • g⁻¹ • p := by
        rw [smul_smul, map_inv, hk, mul_inv_rev, inv_inv, mul_inv_cancel_right]
      exact (MulActionSheaf.orbitSheafMk_smul (X := (toMulActionSheaf G).obj P) k⁻¹ _).symm.trans
        (congrArg _ this.symm))
    c

omit [(J.W (A := Type w)).IsMonoidal] in
private lemma ofCosetFun_mk (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) (g : G.obj.obj U) :
    ofCosetFun P i U p (QuotientGroup.mk g) =
      ((toMulActionSheaf G).obj P).orbitSheafMk i (g⁻¹ • p) :=
  (rfl)

/-- The map `P × (cosets) ⟶ K\P`, `(p, gK) ↦ g⁻¹ • p`. -/
private def ofCoset :
    P.sheaf.obj ⊗ cosetPresheaf.{w} i.hom ⟶ (((toMulActionSheaf G).obj P).orbitSheaf i).obj where
  app U := ↾fun x ↦ ofCosetFun P i U x.1 (cosetPresheaf.objEquiv i.hom U x.2)
  naturality U V f := by
    ext ⟨p, q⟩
    induction q using cosetPresheaf.induction_on i.hom with
    | h g =>
      change ofCosetFun P i V (P.sheaf.obj.map f p) (cosetPresheaf.objEquiv i.hom V
          ((cosetPresheaf.{w} i.hom).map f (cosetPresheaf.mk i.hom U g))) =
        (((toMulActionSheaf G).obj P).orbitSheaf i).obj.map f
          (ofCosetFun P i U p (cosetPresheaf.objEquiv i.hom U (cosetPresheaf.mk i.hom U g)))
      rw [cosetPresheaf.map_mk, cosetPresheaf.objEquiv_mk, cosetPresheaf.objEquiv_mk,
        ofCosetFun_mk, ofCosetFun_mk]
      refine Eq.trans ?_ (MulActionSheaf.orbitSheaf_map_orbitSheafMk
        (X := (toMulActionSheaf G).obj P) (i := i) f (g⁻¹ • p)).symm
      refine congrArg (((toMulActionSheaf G).obj P).orbitSheafMk i) ?_
      exact ((P.map_smul f g⁻¹ p).trans (by rw [map_inv])).symm

private lemma W_ofCoset : J.W (P.sheaf.obj ◁ toSheafify J (cosetPresheaf.{w} i.hom)) :=
  MorphismProperty.IsMonoidal.whiskerLeft _ _ (J.W_toSheafify _)

/-- The map `P × G/K ⟶ K\P`, `(p, gK) ↦ g⁻¹ • p`. -/
private def ofCosetSheaf :
    P.sheaf ⊗ (MulActionSheaf.coset i).sheaf ⟶ ((toMulActionSheaf G).obj P).orbitSheaf i :=
  ObjectProperty.homMk (((W_ofCoset P i).homEquiv _
    (((toMulActionSheaf G).obj P).orbitSheaf i).property).symm (ofCoset P i))

private lemma ofCosetSheaf_π {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (g : G.obj.obj U) :
    (ofCosetSheaf P i).hom.app U (p, (cosetSheaf.π J i.hom).app U (ULift.up g)) =
      ((toMulActionSheaf G).obj P).orbitSheafMk i (g⁻¹ • p) := by
  have h : P.sheaf.obj ◁ toSheafify J (cosetPresheaf.{w} i.hom) ≫ (ofCosetSheaf P i).hom =
      ofCoset P i :=
    ((W_ofCoset P i).homEquiv _ (((toMulActionSheaf G).obj P).orbitSheaf
        i).property).apply_symm_apply _
  rw [cosetSheaf.π_app_up]
  refine (congrArg (fun t ↦ t.app U (p, cosetPresheaf.mk i.hom U g)) h).trans ?_
  change ofCosetFun P i U p (cosetPresheaf.objEquiv i.hom U (cosetPresheaf.mk i.hom U g)) = _
  rw [cosetPresheaf.objEquiv_mk, ofCosetFun_mk]

private lemma ofCosetSheaf_smul (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U)
    (z : (MulActionSheaf.coset i).sheaf.obj.obj U) :
    (ofCosetSheaf P i).hom.app U (g • p, g • z) = (ofCosetSheaf P i).hom.app U (p, z) := by
  let α : ((G.obj ⋙ forget GrpCat.{w}) ⊗ P.sheaf.obj) ⊗ (cosetSheaf.{w} J i.hom).obj ⟶
      (((toMulActionSheaf G).obj P).orbitSheaf i).obj :=
    { app V := ↾fun x ↦ (ofCosetSheaf P i).hom.app V
        ((show G.obj.obj V from x.1.1) • x.1.2, (show G.obj.obj V from x.1.1) •
          (show (MulActionSheaf.coset i).sheaf.obj.obj V from x.2))
      naturality V W f := by
        ext ⟨⟨g, p⟩, z⟩
        refine Eq.trans ?_ (NatTrans.naturality_apply (ofCosetSheaf P i).hom f _)
        exact congrArg ((ofCosetSheaf P i).hom.app W)
          (Prod.ext (P.map_smul f g p).symm (cosetSheaf.map_smul J i.hom f g z).symm) }
  let β : ((G.obj ⋙ forget GrpCat.{w}) ⊗ P.sheaf.obj) ⊗ (cosetSheaf.{w} J i.hom).obj ⟶
      (((toMulActionSheaf G).obj P).orbitSheaf i).obj :=
    { app V := ↾fun x ↦ (ofCosetSheaf P i).hom.app V
        (x.1.2, show (MulActionSheaf.coset i).sheaf.obj.obj V from x.2)
      naturality V W f := by
        ext ⟨⟨_, p⟩, z⟩
        exact NatTrans.naturality_apply (ofCosetSheaf P i).hom f
          (show (P.sheaf ⊗ (MulActionSheaf.coset i).sheaf).obj.obj V from (p, z)) }
  have h : α = β := by
    refine cosetSheaf.tensor_hom_ext J i.hom fun V x h ↦ ?_
    change (ofCosetSheaf P i).hom.app V ((show G.obj.obj V from x.1) • x.2,
        (show G.obj.obj V from x.1) • (cosetSheaf.π J i.hom).app V (ULift.up h)) =
      (ofCosetSheaf P i).hom.app V (x.2, (cosetSheaf.π J i.hom).app V (ULift.up h))
    rw [cosetSheaf.smul_π_app, ofCosetSheaf_π, ofCosetSheaf_π, mul_inv_rev, mul_smul,
      inv_smul_smul]
  exact congrArg (fun t ↦ t.app U ((g, p), z)) h

/-- The orbit sheaf `K\P` of a `G`-torsor `P` is the contracted product `P ×^G G/K`. -/
def orbitSheafIsoContractedProduct :
    ((toMulActionSheaf G).obj P).orbitSheaf i ≅ P.contractedProduct (MulActionSheaf.coset i) where
  hom := ObjectProperty.homMk (sheafifyLift J (toContracted P i)
    (P.contractedProduct (MulActionSheaf.coset i)).property)
  inv := contractedProductDesc (ofCosetSheaf P i) (ofCosetSheaf_smul P i)
  hom_inv_id := by
    refine MulActionSheaf.orbitSheaf_hom_ext fun U p ↦ ?_
    have h : (sheafifyLift J (toContracted P i)
          (P.contractedProduct (MulActionSheaf.coset i)).property).app U
          (((toMulActionSheaf G).obj P).orbitSheafMk i p) =
        contractedProductMk (X := MulActionSheaf.coset i) p (base i U) :=
      congrArg (fun t ↦ t.app U (Quotient.mk'' p)) (toSheafify_sheafifyLift J (toContracted P i)
        (P.contractedProduct (MulActionSheaf.coset i)).property)
    change (contractedProductDesc (ofCosetSheaf P i) (ofCosetSheaf_smul P i)).hom.app U
      ((sheafifyLift J (toContracted P i) _).app U (((toMulActionSheaf G).obj P).orbitSheafMk i
          p)) =
        ((toMulActionSheaf G).obj P).orbitSheafMk i p
    rw [h]
    refine (contractedProductDesc_hom_app_contractedProductMk (ofCosetSheaf P i)
      (ofCosetSheaf_smul P i) p (base i U)).trans ((ofCosetSheaf_π P i p 1).trans ?_)
    exact congrArg (((toMulActionSheaf G).obj P).orbitSheafMk i)
      ((congrArg (fun g : G.obj.obj U ↦ g • (show P.sheaf.obj.obj U from p)) inv_one).trans
        (one_smul _ _))
  inv_hom_id := by
    refine contractedProduct_hom_ext ?_
    rw [Category.comp_id, ← Category.assoc, toContractedProduct_contractedProductDesc]
    refine ObjectProperty.hom_ext _ (cosetSheaf.tensor_hom_ext J i.hom fun U p g ↦ ?_)
    refine Eq.trans ?_ (toContractedProduct_hom_app (P := P) (X := MulActionSheaf.coset i)
      (p, show (MulActionSheaf.coset i).sheaf.obj.obj U from
        (cosetSheaf.π J i.hom).app U (ULift.up g))).symm
    change (sheafifyLift J (toContracted P i) _).app U ((ofCosetSheaf P i).hom.app U
        (p, (cosetSheaf.π J i.hom).app U (ULift.up g))) =
      contractedProductMk (X := MulActionSheaf.coset i) p
        ((cosetSheaf.π J i.hom).app U (ULift.up g))
    rw [ofCosetSheaf_π]
    have h := congrArg (fun t ↦ t.app U (Quotient.mk'' (g⁻¹ • p)))
      (toSheafify_sheafifyLift J (toContracted P i)
        (P.contractedProduct (MulActionSheaf.coset i)).property)
    refine h.trans ?_
    have h' := contractedProductMk_smul (X := MulActionSheaf.coset i) g (g⁻¹ • p) (base i U)
    rw [smul_inv_smul, show g • (show (MulActionSheaf.coset i).sheaf.obj.obj U from base i U) =
      (cosetSheaf.π J i.hom).app U (ULift.up g) from smul_base i g] at h'
    exact h'.symm

/-- The isomorphism `K\P ≅ P ×^G G/K` sends the class of `p` to `[p, K]`. -/
theorem orbitSheafIsoContractedProduct_hom_orbitSheafMk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) :
    (P.orbitSheafIsoContractedProduct i).hom.hom.app U
        (((toMulActionSheaf G).obj P).orbitSheafMk i p) =
      contractedProductMk (X := MulActionSheaf.coset i) p
        ((cosetSheaf.π J i.hom).app U (ULift.up 1)) :=
  congrArg (fun t ↦ t.app U (Quotient.mk'' p)) (toSheafify_sheafifyLift J (toContracted P i)
    (P.contractedProduct (MulActionSheaf.coset i)).property)

/-- The inverse of `K\P ≅ P ×^G G/K` sends `[p, gK]` to the class of `g⁻¹ • p`. -/
theorem orbitSheafIsoContractedProduct_inv_contractedProductMk {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (g : G.obj.obj U) :
    (P.orbitSheafIsoContractedProduct i).inv.hom.app U
        (contractedProductMk (X := MulActionSheaf.coset i) p
          ((cosetSheaf.π J i.hom).app U (ULift.up g))) =
      ((toMulActionSheaf G).obj P).orbitSheafMk i (g⁻¹ • p) :=
  (contractedProductDesc_hom_app_contractedProductMk _ _ _ _).trans (ofCosetSheaf_π P i p g)

end Torsor

end CategoryTheory.Sheaf
