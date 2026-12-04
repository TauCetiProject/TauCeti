/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import TauCeti.Geometry.Toric.Algebraic.Fan.Category.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Basic

/-!
# Binary products in the category of fans

The product fan `Φ.prod Ψ`, with its two projections, is a categorical product in
`TauCeti.Toric.FanCat`: a pair of fan morphisms with a common source factors uniquely through it
by the pairing `TauCeti.Toric.FanHom.prod`. Consequently `FanCat` has binary products, and the
categorical product of two bundled fans is the bundled product fan.

## Main definitions and results

* `TauCeti.Toric.FanCat.prodFan`: the binary fan formed by the product fan and its projections.
* `TauCeti.Toric.FanCat.isLimitProdFan`: this binary fan is a limit cone.
* `TauCeti.Toric.FanCat.prodIso`: the categorical product of two bundled fans is the bundled
  product fan, compatibly with the projections and with pairings
  (`TauCeti.Toric.FanCat.lift_prodIso_hom`), and carrying `prod.map` to `FanHom.prodMap`
  (`TauCeti.Toric.FanCat.prodMap_prodIso_hom`).

## References

The product fan is described in §1.4 of W. Fulton, *Introduction to Toric Varieties*, and §3.1 of
D. Cox, J. Little and H. Schenck, *Toric Varieties*.
-/

public section

open CategoryTheory Limits

universe u v

namespace TauCeti.Toric.FanCat

variable (X Y : FanCat.{u, v})

/-- The product fan of two bundled fans, with its two projections, as a binary fan. -/
@[expose] def prodFan : BinaryFan X Y :=
  BinaryFan.mk (P := of (X.fan.prod Y.fan)) (ofHom (FanHom.fst X.fan Y.fan))
    (ofHom (FanHom.snd X.fan Y.fan))

/-- The first projection of `prodFan` is the first projection of the product fan. -/
@[simp]
theorem prodFan_fst_hom : (prodFan X Y).fst.hom = FanHom.fst X.fan Y.fan :=
  hom_ofHom _

/-- The second projection of `prodFan` is the second projection of the product fan. -/
@[simp]
theorem prodFan_snd_hom : (prodFan X Y).snd.hom = FanHom.snd X.fan Y.fan :=
  hom_ofHom _

/-- The product fan is a categorical product: fan morphisms into its factors pair uniquely to a
fan morphism into it. -/
def isLimitProdFan : IsLimit (prodFan X Y) :=
  BinaryFan.isLimitMk (W := of (X.fan.prod Y.fan)) (fun s ↦ ofHom (s.fst.hom.prod s.snd.hom))
    (fun s ↦ hom_ext <| by rw [hom_comp, hom_ofHom, hom_ofHom, FanHom.fst_comp_prod])
    (fun s ↦ hom_ext <| by rw [hom_comp, hom_ofHom, hom_ofHom, FanHom.snd_comp_prod])
    fun s m hf hg ↦ hom_ext <| by
      rw [hom_ofHom, ← hf, ← hg, hom_comp, hom_comp, hom_ofHom, hom_ofHom]
      exact (FanHom.prod_unique m.hom).symm

/-- The morphism into the product fan induced by a binary fan pairs its two projections. -/
@[simp]
theorem isLimitProdFan_lift_hom (s : BinaryFan X Y) :
    ((isLimitProdFan X Y).lift s).hom = s.fst.hom.prod s.snd.hom :=
  hom_ofHom _

instance : HasBinaryProducts FanCat.{u, v} :=
  have {X Y : FanCat.{u, v}} : HasLimit (pair X Y) := ⟨⟨⟨_, isLimitProdFan X Y⟩⟩⟩
  hasBinaryProducts_of_hasLimit_pair _

/-- The categorical product of two bundled fans is the bundled product fan. -/
noncomputable def prodIso : X ⨯ Y ≅ of (X.fan.prod Y.fan) :=
  limit.isoLimitCone ⟨_, isLimitProdFan X Y⟩

/-- The isomorphism `prodIso` takes the categorical first projection to the fan projection. -/
@[reassoc (attr := simp)]
theorem prodIso_hom_fst :
    (prodIso X Y).hom ≫ ofHom (FanHom.fst X.fan Y.fan) = Limits.prod.fst :=
  limit.isoLimitCone_hom_π ⟨_, isLimitProdFan X Y⟩ ⟨.left⟩

/-- The isomorphism `prodIso` takes the categorical second projection to the fan projection. -/
@[reassoc (attr := simp)]
theorem prodIso_hom_snd :
    (prodIso X Y).hom ≫ ofHom (FanHom.snd X.fan Y.fan) = Limits.prod.snd :=
  limit.isoLimitCone_hom_π ⟨_, isLimitProdFan X Y⟩ ⟨.right⟩

/-- The inverse of `prodIso` followed by the first categorical projection is the fan projection. -/
@[reassoc (attr := simp)]
theorem prodIso_inv_fst :
    (prodIso X Y).inv ≫ Limits.prod.fst = ofHom (FanHom.fst X.fan Y.fan) :=
  limit.isoLimitCone_inv_π ⟨_, isLimitProdFan X Y⟩ ⟨.left⟩

/-- The inverse of `prodIso` followed by the second categorical projection is the fan
projection. -/
@[reassoc (attr := simp)]
theorem prodIso_inv_snd :
    (prodIso X Y).inv ≫ Limits.prod.snd = ofHom (FanHom.snd X.fan Y.fan) :=
  limit.isoLimitCone_inv_π ⟨_, isLimitProdFan X Y⟩ ⟨.right⟩

/-- Under `prodIso`, the categorical pairing of two morphisms is the pairing of fan morphisms. -/
@[reassoc (attr := simp)]
theorem lift_prodIso_hom {W : FanCat.{u, v}} (f : W ⟶ X) (g : W ⟶ Y) :
    prod.lift f g ≫ (prodIso X Y).hom = ofHom (f.hom.prod g.hom) :=
  BinaryFan.IsLimit.hom_ext (isLimitProdFan X Y)
    (by simp [prodFan, ← ofHom_comp]) (by simp [prodFan, ← ofHom_comp])

/-- Under `prodIso`, the categorical product of two morphisms is the product of fan morphisms. -/
@[reassoc (attr := simp)]
theorem prodMap_prodIso_hom {X' Y' : FanCat.{u, v}} (f : X ⟶ X') (g : Y ⟶ Y') :
    prod.map f g ≫ (prodIso X' Y').hom = (prodIso X Y).hom ≫ ofHom (f.hom.prodMap g.hom) := by
  have h₁ : ofHom (X := of (X.fan.prod Y.fan)) (Y := of (X'.fan.prod Y'.fan))
      (f.hom.prodMap g.hom) ≫ ofHom (FanHom.fst X'.fan Y'.fan) =
      ofHom (X := of (X.fan.prod Y.fan)) (FanHom.fst X.fan Y.fan) ≫ f := by
    rw [← ofHom_comp, FanHom.fst_comp_prodMap, ofHom_comp, ofHom_hom]
  have h₂ : ofHom (X := of (X.fan.prod Y.fan)) (Y := of (X'.fan.prod Y'.fan))
      (f.hom.prodMap g.hom) ≫ ofHom (FanHom.snd X'.fan Y'.fan) =
      ofHom (X := of (X.fan.prod Y.fan)) (FanHom.snd X.fan Y.fan) ≫ g := by
    rw [← ofHom_comp, FanHom.snd_comp_prodMap, ofHom_comp, ofHom_hom]
  exact BinaryFan.IsLimit.hom_ext (isLimitProdFan X' Y') (by simp [prodFan, h₁])
    (by simp [prodFan, h₂])

end TauCeti.Toric.FanCat
