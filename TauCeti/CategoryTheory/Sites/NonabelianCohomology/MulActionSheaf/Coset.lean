/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CosetSheaf.Action
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Orbit
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Prod
import TauCeti.Algebra.GroupAction.DiagonalOrbits

/-!
# Orbit sheaves and coset sheaves

Let `G` be a sheaf of groups on a site and `i : K ⟶ G` a morphism of sheaves of groups. The coset
sheaf `G/K` is a sheaf of sets with a left action of `G`. For every sheaf of sets `X` with an action
of `G`, the orbit sheaf `K\X` is the orbit sheaf `G\(X × G/K)` of the diagonal action: the class of
`x` corresponds to the class of `(x, K)`, and the class of `(x, gK)` to the class of `g⁻¹ • x`. On
the presheaves of orbits of sections, before sheafification, this is the bijection
`TauCeti.MulAction.orbitRelQuotientEquivProdQuotient` between `K(U)\X(U)` and
`G(U)\(X(U) × G(U)/K(U))`.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.coset i`: the coset sheaf `G/K` with its left action of `G`.
* `CategoryTheory.Sheaf.MulActionSheaf.cosetMk i g`: the class `gK`.
* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheafIsoProdCoset X i`: the isomorphism
  `K\X ≅ G\(X × G/K)`.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf.MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{w}}

variable [HasWeakSheafify J (Type w)] [(J.W (A := Type w)).IsMonoidal]

/-- The coset sheaf `G/K` with the left action of `G`.

The body is exposed because the sections of `coset i` are, by definition, those of `cosetSheaf`; use
`cosetMk`, `smul_cosetMk` and `coset_map_cosetMk` rather than unfolding it. -/
@[expose] def coset (i : K ⟶ G) : MulActionSheaf G where
  sheaf := cosetSheaf.{w} J i.hom
  mulAction U := cosetSheaf.instMulAction J i.hom U
  map_smul _ _ f g x := cosetSheaf.map_smul J i.hom f g x

/-- The underlying sheaf of `coset i` is the coset sheaf. -/
@[simp]
theorem coset_sheaf (i : K ⟶ G) : (coset i).sheaf = cosetSheaf.{w} J i.hom :=
  (rfl)

/-- The class `gK` in the coset sheaf of a section `g` of `G`. -/
def cosetMk (i : K ⟶ G) {U : Cᵒᵖ} (g : G.obj.obj U) : (coset i).sheaf.obj.obj U :=
  (cosetSheaf.π J i.hom).app U (ULift.up g)

/-- The class `gK` is the image of `g` under the projection to the coset sheaf. -/
theorem cosetMk_def (i : K ⟶ G) {U : Cᵒᵖ} (g : G.obj.obj U) :
    cosetMk i g = (cosetSheaf.π J i.hom).app U (ULift.up g) :=
  (rfl)

/-- The action on cosets: `g • hK = ghK`. -/
@[simp]
theorem smul_cosetMk (i : K ⟶ G) {U : Cᵒᵖ} (g h : G.obj.obj U) :
    g • cosetMk i h = cosetMk i (g * h) :=
  cosetSheaf.smul_π_app J i.hom U g h

/-- Restriction of the class `gK` is the class of the restriction of `g`. -/
@[simp]
theorem coset_map_cosetMk (i : K ⟶ G) {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj.obj U) :
    (coset i).sheaf.obj.map f (cosetMk i g) = cosetMk i (G.obj.map f g) :=
  cosetSheaf.map_π_app J i.hom f g

/-- Right multiplication by a section of `K` does not change the class `gK`. -/
@[simp]
theorem cosetMk_mul_hom_app (i : K ⟶ G) {U : Cᵒᵖ} (g : G.obj.obj U) (k : K.obj.obj U) :
    cosetMk i (g * i.hom.app U k) = cosetMk i g :=
  cosetSheaf.π_app_mul_of_mem J i.hom g ⟨k, rfl⟩

/-- Two maps from `X × G/K` to a sheaf of sets are equal if they agree on the pairs `(x, gK)`. -/
theorem prod_coset_hom_ext {X : MulActionSheaf G} {i : K ⟶ G} {Y : Sheaf J (Type w)}
    {f f' : (X.prod (coset i)).sheaf ⟶ Y}
    (h : ∀ (U : Cᵒᵖ) (x : X.sheaf.obj.obj U) (g : G.obj.obj U),
      f.hom.app U (prodMk x (cosetMk i g)) = f'.hom.app U (prodMk x (cosetMk i g))) : f = f' :=
  ObjectProperty.hom_ext _ (cosetSheaf.tensor_hom_ext J i.hom h)

variable (X : MulActionSheaf G) (i : K ⟶ G)

/-- The value `[g⁻¹ • x]` in the orbit sheaf, which depends only on the coset `gK`. -/
private def ofCosetFun (U : Cᵒᵖ) (x : X.sheaf.obj.obj U)
    (c : G.obj.obj U ⧸ (i.hom.app U).hom.range) : (X.orbitSheaf i).obj.obj U :=
  X.orbitSheafOfOrbit i U
    ((TauCeti.MulAction.orbitRelQuotientEquivProdQuotient _ _).symm (Quotient.mk'' (x, c)))

omit [(J.W (A := Type w)).IsMonoidal] in
private theorem ofCosetFun_mk (U : Cᵒᵖ) (x : X.sheaf.obj.obj U) (g : G.obj.obj U) :
    ofCosetFun X i U x (QuotientGroup.mk g) = orbitSheafMk i (g⁻¹ • x) :=
  (congrArg (X.orbitSheafOfOrbit i U)
    (TauCeti.MulAction.orbitRelQuotientEquivProdQuotient_symm_mk (i.hom.app U).hom.range x g)).trans
    (orbitSheafOfOrbit_mk (g⁻¹ • x))

/-- The map `X × (cosets) ⟶ K\X`, `(x, gK) ↦ [g⁻¹ • x]`. -/
private def ofCosetPresheaf :
    X.sheaf.obj ⊗ cosetPresheaf.{w} i.hom ⟶ (X.orbitSheaf i).obj where
  app U := ↾fun a ↦ ofCosetFun X i U a.1 (cosetPresheaf.objEquiv i.hom U a.2)
  naturality U V f := by
    ext ⟨x, q⟩
    induction q using cosetPresheaf.induction_on i.hom with
    | h g =>
      -- Both sides are evaluated at the pair `(x, gK)`: this unfolds the restriction map of the
      -- product presheaf and the composition of maps of types, which are definitional.
      change ofCosetFun X i V (X.sheaf.obj.map f x) (cosetPresheaf.objEquiv i.hom V
          ((cosetPresheaf.{w} i.hom).map f (cosetPresheaf.mk i.hom U g))) =
        (X.orbitSheaf i).obj.map f
          (ofCosetFun X i U x (cosetPresheaf.objEquiv i.hom U (cosetPresheaf.mk i.hom U g)))
      rw [cosetPresheaf.map_mk, cosetPresheaf.objEquiv_mk, cosetPresheaf.objEquiv_mk,
        ofCosetFun_mk, ofCosetFun_mk, orbitSheaf_map_orbitSheafMk, X.map_smul, map_inv]

omit [(J.W (A := Type w)).IsMonoidal] in
private theorem ofCosetPresheaf_app_mk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (g : G.obj.obj U) :
    (ofCosetPresheaf X i).app U (x, cosetPresheaf.mk i.hom U g) = orbitSheafMk i (g⁻¹ • x) :=
  (congrArg (ofCosetFun X i U x) (cosetPresheaf.objEquiv_mk i.hom U g)).trans
    (ofCosetFun_mk X i U x g)

/-- The map `X × G/K ⟶ K\X`, `(x, gK) ↦ [g⁻¹ • x]`. -/
private def ofProdCoset : (X.prod (coset i)).sheaf ⟶ X.orbitSheaf i :=
  ObjectProperty.homMk (((cosetSheaf.W_whiskerLeft_toSheafify J i.hom X.sheaf.obj).homEquiv _
    (X.orbitSheaf i).property).symm (ofCosetPresheaf X i))

private theorem ofProdCoset_cosetMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (g : G.obj.obj U) :
    (ofProdCoset X i).hom.app U (prodMk x (cosetMk i g)) = orbitSheafMk i (g⁻¹ • x) := by
  have h : X.sheaf.obj ◁ toSheafify J (cosetPresheaf.{w} i.hom) ≫ (ofProdCoset X i).hom =
      ofCosetPresheaf X i :=
    ((cosetSheaf.W_whiskerLeft_toSheafify J i.hom X.sheaf.obj).homEquiv _
      (X.orbitSheaf i).property).apply_symm_apply _
  rw [cosetMk_def, cosetSheaf.π_app_up, ← ofCosetPresheaf_app_mk]
  exact congrArg (fun t ↦ t.app U (x, cosetPresheaf.mk i.hom U g)) h

private theorem ofProdCoset_smul (U : Cᵒᵖ) (g : G.obj.obj U)
    (a : (X.prod (coset i)).sheaf.obj.obj U) :
    (ofProdCoset X i).hom.app U (g • a) = (ofProdCoset X i).hom.app U a := by
  refine cosetSheaf.eq_of_natural J i.hom ((G.obj ⋙ forget GrpCat.{w}) ⊗ X.sheaf.obj)
    (X.orbitSheaf i)
    (fun V p z ↦ (ofProdCoset X i).hom.app V
      (HSMul.hSMul (α := G.obj.obj V) p.1 (prodMk (X := X) (Y := coset i) p.2 z)))
    (fun V p z ↦ (ofProdCoset X i).hom.app V (prodMk (X := X) (Y := coset i) p.2 z))
    (fun V _ f p z ↦ (NatTrans.naturality_apply (ofProdCoset X i).hom f _).symm.trans
      (congrArg _ ((X.prod (coset i)).map_smul f p.1 (prodMk (X := X) (Y := coset i) p.2 z))))
    (fun V _ f p z ↦ (NatTrans.naturality_apply (ofProdCoset X i).hom f
      (prodMk (X := X) (Y := coset i) p.2 z)).symm)
    ?_ (g, a.1) a.2
  rintro V ⟨k, x⟩ h
  -- Evaluate the two families above at `(k, x)` and the coset `hK`.
  change (ofProdCoset X i).hom.app V (HSMul.hSMul (α := G.obj.obj V) k (prodMk x (cosetMk i h))) =
    (ofProdCoset X i).hom.app V (prodMk x (cosetMk i h))
  rw [prod_smul, smul_cosetMk, ofProdCoset_cosetMk, ofProdCoset_cosetMk, mul_inv_rev, mul_smul,
    inv_smul_smul]

/-- The map `X ⟶ G\(X × G/K)`, `x ↦ [(x, K)]`. -/
private def toProdCoset : X.sheaf ⟶ (X.prod (coset i)).orbitSheaf (𝟙 G) :=
  ObjectProperty.homMk
    { app U := ↾fun x ↦ orbitSheafMk (𝟙 G) (prodMk x (cosetMk i 1))
      naturality U V f := by
        ext x
        -- Evaluate the two composites at `x`.
        change orbitSheafMk (𝟙 G) (prodMk (X.sheaf.obj.map f x) (cosetMk i 1)) =
          ((X.prod (coset i)).orbitSheaf (𝟙 G)).obj.map f
            (orbitSheafMk (𝟙 G) (prodMk x (cosetMk i 1)))
        rw [orbitSheaf_map_orbitSheafMk, prod_map_prodMk, coset_map_cosetMk, map_one] }

private theorem toProdCoset_hom_app {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (toProdCoset X i).hom.app U x = orbitSheafMk (𝟙 G) (prodMk x (cosetMk i 1)) :=
  rfl

/-- The class of `(g⁻¹ • x, K)` in `G\(X × G/K)` is the class of `(x, gK)`. -/
private theorem toProdCoset_inv_smul {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (g : G.obj.obj U) :
    (toProdCoset X i).hom.app U (g⁻¹ • x) = orbitSheafMk (𝟙 G) (prodMk x (cosetMk i g)) := by
  rw [toProdCoset_hom_app, ← orbitSheafMk_id_smul g, prod_smul, smul_inv_smul, smul_cosetMk,
    mul_one]

private theorem toProdCoset_smul (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U) :
    (toProdCoset X i).hom.app U (i.hom.app U k • x) = (toProdCoset X i).hom.app U x := by
  have h := toProdCoset_inv_smul X i x (i.hom.app U k)⁻¹
  rw [inv_inv, ← map_inv, ← one_mul (i.hom.app U k⁻¹), cosetMk_mul_hom_app] at h
  exact h

/-- **Orbits of `K` as diagonal orbits.** The orbit sheaf `K\X` is the orbit sheaf `G\(X × G/K)` of
the diagonal action of `G`. -/
def orbitSheafIsoProdCoset : X.orbitSheaf i ≅ (X.prod (coset i)).orbitSheaf (𝟙 G) where
  hom := orbitSheafDesc (toProdCoset X i) (toProdCoset_smul X i)
  inv := orbitSheafDesc (ofProdCoset X i) fun U g a ↦ by
    rw [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, GrpCat.id_apply,
      ofProdCoset_smul]
  hom_inv_id := orbitSheaf_hom_ext fun U x ↦ by
    -- Evaluate the composite at the class of `x`.
    change (orbitSheafDesc (ofProdCoset X i) _).hom.app U
      ((orbitSheafDesc (toProdCoset X i) _).hom.app U (orbitSheafMk i x)) = orbitSheafMk i x
    rw [orbitSheafDesc_hom_app_orbitSheafMk, toProdCoset_hom_app,
      orbitSheafDesc_hom_app_orbitSheafMk, ofProdCoset_cosetMk, inv_one, one_smul]
  inv_hom_id := by
    have h : ofProdCoset X i ≫ orbitSheafDesc (toProdCoset X i) (toProdCoset_smul X i) =
        (X.prod (coset i)).toOrbitSheaf (𝟙 G) :=
      prod_coset_hom_ext fun U x g ↦ by
        -- Evaluate the composite at `(x, gK)`.
        change (orbitSheafDesc (toProdCoset X i) _).hom.app U
          ((ofProdCoset X i).hom.app U (prodMk x (cosetMk i g))) = _
        rw [ofProdCoset_cosetMk, orbitSheafDesc_hom_app_orbitSheafMk, toProdCoset_inv_smul,
          toOrbitSheaf_hom_app]
    refine orbitSheaf_hom_ext fun U a ↦ ?_
    -- Evaluate the composite at the class of `a`.
    change (orbitSheafDesc (toProdCoset X i) _).hom.app U
      ((orbitSheafDesc (ofProdCoset X i) _).hom.app U (orbitSheafMk (𝟙 G) a)) =
        orbitSheafMk (𝟙 G) a
    rw [orbitSheafDesc_hom_app_orbitSheafMk, ← toOrbitSheaf_hom_app, ← h]
    rfl

/-- The isomorphism `K\X ≅ G\(X × G/K)` sends the class of `x` to the class of `(x, K)`. -/
@[simp]
theorem orbitSheafIsoProdCoset_hom_hom_app_orbitSheafMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (X.orbitSheafIsoProdCoset i).hom.hom.app U (orbitSheafMk i x) =
      orbitSheafMk (𝟙 G) (prodMk x (cosetMk i 1)) :=
  orbitSheafDesc_hom_app_orbitSheafMk _ _ x

/-- The inverse of `K\X ≅ G\(X × G/K)` sends the class of `(x, gK)` to the class of `g⁻¹ • x`. -/
@[simp]
theorem orbitSheafIsoProdCoset_inv_hom_app_orbitSheafMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U)
    (g : G.obj.obj U) :
    (X.orbitSheafIsoProdCoset i).inv.hom.app U
        (orbitSheafMk (𝟙 G) (prodMk x (cosetMk i g))) = orbitSheafMk i (g⁻¹ • x) :=
  (orbitSheafDesc_hom_app_orbitSheafMk _ _ _).trans (ofProdCoset_cosetMk X i x g)

end CategoryTheory.Sheaf.MulActionSheaf
