/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Action
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Orbit
import TauCeti.Algebra.GroupAction.DiagonalOrbits

/-!
# Orbit sheaves and coset sheaves

Let `G` be a sheaf of groups on a site and `i : K ⟶ G` a morphism of sheaves of groups. The coset
sheaf `G/K` is a sheaf of sets with a left action of `G`. For every sheaf of sets `X` with an action
of `G`, the orbit sheaf `K\X` is the orbit sheaf `G\(X × G/K)` of the diagonal action: the class of
`x` corresponds to the class of `(x, K)`, and the class of `(x, gK)` to the class of `g⁻¹ • x`. On
sections this is the bijection `TauCeti.MulAction.orbitRelQuotientEquivProdQuotient`.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.prod X Y`: the product `X × Y` with the diagonal action.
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

/-- The product of two sheaves of sets with an action of `G`, with the diagonal action.

The body is exposed because the sections of the product are, by definition, the pairs of sections;
use `prod_smul` rather than unfolding the action. -/
@[expose] def prod (X Y : MulActionSheaf G) : MulActionSheaf G where
  sheaf := X.sheaf ⊗ Y.sheaf
  mulAction U := inferInstanceAs (MulAction (G.obj.obj U) (X.sheaf.obj.obj U × Y.sheaf.obj.obj U))
  map_smul _ _ f g x := Prod.ext (X.map_smul f g x.1) (Y.map_smul f g x.2)

/-- The underlying sheaf of the product is the product of the underlying sheaves. -/
@[simp]
theorem prod_sheaf (X Y : MulActionSheaf G) : (X.prod Y).sheaf = X.sheaf ⊗ Y.sheaf :=
  (rfl)

/-- The group acts diagonally on the product. -/
theorem prod_smul (X Y : MulActionSheaf G) {U : Cᵒᵖ} (g : G.obj.obj U)
    (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U) :
    HSMul.hSMul (β := (X.prod Y).sheaf.obj.obj U) g (x, y) = (g • x, g • y) :=
  (rfl)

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
theorem cosetMk_mul (i : K ⟶ G) {U : Cᵒᵖ} (g : G.obj.obj U) (k : K.obj.obj U) :
    cosetMk i (g * i.hom.app U k) = cosetMk i g :=
  cosetSheaf.π_app_mul_of_mem J i.hom g ⟨k, rfl⟩

/-- Two maps from `X × G/K` to a sheaf of sets are equal if they agree on the pairs `(x, gK)`. -/
theorem prod_coset_hom_ext {X : MulActionSheaf G} {i : K ⟶ G} {Y : Sheaf J (Type w)}
    {f f' : (X.prod (coset i)).sheaf ⟶ Y}
    (h : ∀ (U : Cᵒᵖ) (x : X.sheaf.obj.obj U) (g : G.obj.obj U),
      f.hom.app U (x, cosetMk i g) = f'.hom.app U (x, cosetMk i g)) : f = f' :=
  ObjectProperty.hom_ext _ (cosetSheaf.tensor_hom_ext J i.hom h)

variable (X : MulActionSheaf G) (i : K ⟶ G)

/-- The map from the orbits of the sections over `U` to the sections of the orbit sheaf. -/
private def ofOrbit (U : Cᵒᵖ) :
    MulAction.orbitRel.Quotient (i.hom.app U).hom.range (X.sheaf.obj.obj U) →
      (X.orbitSheaf i).obj.obj U :=
  _root_.Quotient.lift (orbitSheafMk i) (by
    rintro _ x ⟨⟨_, k, rfl⟩, rfl⟩
    exact orbitSheafMk_smul k x)

/-- The value `[g⁻¹ • x]` in the orbit sheaf, which depends only on the coset `gK`. -/
private def ofCosetFun (U : Cᵒᵖ) (x : X.sheaf.obj.obj U)
    (c : G.obj.obj U ⧸ (i.hom.app U).hom.range) : (X.orbitSheaf i).obj.obj U :=
  ofOrbit X i U
    ((TauCeti.MulAction.orbitRelQuotientEquivProdQuotient _ _).symm (Quotient.mk'' (x, c)))

omit [(J.W (A := Type w)).IsMonoidal] in
private theorem ofCosetFun_mk (U : Cᵒᵖ) (x : X.sheaf.obj.obj U) (g : G.obj.obj U) :
    ofCosetFun X i U x (QuotientGroup.mk g) = orbitSheafMk i (g⁻¹ • x) :=
  congrArg (ofOrbit X i U)
    (TauCeti.MulAction.orbitRelQuotientEquivProdQuotient_symm_mk (i.hom.app U).hom.range x g)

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
    (ofProdCoset X i).hom.app U (x, cosetMk i g) = orbitSheafMk i (g⁻¹ • x) := by
  have h : X.sheaf.obj ◁ toSheafify J (cosetPresheaf.{w} i.hom) ≫ (ofProdCoset X i).hom =
      ofCosetPresheaf X i :=
    ((cosetSheaf.W_whiskerLeft_toSheafify J i.hom X.sheaf.obj).homEquiv _
      (X.orbitSheaf i).property).apply_symm_apply _
  rw [cosetMk_def, cosetSheaf.π_app_up, ← ofCosetPresheaf_app_mk]
  exact congrArg (fun t ↦ t.app U (x, cosetPresheaf.mk i.hom U g)) h

private theorem ofProdCoset_smul (U : Cᵒᵖ) (g : G.obj.obj U)
    (a : (X.prod (coset i)).sheaf.obj.obj U) :
    (ofProdCoset X i).hom.app U (g • a) = (ofProdCoset X i).hom.app U a := by
  -- The pair `(x, z)` as a section of the product.
  let pair (V : Cᵒᵖ) (x : X.sheaf.obj.obj V) (z : (coset i).sheaf.obj.obj V) :
      (X.prod (coset i)).sheaf.obj.obj V := (x, z)
  exact cosetSheaf.eq_of_natural J i.hom ((G.obj ⋙ forget GrpCat.{w}) ⊗ X.sheaf.obj)
    (X.orbitSheaf i)
    (fun V p z ↦ (ofProdCoset X i).hom.app V
      (HSMul.hSMul (α := G.obj.obj V) p.1 (pair V p.2 z)))
    (fun V p z ↦ (ofProdCoset X i).hom.app V (pair V p.2 z))
    (fun V _ f p z ↦ (NatTrans.naturality_apply (ofProdCoset X i).hom f _).symm.trans
      (congrArg _ ((X.prod (coset i)).map_smul f p.1 (pair V p.2 z))))
    (fun V _ f p z ↦ (NatTrans.naturality_apply (ofProdCoset X i).hom f (pair V p.2 z)).symm)
    (fun V p h ↦ (congrArg _ ((prod_smul X (coset i) (U := V) p.1 p.2 (cosetMk i h)).trans
        (congrArg (pair V _) (smul_cosetMk i (U := V) p.1 h)))).trans
      ((ofProdCoset_cosetMk X i _ _).trans (Eq.trans (by rw [mul_inv_rev, mul_smul, inv_smul_smul])
        (ofProdCoset_cosetMk X i p.2 h).symm)))
    (g, a.1) a.2

/-- The map `X ⟶ G\(X × G/K)`, `x ↦ [(x, K)]`. -/
private def toProdCoset : X.sheaf ⟶ (X.prod (coset i)).orbitSheaf (𝟙 G) :=
  ObjectProperty.homMk
    { app U := ↾fun x ↦ orbitSheafMk (X := X.prod (coset i)) (𝟙 G) (x, cosetMk i 1)
      naturality U V f := by
        ext x
        have hb : (coset i).sheaf.obj.map f (cosetMk i 1) = cosetMk i 1 := by
          rw [coset_map_cosetMk, map_one]
        refine Eq.trans ?_ (orbitSheaf_map_orbitSheafMk (X := X.prod (coset i)) f _).symm
        exact congrArg (fun c ↦ orbitSheafMk (X := X.prod (coset i)) (𝟙 G) (X.sheaf.obj.map f x, c))
          hb.symm }

/-- The class of `(g⁻¹ • x, K)` in `G\(X × G/K)` is the class of `(x, gK)`. -/
private theorem toProdCoset_inv_smul {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (g : G.obj.obj U) :
    (toProdCoset X i).hom.app U (g⁻¹ • x) =
      orbitSheafMk (X := X.prod (coset i)) (𝟙 G) (x, cosetMk i g) := by
  refine (orbitSheafMk_smul (X := X.prod (coset i)) (i := 𝟙 G) g _).symm.trans (congrArg _ ?_)
  exact (prod_smul X (coset i) g _ _).trans (by rw [smul_inv_smul, smul_cosetMk, mul_one])

private theorem toProdCoset_smul (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U) :
    (toProdCoset X i).hom.app U (i.hom.app U k • x) = (toProdCoset X i).hom.app U x := by
  have h := toProdCoset_inv_smul X i x (i.hom.app U k)⁻¹
  rw [inv_inv, ← map_inv, ← one_mul (i.hom.app U k⁻¹), cosetMk_mul] at h
  exact h

/-- **Orbits of `K` as diagonal orbits.** The orbit sheaf `K\X` is the orbit sheaf `G\(X × G/K)` of
the diagonal action of `G`. -/
def orbitSheafIsoProdCoset : X.orbitSheaf i ≅ (X.prod (coset i)).orbitSheaf (𝟙 G) where
  hom := orbitSheafDesc (toProdCoset X i) (toProdCoset_smul X i)
  inv := orbitSheafDesc (ofProdCoset X i) (ofProdCoset_smul X i)
  hom_inv_id := orbitSheaf_hom_ext fun U x ↦ by
    have h : (toProdCoset X i ≫ orbitSheafDesc (ofProdCoset X i) (ofProdCoset_smul X i)).hom.app U
        x = orbitSheafMk i x :=
      (orbitSheafDesc_hom_app_orbitSheafMk _ (ofProdCoset_smul X i) _).trans
        ((ofProdCoset_cosetMk X i x 1).trans (by rw [inv_one, one_smul]))
    exact (congrArg _ (orbitSheafDesc_hom_app_orbitSheafMk _ (toProdCoset_smul X i) x)).trans h
  inv_hom_id := by
    have h : ofProdCoset X i ≫ orbitSheafDesc (toProdCoset X i) (toProdCoset_smul X i) =
        (X.prod (coset i)).toOrbitSheaf (𝟙 G) :=
      prod_coset_hom_ext fun U x g ↦
        (congrArg _ (ofProdCoset_cosetMk X i x g)).trans
          ((orbitSheafDesc_hom_app_orbitSheafMk _ (toProdCoset_smul X i) _).trans
            ((toProdCoset_inv_smul X i x g).trans
              (toOrbitSheaf_hom_app (X := X.prod (coset i)) (𝟙 G) (x, cosetMk i g)).symm))
    exact orbitSheaf_hom_ext fun U a ↦
      (congrArg _ (orbitSheafDesc_hom_app_orbitSheafMk _ (ofProdCoset_smul X i) a)).trans
        ((congrArg (fun t ↦ t.hom.app U a) h).trans (toOrbitSheaf_hom_app (𝟙 G) a))

/-- The isomorphism `K\X ≅ G\(X × G/K)` sends the class of `x` to the class of `(x, K)`. -/
@[simp]
theorem orbitSheafIsoProdCoset_hom_hom_app_orbitSheafMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (X.orbitSheafIsoProdCoset i).hom.hom.app U (orbitSheafMk i x) =
      orbitSheafMk (X := X.prod (coset i)) (𝟙 G) (x, cosetMk i 1) :=
  orbitSheafDesc_hom_app_orbitSheafMk _ _ x

/-- The inverse of `K\X ≅ G\(X × G/K)` sends the class of `(x, gK)` to the class of `g⁻¹ • x`. -/
@[simp]
theorem orbitSheafIsoProdCoset_inv_hom_app_orbitSheafMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U)
    (g : G.obj.obj U) :
    (X.orbitSheafIsoProdCoset i).inv.hom.app U
        (orbitSheafMk (X := X.prod (coset i)) (𝟙 G) (x, cosetMk i g)) = orbitSheafMk i (g⁻¹ • x) :=
  (orbitSheafDesc_hom_app_orbitSheafMk _ _ _).trans (ofProdCoset_cosetMk X i x g)

end CategoryTheory.Sheaf.MulActionSheaf
