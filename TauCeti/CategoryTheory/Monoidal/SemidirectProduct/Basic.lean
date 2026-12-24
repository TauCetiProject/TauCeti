/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.Algebra.Category.Grp.SemidirectProduct

/-!
# Semidirect products of internal groups

Let `G` and `N` be group objects in a cartesian monoidal category. An internal left action of
`G` on `N` is a morphism `G ⊗ N ⟶ N` whose action on generalized points is unital,
multiplicative in `G`, and by group automorphisms of `N`. This file packages those three laws and
constructs the internal semidirect product `N ⋊ G` on the product object `N ⊗ G`.

The construction is characterized on every generalized-point group. The points of the internal
semidirect product are naturally the ordinary `SemidirectProduct` of the point groups. This gives
the group-object laws without choosing elements of the ambient category and exposes the familiar
component formulas to downstream constructions.

For two normal closed subgroup schemes, conjugation supplies the action below; multiplication from
their semidirect product is then a group-scheme morphism whose image is their product.

## Main declarations

* `TauCeti.GrpObj.Action`: an internal action by group automorphisms.
* `TauCeti.GrpObj.Action.toMulAutHom`: the induced action on generalized points.
* `TauCeti.GrpObj.Action.semidirectProduct`: the internal semidirect-product group object.
* `TauCeti.GrpObj.Action.pointMulEquiv`: its generalized points are an ordinary
  semidirect product.
* `TauCeti.GrpObj.Action.map`: the homomorphism of semidirect products induced by homomorphisms of
  the factors that intertwine the actions, with its functor laws `TauCeti.GrpObj.Action.map_id` and
  `TauCeti.GrpObj.Action.map_comp_map`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§15--16.
* J. S. Milne, *Algebraic Groups* (2017), §6.a.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.GrpObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G N : C} [GrpObj G] [GrpObj N]

/-- An action of the internal group `G` on the internal group `N`.

The morphism `hom : G ⊗ N ⟶ N` is required to induce a left group action on generalized
points, and each element of `G(X)` must act multiplicatively on `N(X)`. The latter condition makes
the action one by group automorphisms; its inverse is the action of the inverse generalized point.
-/
@[ext]
structure Action (G N : C) [GrpObj G] [GrpObj N] where
  /-- The action morphism `G ⊗ N ⟶ N`. -/
  hom : G ⊗ N ⟶ N
  /-- The identity generalized point acts trivially. -/
  one_act (X : C) (n : X ⟶ N) : lift (1 : X ⟶ G) n ≫ hom = n := by cat_disch
  /-- Multiplication of generalized points acts by composition, in left-action order. -/
  mul_act (X : C) (g h : X ⟶ G) (n : X ⟶ N) :
    lift (g * h) n ≫ hom = lift g (lift h n ≫ hom) ≫ hom := by cat_disch
  /-- Every generalized point acts multiplicatively on the point group of `N`. -/
  act_mul (X : C) (g : X ⟶ G) (n m : X ⟶ N) :
    lift g (n * m) ≫ hom = (lift g n ≫ hom) * (lift g m ≫ hom) := by cat_disch

/-- Internal actions are determined by their action morphisms. -/
add_decl_doc Action.ext

/-- Two internal actions are equal exactly when their action morphisms are equal. -/
add_decl_doc Action.ext_iff

namespace Action

variable (A : Action G N)

/-- The action of a generalized point of `G` on a generalized point of `N`. -/
def act {X : C} (g : X ⟶ G) (n : X ⟶ N) : X ⟶ N :=
  lift g n ≫ A.hom

/-- The action on generalized points is induced by the action morphism. -/
theorem act_def {X : C} (g : X ⟶ G) (n : X ⟶ N) :
    A.act g n = lift g n ≫ A.hom :=
  (rfl)

@[simp]
theorem one_act_apply {X : C} (n : X ⟶ N) : A.act (1 : X ⟶ G) n = n :=
  A.one_act X n

@[simp]
theorem mul_act_apply {X : C} (g h : X ⟶ G) (n : X ⟶ N) :
    A.act (g * h) n = A.act g (A.act h n) :=
  A.mul_act X g h n

@[simp]
theorem act_mul_apply {X : C} (g : X ⟶ G) (n m : X ⟶ N) :
    A.act g (n * m) = A.act g n * A.act g m :=
  A.act_mul X g n m

/-- Internal actions commute with precomposition of generalized points. -/
@[reassoc]
theorem comp_act {X Y : C} (f : X ⟶ Y) (g : Y ⟶ G) (n : Y ⟶ N) :
    f ≫ A.act g n = A.act (f ≫ g) (f ≫ n) := by
  rw [act, act, ← Category.assoc, comp_lift]

/-- A generalized point of `G` acts as an automorphism of the generalized-point group of `N`. -/
def toMulAut {X : C} (g : X ⟶ G) : MulAut (X ⟶ N) where
  toFun := A.act g
  invFun := A.act g⁻¹
  left_inv n := by
    rw [← A.mul_act_apply, inv_mul_cancel g, A.one_act_apply]
  right_inv n := by
    rw [← A.mul_act_apply, mul_inv_cancel g, A.one_act_apply]
  map_mul' := A.act_mul_apply g

@[simp]
theorem toMulAut_apply {X : C} (g : X ⟶ G) (n : X ⟶ N) :
    A.toMulAut g n = A.act g n :=
  by rfl

@[simp]
theorem act_one_apply {X : C} (g : X ⟶ G) : A.act g 1 = 1 := by
  simpa only [toMulAut_apply] using map_one (A.toMulAut g)

/-- The action homomorphism from generalized points of `G` to automorphisms of the generalized
points of `N`. -/
def toMulAutHom (X : C) : (X ⟶ G) →* MulAut (X ⟶ N) where
  toFun := A.toMulAut
  map_one' := MulEquiv.ext A.one_act_apply
  map_mul' g h := MulEquiv.ext (A.mul_act_apply g h)

@[simp]
theorem toMulAutHom_apply {X : C} (g : X ⟶ G) (n : X ⟶ N) :
    A.toMulAutHom X g n = A.act g n :=
  by rfl

/-- The actions on generalized points are compatible with precomposition, in the form required by
the semidirect product of the generalized-point presheaves. -/
private theorem yonedaGrpObj_map_toMulAutHom ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y) (g : unop X ⟶ G)
    (n : unop X ⟶ N) :
    (yonedaGrpObj N).map f (A.toMulAutHom (unop X) g n) =
      A.toMulAutHom (unop Y) ((yonedaGrpObj G).map f g) ((yonedaGrpObj N).map f n) :=
  A.comp_act f.unop g n

/-- The presheaf of ordinary semidirect products induced by an internal group action. -/
private def pointSemidirectProduct : Cᵒᵖ ⥤ GrpCat.{v} :=
  GrpCat.semidirectProductFunctor (yonedaGrpObj N) (yonedaGrpObj G)
    (fun X ↦ A.toMulAutHom (unop X)) A.yonedaGrpObj_map_toMulAutHom

/-- A morphism `f` acts on the pointwise semidirect product by precomposition on both factors. -/
private theorem pointSemidirectProduct_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (unop X ⟶ N) ⋊[A.toMulAutHom (unop X)] (unop X ⟶ G)) :
    A.pointSemidirectProduct.map f x = ⟨f.unop ≫ x.left, f.unop ≫ x.right⟩ :=
  GrpCat.semidirectProductFunctor_map_apply (yonedaGrpObj N) (yonedaGrpObj G) _
    A.yonedaGrpObj_map_toMulAutHom f x

/-- The pointwise semidirect-product presheaf is represented by the product object `N ⊗ G`. -/
private def pointSemidirectProductRepresentableBy :
    (A.pointSemidirectProduct ⋙ forget GrpCat).RepresentableBy (N ⊗ G) where
  homEquiv {X} :=
    { toFun := fun f ↦ ⟨f ≫ fst N G, f ≫ snd N G⟩
      invFun := fun f ↦ lift f.left f.right
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ SemidirectProduct.ext (lift_fst _ _) (lift_snd _ _) }
  homEquiv_comp f g := by
    -- The forgetful/Yoneda coercions hide the pair; expose it to use the map law.
    change (⟨(f ≫ g) ≫ fst N G, (f ≫ g) ≫ snd N G⟩ :
      (_ ⟶ N) ⋊[A.toMulAutHom _] (_ ⟶ G)) =
        (A.pointSemidirectProduct.map f.op) ⟨g ≫ fst N G, g ≫ snd N G⟩
    exact (SemidirectProduct.ext (Category.assoc _ _ _) (Category.assoc _ _ _)).trans
      (A.pointSemidirectProduct_map_apply f.op _).symm

/-- The group-object structure on `N ⊗ G` representing the pointwise semidirect product. -/
@[instance_reducible]
noncomputable def semidirectProductGrpObj : GrpObj (N ⊗ G) :=
  GrpObj.ofRepresentableBy (N ⊗ G) A.pointSemidirectProduct
    A.pointSemidirectProductRepresentableBy

/-- The internal semidirect product associated to an internal action. Its underlying object is
the categorical product `N ⊗ G`. -/
noncomputable abbrev semidirectProduct : Grp C where
  X := N ⊗ G
  grp := A.semidirectProductGrpObj

/-- The Yoneda group of the internal semidirect product is the pointwise semidirect-product
presheaf. -/
private noncomputable def pointIso :
    (yonedaGrp (C := C)).obj A.semidirectProduct ≅ A.pointSemidirectProduct :=
  yonedaGrpObjIsoOfRepresentableBy (N ⊗ G) A.pointSemidirectProduct
    A.pointSemidirectProductRepresentableBy

/-- Generalized points of the internal semidirect product are naturally the ordinary semidirect
product of the generalized-point groups. -/
noncomputable def pointMulEquiv (X : C) :
    letI := A.semidirectProductGrpObj
    (X ⟶ N ⊗ G) ≃* ((X ⟶ N) ⋊[A.toMulAutHom X] (X ⟶ G)) := by
  letI := A.semidirectProductGrpObj
  exact (A.pointIso.app (op X)).groupIsoToMulEquiv

/-- The point equivalence is the representing bijection, which pairs the two projections. -/
private theorem pointMulEquiv_apply {X : C} (f : X ⟶ N ⊗ G) :
    letI := A.semidirectProductGrpObj
    A.pointMulEquiv X f = ⟨f ≫ fst N G, f ≫ snd N G⟩ :=
  -- `pointMulEquiv X` is the component at `X` of Mathlib's `yonedaGrpObjIsoOfRepresentableBy`,
  -- whose underlying map is `homEquiv` (`yonedaGrpObjIsoOfRepresentableBy_hom`). Its domain
  -- `yonedaGrp.obj A.semidirectProduct` agrees with `X ⟶ N ⊗ G` only definitionally, so neither
  -- `rw` nor `simp` can reach that component; this is the one place the reduction is used.
  (rfl)

@[simp]
theorem pointMulEquiv_left {X : C} (f : X ⟶ N ⊗ G) :
    letI := A.semidirectProductGrpObj
    (A.pointMulEquiv X f).left = f ≫ fst N G := by
  rw [pointMulEquiv_apply]

@[simp]
theorem pointMulEquiv_right {X : C} (f : X ⟶ N ⊗ G) :
    letI := A.semidirectProductGrpObj
    (A.pointMulEquiv X f).right = f ≫ snd N G := by
  rw [pointMulEquiv_apply]

@[simp]
theorem pointMulEquiv_symm_apply {X : C}
    (f : (X ⟶ N) ⋊[A.toMulAutHom X] (X ⟶ G)) :
    letI := A.semidirectProductGrpObj
    (A.pointMulEquiv X).symm f = lift f.left f.right := by
  let _ := A.semidirectProductGrpObj
  ext
  · rw [lift_fst, ← pointMulEquiv_left, MulEquiv.apply_symm_apply]
  · rw [lift_snd, ← pointMulEquiv_right, MulEquiv.apply_symm_apply]

/-- The first component of a product of generalized points of the internal semidirect product. -/
theorem mul_comp_fst {X : C} (x y : X ⟶ N ⊗ G) :
    letI := A.semidirectProductGrpObj
    (x * y) ≫ fst N G = (x ≫ fst N G) * A.act (x ≫ snd N G) (y ≫ fst N G) := by
  let _ := A.semidirectProductGrpObj
  have h := congrArg SemidirectProduct.left (map_mul (A.pointMulEquiv X) x y)
  simpa only [pointMulEquiv_left, pointMulEquiv_right, SemidirectProduct.mul_left,
    toMulAutHom_apply] using h

/-- The second component of a product of generalized points of the internal semidirect product. -/
theorem mul_comp_snd {X : C} (x y : X ⟶ N ⊗ G) :
    letI := A.semidirectProductGrpObj
    (x * y) ≫ snd N G = (x ≫ snd N G) * (y ≫ snd N G) := by
  let _ := A.semidirectProductGrpObj
  have h := congrArg SemidirectProduct.right (map_mul (A.pointMulEquiv X) x y)
  simpa only [pointMulEquiv_right, SemidirectProduct.mul_right] using h

/-- The natural inclusion of the normal factor into the pointwise semidirect product. -/
private def inlNatTrans : (yonedaGrp (C := C)).obj (Grp.mk N) ⟶
    A.pointSemidirectProduct :=
  GrpCat.semidirectProductInl (yonedaGrpObj N) (yonedaGrpObj G)
    (fun X ↦ A.toMulAutHom (unop X)) A.yonedaGrpObj_map_toMulAutHom

/-- The natural inclusion of the normal factor sends `n` to `(n, 1)`. -/
private theorem inlNatTrans_app_apply (X : Cᵒᵖ) (n : unop X ⟶ N) :
    A.inlNatTrans.app X n = SemidirectProduct.inl n :=
  GrpCat.semidirectProductInl_app_apply (yonedaGrpObj N) (yonedaGrpObj G) _
    A.yonedaGrpObj_map_toMulAutHom X n

/-- The natural inclusion of the acting factor into the pointwise semidirect product. -/
private def inrNatTrans : (yonedaGrp (C := C)).obj (Grp.mk G) ⟶
    A.pointSemidirectProduct :=
  GrpCat.semidirectProductInr (yonedaGrpObj N) (yonedaGrpObj G)
    (fun X ↦ A.toMulAutHom (unop X)) A.yonedaGrpObj_map_toMulAutHom

/-- The natural inclusion of the acting factor sends `g` to `(1, g)`. -/
private theorem inrNatTrans_app_apply (X : Cᵒᵖ) (g : unop X ⟶ G) :
    A.inrNatTrans.app X g = SemidirectProduct.inr g :=
  GrpCat.semidirectProductInr_app_apply (yonedaGrpObj N) (yonedaGrpObj G) _
    A.yonedaGrpObj_map_toMulAutHom X g

/-- The natural projection from the pointwise semidirect product to the acting factor. -/
private def rightHomNatTrans : A.pointSemidirectProduct ⟶
    (yonedaGrp (C := C)).obj (Grp.mk G) :=
  GrpCat.semidirectProductRightHom (yonedaGrpObj N) (yonedaGrpObj G)
    (fun X ↦ A.toMulAutHom (unop X)) A.yonedaGrpObj_map_toMulAutHom

/-- The natural projection to the acting factor sends `(n, g)` to `g`. -/
private theorem rightHomNatTrans_app_apply (X : Cᵒᵖ)
    (x : (unop X ⟶ N) ⋊[A.toMulAutHom (unop X)] (unop X ⟶ G)) :
    A.rightHomNatTrans.app X x = SemidirectProduct.rightHom x :=
  GrpCat.semidirectProductRightHom_app_apply (yonedaGrpObj N) (yonedaGrpObj G) _
    A.yonedaGrpObj_map_toMulAutHom X x

/-- The canonical inclusion `N ⟶ N ⋊ G` of internal groups. -/
noncomputable def inl : Grp.mk N ⟶ A.semidirectProduct :=
  yonedaGrpFullyFaithful.preimage (A.inlNatTrans ≫ A.pointIso.inv)

/-- The canonical inclusion `G ⟶ N ⋊ G` of internal groups. -/
noncomputable def inr : Grp.mk G ⟶ A.semidirectProduct :=
  yonedaGrpFullyFaithful.preimage (A.inrNatTrans ≫ A.pointIso.inv)

/-- The canonical projection `N ⋊ G ⟶ G` of internal groups. -/
noncomputable def rightHom : A.semidirectProduct ⟶ Grp.mk G :=
  yonedaGrpFullyFaithful.preimage (A.pointIso.hom ≫ A.rightHomNatTrans)

/-- On generalized points, the first canonical inclusion is `SemidirectProduct.inl`. -/
@[simp]
theorem pointMulEquiv_comp_inl {X : C} (n : X ⟶ N) :
    letI := A.semidirectProductGrpObj
    A.pointMulEquiv X (n ≫ A.inl.hom.hom) = SemidirectProduct.inl n := by
  -- Expose the Yoneda equivalence at one component; its body is hidden from downstream users.
  change A.pointIso.hom.app (op X) (n ≫ A.inl.hom.hom) = SemidirectProduct.inl n
  have h := congrArg (fun F ↦ F.app (op X) n)
    (yonedaGrpFullyFaithful.map_preimage (A.inlNatTrans ≫ A.pointIso.inv))
  -- Read the fully-faithful preimage equation as an equality of generalized points.
  change n ≫ A.inl.hom.hom = A.pointIso.inv.app (op X) (A.inlNatTrans.app (op X) n) at h
  rw [h, inlNatTrans_app_apply]
  exact A.pointIso.inv_hom_id_app_apply (op X) (SemidirectProduct.inl n)

/-- On generalized points, the second canonical inclusion is `SemidirectProduct.inr`. -/
@[simp]
theorem pointMulEquiv_comp_inr {X : C} (g : X ⟶ G) :
    letI := A.semidirectProductGrpObj
    A.pointMulEquiv X (g ≫ A.inr.hom.hom) = SemidirectProduct.inr g := by
  -- Expose the Yoneda equivalence at one component; its body is hidden from downstream users.
  change A.pointIso.hom.app (op X) (g ≫ A.inr.hom.hom) = SemidirectProduct.inr g
  have h := congrArg (fun F ↦ F.app (op X) g)
    (yonedaGrpFullyFaithful.map_preimage (A.inrNatTrans ≫ A.pointIso.inv))
  -- Read the fully-faithful preimage equation as an equality of generalized points.
  change g ≫ A.inr.hom.hom = A.pointIso.inv.app (op X) (A.inrNatTrans.app (op X) g) at h
  rw [h, inrNatTrans_app_apply]
  exact A.pointIso.inv_hom_id_app_apply (op X) (SemidirectProduct.inr g)

/-- The first projection of the canonical inclusion of the normal factor is the identity. -/
@[simp, reassoc]
theorem inl_hom_fst :
    letI := A.semidirectProductGrpObj
    A.inl.hom.hom ≫ fst N G = 𝟙 N := by
  let _ := A.semidirectProductGrpObj
  have h := congrArg SemidirectProduct.left
    (A.pointMulEquiv_comp_inl (X := N) (𝟙 N))
  simpa only [pointMulEquiv_left, SemidirectProduct.left_inl, Category.id_comp] using h

/-- The second projection of the canonical inclusion of the normal factor is the unit. -/
@[simp, reassoc]
theorem inl_hom_snd :
    letI := A.semidirectProductGrpObj
    A.inl.hom.hom ≫ snd N G = (1 : N ⟶ G) := by
  let _ := A.semidirectProductGrpObj
  have h := congrArg SemidirectProduct.right
    (A.pointMulEquiv_comp_inl (X := N) (𝟙 N))
  simpa only [pointMulEquiv_right, SemidirectProduct.right_inl, Category.id_comp] using h

/-- The first projection of the canonical inclusion of the acting factor is the unit. -/
@[simp, reassoc]
theorem inr_hom_fst :
    letI := A.semidirectProductGrpObj
    A.inr.hom.hom ≫ fst N G = (1 : G ⟶ N) := by
  let _ := A.semidirectProductGrpObj
  have h := congrArg SemidirectProduct.left
    (A.pointMulEquiv_comp_inr (X := G) (𝟙 G))
  simpa only [pointMulEquiv_left, SemidirectProduct.left_inr, Category.id_comp] using h

/-- The second projection of the canonical inclusion of the acting factor is the identity. -/
@[simp, reassoc]
theorem inr_hom_snd :
    letI := A.semidirectProductGrpObj
    A.inr.hom.hom ≫ snd N G = 𝟙 G := by
  let _ := A.semidirectProductGrpObj
  have h := congrArg SemidirectProduct.right
    (A.pointMulEquiv_comp_inr (X := G) (𝟙 G))
  simpa only [pointMulEquiv_right, SemidirectProduct.right_inr, Category.id_comp] using h

/-- On generalized points, the canonical projection is `SemidirectProduct.rightHom`. -/
@[simp]
theorem comp_rightHom {X : C} (x : X ⟶ N ⊗ G) :
    letI := A.semidirectProductGrpObj
    x ≫ A.rightHom.hom.hom = SemidirectProduct.rightHom (A.pointMulEquiv X x) := by
  have h := congrArg (fun F ↦ F.app (op X) x)
    (yonedaGrpFullyFaithful.map_preimage (A.pointIso.hom ≫ A.rightHomNatTrans))
  exact h.trans (A.rightHomNatTrans_app_apply (op X) _)

/-- On underlying products, the canonical projection to the acting factor is the second
projection. -/
theorem rightHom_hom_hom : A.rightHom.hom.hom = snd N G := by
  have h := A.comp_rightHom (𝟙 (N ⊗ G))
  rw [Category.id_comp] at h
  exact h.trans (by simp)

section Map

variable {G' N' : C} [GrpObj G'] [GrpObj N'] {A} {A' : Action G' N'} {α : G ⟶ G'} {β : N ⟶ N'}

/-- A pair of morphisms intertwining two actions intertwines them on generalized points. -/
theorem act_comp (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) {X : C} (g : X ⟶ G) (n : X ⟶ N) :
    A.act g n ≫ β = A'.act (g ≫ α) (n ≫ β) := by
  rw [act_def, act_def, Category.assoc, h, lift_map_assoc]

variable [IsMonHom α] [IsMonHom β]

/-- **Functoriality of the semidirect product.** Homomorphisms `α : G ⟶ G'` and `β : N ⟶ N'` that
intertwine an action of `G` on `N` with an action of `G'` on `N'` induce a homomorphism
`N ⋊ G ⟶ N' ⋊ G'`, given by `β ⊗ₘ α` on the underlying products. -/
noncomputable def map (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) :
    A.semidirectProduct ⟶ A'.semidirectProduct :=
  letI := A.semidirectProductGrpObj
  letI := A'.semidirectProductGrpObj
  have hmul {X : C} (x y : X ⟶ N ⊗ G) :
      (x * y) ≫ (β ⊗ₘ α) = (x ≫ (β ⊗ₘ α)) * (y ≫ (β ⊗ₘ α)) := by
    ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, mul_comp_fst, MonObj.mul_comp,
        act_comp h, mul_comp_fst]
      simp
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, mul_comp_snd, MonObj.mul_comp,
        mul_comp_snd]
      simp
  Grp.homMk'' (A := A.semidirectProduct) (B := A'.semidirectProduct) (β ⊗ₘ α)
    (by
      rw [MonObj.one_eq_one, MonObj.one_eq_one]
      exact mul_eq_left.mp ((hmul 1 1).symm.trans (by rw [_root_.mul_one])))
    (by rw [MonObj.mul_eq_mul, hmul, MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst,
      tensorHom_snd])

/-- The homomorphism of semidirect products induced by `α` and `β` is `β ⊗ₘ α` on the underlying
products. -/
@[simp]
theorem map_hom_hom (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) : (map h).hom.hom = β ⊗ₘ α :=
  (rfl)

/-- On generalized points, the homomorphism of semidirect products induced by `α` and `β` applies
`β` to the normal component and `α` to the acting component. -/
theorem pointMulEquiv_comp_map (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) {X : C} (x : X ⟶ N ⊗ G) :
    letI := A.semidirectProductGrpObj
    letI := A'.semidirectProductGrpObj
    A'.pointMulEquiv X (x ≫ (map h).hom.hom) =
      ⟨(A.pointMulEquiv X x).left ≫ β, (A.pointMulEquiv X x).right ≫ α⟩ := by
  ext <;> simp

/-- The induced homomorphism of semidirect products restricts to `β` on the normal factors. -/
@[reassoc (attr := simp)]
theorem inl_comp_map (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) :
    A.inl ≫ map h = Grp.ofHom β ≫ A'.inl := by
  apply Grp.hom_ext
  ext <;> simp [A.inl_hom_fst_assoc, A.inl_hom_snd_assoc]

/-- The induced homomorphism of semidirect products restricts to `α` on the acting factors. -/
@[reassoc (attr := simp)]
theorem inr_comp_map (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) :
    A.inr ≫ map h = Grp.ofHom α ≫ A'.inr := by
  apply Grp.hom_ext
  ext <;> simp [A.inr_hom_fst_assoc, A.inr_hom_snd_assoc]

/-- The induced homomorphism of semidirect products lies over `α` on the acting quotients. -/
@[reassoc (attr := simp)]
theorem map_comp_rightHom (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) :
    map h ≫ A'.rightHom = A.rightHom ≫ Grp.ofHom α := by
  apply Grp.hom_ext
  simp [A.rightHom_hom_hom]

/-- The identities of the factors induce the identity of the semidirect product. -/
@[simp]
theorem map_id (h : A.hom ≫ 𝟙 N = (𝟙 G ⊗ₘ 𝟙 N) ≫ A.hom) : map h = 𝟙 A.semidirectProduct := by
  apply Grp.hom_ext
  simp

/-- Induced homomorphisms of semidirect products compose: the composite is induced by the
composites on the factors. -/
@[reassoc (attr := simp)]
theorem map_comp_map {G'' N'' : C} [GrpObj G''] [GrpObj N''] {A'' : Action G'' N''}
    {α' : G' ⟶ G''} {β' : N' ⟶ N''} [IsMonHom α'] [IsMonHom β']
    (h : A.hom ≫ β = (α ⊗ₘ β) ≫ A'.hom) (h' : A'.hom ≫ β' = (α' ⊗ₘ β') ≫ A''.hom) :
    map h ≫ map h' = map (A := A) (A' := A'') (α := α ≫ α') (β := β ≫ β')
      (by rw [reassoc_of% h, h', tensorHom_comp_tensorHom_assoc]) := by
  apply Grp.hom_ext
  simp

end Map

end Action

end TauCeti.GrpObj
