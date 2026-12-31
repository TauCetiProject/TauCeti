/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Action
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions

public import TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Balance
import all TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Balance

/-!
# Composition of specified centre comparisons

The given relative product supplies its original balance, exteriors and fully faithful
restriction on chosen scalar-linear, right-exact native bimodule functors. Their lift has
the original single-slide generator formula, naturality and middle-isomorphism invariance.
The companion modules prove associativity and both unit comparisons from original data.
See Kong–Zheng, arXiv:1507.00503v3, Proposition 2.4.4; ENO, Definition 3.1; EGNO, (8.16).
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
namespace CategoryTheory.Center.MoritaWitnessComposition.Internal

namespace Endpoints

variable {K : Type*} [Semiring K]
  {C D M : Type*} [Category C] [Category D] [Category M]
  [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive M] [Linear K M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

/-- The underlying left centre action through the native product action. -/
@[expose]
public def leftUnderlying : Center C ⥤ (M ⥤ M) :=
  Center.forget C ⋙ Prod.sectL C (𝟙_ Dᴹᵒᵖ) ⋙ curriedAction (C × Dᴹᵒᵖ) M

/-- The underlying right centre action, with the middle tensor-reversal convention. -/
@[expose]
public def rightUnderlying : Center D ⥤ (M ⥤ M) :=
  Center.forget D ⋙ mopFunctor D ⋙ Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙
    curriedAction (C × Dᴹᵒᵖ) M

end Endpoints

section ActualEndpoints

variable {K : Type*} [Semiring K]
  {C D M : Type*} [Category C] [Category D] [Category M]
  [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive M] [Linear K M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

/-- Specified centre embeddings in the chosen scalar-linear, right-exact bimodule functors. -/
public structure CentreActions where
  /-- The specified left centre embedding. -/
  left : Center C ⥤ Rex.SM (K := K) (C := C) (D := D) (M := M)
  /-- The specified right centre embedding. -/
  right : Center D ⥤ Rex.SM (K := K) (C := C) (D := D) (M := M)
  left_underlying : left ⋙ (Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).ι ⋙
    TauCeti.ModuleFunctor.forget = Endpoints.leftUnderlying (D := D) (M := M)
  right_underlying : right ⋙ (Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).ι ⋙
    TauCeti.ModuleFunctor.forget = Endpoints.rightUnderlying (C := C) (M := M)

public theorem CentreActions.left_toFunctor
    (A : CentreActions (K := K) (C := C) (D := D) (M := M)) (z : Center C) :
    (A.left.obj z).obj.toFunctor = actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ) :=
  congrArg (fun F : Center C ⥤ (M ⥤ M) => F.obj z) A.left_underlying

public theorem CentreActions.right_toFunctor
    (A : CentreActions (K := K) (C := C) (D := D) (M := M)) (w : Center D) :
    (A.right.obj w).obj.toFunctor = actionLeft M (𝟙_ C, mop w.1) :=
  congrArg (fun F : Center D ⥤ (M ⥤ M) => F.obj w) A.right_underlying

/-- Forget a native bimodule comparison and identify its actual action endpoints. -/
@[expose]
public noncomputable def CentreActions.underlyingComparison
    (A : CentreActions (K := K) (C := C) (D := D) (M := M))
    (z : Center C) (w : Center D) (e : (A.left.obj z).obj ≅ (A.right.obj w).obj) :
    actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ) ≅ actionLeft M (𝟙_ C, mop w.1) :=
  (eqToIso (A.left_toFunctor z)).symm ≪≫ TauCeti.ModuleFunctor.forget.mapIso e ≪≫
    eqToIso (A.right_toFunctor w)

end ActualEndpoints

section Components

variable {K : Type*} [Semiring K]
  {C D E : Type*} [Category C] [Category D] [Category E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {M N P : Type*} [Category M] [Category N] [Category P]
  [Preadditive M] [Preadditive N] [Preadditive P]
  [Linear K M] [Linear K N] [Linear K P]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) P]
  {T : Type*} [Category T]
  (A : CentreActions (K := K) (C := C) (D := D) (M := M))
  (B : CentreActions (K := K) (C := D) (D := E) (M := N))
  (H : CentreActions (K := K) (C := C) (D := E) (M := P))

/-- The original left exterior comparison, with its chosen endpoint identifications. -/
@[expose]
public noncomputable def leftComponent (q : M × N ⥤ P) (z : Center C)
    (lineator : q ⋙ actionLeft P (z.1, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ q) (m : M) (n : N) :
    (H.left.obj z).obj.toFunctor.obj (q.obj (m, n)) ⟶ q.obj ((A.left.obj z).obj.toFunctor.obj m, n)
      :=
  (eqToIso (H.left_toFunctor z)).hom.app (q.obj (m, n)) ≫
    lineator.hom.app (m, n) ≫
    q.map (Prod.mkHom ((eqToIso (A.left_toFunctor z)).inv.app m) (𝟙 n))

/-- The single original middle balance, with its chosen endpoint identifications. -/
@[expose]
public noncomputable def middleComponent (q : M × N ⥤ P)
    (b : ∀ (m : M) (d : D) (n : N),
      q.obj ((𝟙_ C, mop d) ⊙ₗ m, n) ≅ q.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))
    (w : Center D) (m : M) (n : N) :
    q.obj ((A.right.obj w).obj.toFunctor.obj m, n) ⟶
      q.obj (m, (B.left.obj w).obj.toFunctor.obj n) :=
  q.map (Prod.mkHom ((eqToIso (A.right_toFunctor w)).hom.app m) (𝟙 n)) ≫
    (b m w.1 n).hom ≫
    q.map (Prod.mkHom (𝟙 m) ((eqToIso (B.left_toFunctor w)).inv.app n))

/-- The original right exterior comparison, with its chosen endpoint identifications. -/
@[expose]
public noncomputable def rightComponent (q : M × N ⥤ P) (v : Center E)
    (lineator : q ⋙ actionLeft P (𝟙_ C, mop v.1) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, mop v.1)) ⋙ q) (m : M) (n : N) :
    q.obj (m, (B.right.obj v).obj.toFunctor.obj n) ⟶
      (H.right.obj v).obj.toFunctor.obj (q.obj (m, n)) :=
  q.map (Prod.mkHom (𝟙 m) ((eqToIso (B.right_toFunctor v)).hom.app n)) ≫
    lineator.inv.app (m, n) ≫
    (eqToIso (H.right_toFunctor v)).inv.app (q.obj (m, n))

private theorem unbundle_word (q : M × N ⥤ P)
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (qL : q ⋙ actionLeft P (z.1, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ q)
    (qR : q ⋙ actionLeft P (𝟙_ C, mop v.1) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, mop v.1)) ⋙ q)
    (b : ∀ (m : M) (d : D) (n : N),
      q.obj ((𝟙_ C, mop d) ⊙ₗ m, n) ≅ q.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n)) (m : M) (n : N) :
    (eqToIso (H.left_toFunctor z)).inv.app (q.obj (m, n)) ≫
      leftComponent A H q z qL m n ≫ q.map (Prod.mkHom (θ.hom.val.app m) (𝟙 n)) ≫
      middleComponent A B q b w m n ≫ q.map (Prod.mkHom (𝟙 m) (η.hom.val.app n)) ≫
      rightComponent B H q v qR m n ≫
      (eqToIso (H.right_toFunctor v)).hom.app (q.obj (m, n)) =
    qL.hom.app (m, n) ≫
      q.map (Prod.mkHom ((A.underlyingComparison z w θ).hom.app m) (𝟙 n)) ≫
      (b m w.1 n).hom ≫
      q.map (Prod.mkHom (𝟙 m) ((B.underlyingComparison w v η).hom.app n)) ≫
      qR.inv.app (m, n) := by
  change _ = qL.hom.app (m, n) ≫
    q.map (Prod.mkHom ((eqToIso (A.left_toFunctor z)).inv.app m ≫
      θ.hom.val.app m ≫ (eqToIso (A.right_toFunctor w)).hom.app m) (𝟙 n)) ≫
    (b m w.1 n).hom ≫
    q.map (Prod.mkHom (𝟙 m) ((eqToIso (B.left_toFunctor w)).inv.app n ≫
      η.hom.val.app n ≫ (eqToIso (B.right_toFunctor v)).hom.app n)) ≫ qR.inv.app (m, n)
  dsimp only [leftComponent, middleComponent, rightComponent]
  dsimp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, actionLeft, curriedAction]
  simp only [← Category.assoc]
  erw [Iso.inv_hom_id_app]
  simp only [Category.id_comp, Category.assoc]
  rw [Iso.inv_hom_id_app]
  simp only [Category.comp_id, Prod.mkHom]
  erw [(Prod.sectL M n ⋙ q).map_comp, (Prod.sectL M n ⋙ q).map_comp,
    (Prod.sectR m N ⋙ q).map_comp, (Prod.sectR m N ⋙ q).map_comp]
  simp only [Category.assoc]
  rfl

end Components

end CategoryTheory.Center.MoritaWitnessComposition.Internal

public section

namespace CategoryTheory.Center.MoritaWitnessComposition

open CategoryTheory.Center.MoritaWitnessComposition.Internal

variable {K : Type*} [Semiring K]
  {C D E : Type*} [Category C] [Category D] [Category E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {M N P : Type*} [Category M] [Category N] [Category P]
  [Preadditive M] [Preadditive N] [Preadditive P]
  [Linear K M] [Linear K N] [Linear K P]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) P]
  {T : Type*} [Category T]

/-- Given representing data, including the fully faithful restriction and original components. -/
structure GivenProduct
    (A : CentreActions (K := K) (C := C) (D := D) (M := M))
    (B : CentreActions (K := K) (C := D) (D := E) (M := N))
    (H : CentreActions (K := K) (C := C) (D := E) (M := P)) where
  /-- The given restriction to balanced transformations. -/
  restriction : Rex.SP (K := K) (C := C) (E := E) (P := P) ⥤ T
  /-- Full faithfulness on the chosen scalar-linear, right-exact class. -/
  hrestriction : restriction.FullyFaithful
  /-- The given left generator action on balanced transformations. -/
  leftProduct : Rex.SM (K := K) (C := C) (D := D) (M := M) ⥤ T
  /-- The given right generator action on balanced transformations. -/
  rightProduct : Rex.SN (K := K) (D := D) (E := E) (N := N) ⥤ T
  /-- The original left exterior natural isomorphism. -/
  leftExterior : H.left ⋙ restriction ≅ A.left ⋙ leftProduct
  /-- The single original middle-slide natural isomorphism. -/
  middleSlide : A.right ⋙ leftProduct ≅ B.left ⋙ rightProduct
  /-- The original right exterior natural isomorphism. -/
  rightExterior : H.right ⋙ restriction ≅ B.right ⋙ rightProduct
  /-- The given representing relative-product bifunctor. -/
  q : M × N ⥤ P
  /-- The given underlying-generator functor. -/
  forgetBalance : T ⥤ (M × N ⥤ P)
  /-- Identify restricted native functors with their underlying generators. -/
  view : restriction ⋙ forgetBalance ≅ Rex.nativeRestriction q
  /-- Identify the original left generator functor. -/
  leftView : leftProduct ⋙ forgetBalance ≅ Rex.leftGenerator q
  /-- Identify the original right generator functor. -/
  rightView : rightProduct ⋙ forgetBalance ≅ Rex.rightGenerator q
  /-- The original left exterior lineator. -/
  qL : ∀ z : Center C, q ⋙ actionLeft P (z.1, 𝟙_ Eᴹᵒᵖ) ≅
    (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ q
  /-- The original right exterior lineator. -/
  qR : ∀ v : Center E, q ⋙ actionLeft P (𝟙_ C, mop v.1) ≅
    (𝟭 M).prod (actionLeft N (𝟙_ D, mop v.1)) ⋙ q
  /-- The original middle balance with the stated factor order. -/
  b : ∀ (m : M) (d : D) (n : N),
    q.obj ((𝟙_ C, mop d) ⊙ₗ m, n) ≅ q.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n)
  original_left : ∀ (z : Center C) (m : M) (n : N),
    (view.inv.app (H.left.obj z) ≫ forgetBalance.map (leftExterior.hom.app z) ≫
      leftView.hom.app (A.left.obj z)).app (m, n) = leftComponent A H q z (qL z) m n
  original_middle : ∀ (w : Center D) (m : M) (n : N),
    (leftView.inv.app (A.right.obj w) ≫ forgetBalance.map (middleSlide.hom.app w) ≫
      rightView.hom.app (B.left.obj w)).app (m, n) = middleComponent A B q b w m n
  original_right : ∀ (v : Center E) (m : M) (n : N),
    (rightView.inv.app (B.right.obj v) ≫ forgetBalance.map (rightExterior.inv.app v) ≫
      view.hom.app (H.right.obj v)).app (m, n) = rightComponent B H q v (qR v) m n

variable
  {A : CentreActions (K := K) (C := C) (D := D) (M := M)}
  {B : CentreActions (K := K) (C := D) (D := E) (M := N)}
  {H : CentreActions (K := K) (C := C) (D := E) (M := P)}

variable (d : GivenProduct (T := T) A B H)

/-- Lift the original two comparisons and single middle slide by full faithfulness. -/
@[expose]
noncomputable def GivenProduct.lifted
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) : H.left.obj z ≅ H.right.obj v :=
  d.hrestriction.isoEquiv.symm
    (d.leftExterior.app z ≪≫
      d.leftProduct.mapIso ((Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).isoMk θ) ≪≫
      d.middleSlide.app w ≪≫
      d.rightProduct.mapIso ((Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).isoMk η) ≪≫
      (d.rightExterior.app v).symm)

/-- The induced native bimodule natural isomorphism on the given relative product. -/
@[expose]
noncomputable def GivenProduct.comparison
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) :
    (H.left.obj z).obj ≅ (H.right.obj v).obj :=
  (Rex.rexModuleFunctors K (C × Eᴹᵒᵖ) P P).ι.mapIso (d.lifted z w v θ η)

theorem GivenProduct.restriction_lifted
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) :
    d.restriction.map (d.lifted z w v θ η).hom =
      d.leftExterior.hom.app z ≫
        d.leftProduct.map ((Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).isoMk θ).hom ≫
        d.middleSlide.hom.app w ≫
        d.rightProduct.map ((Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).isoMk η).hom ≫
        d.rightExterior.inv.app v := by
  have h := d.hrestriction.isoEquiv.apply_symm_apply
    (d.leftExterior.app z ≪≫
      d.leftProduct.mapIso ((Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).isoMk θ) ≪≫
      d.middleSlide.app w ≪≫
      d.rightProduct.mapIso ((Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).isoMk η) ≪≫
      (d.rightExterior.app v).symm)
  change d.restriction.mapIso (d.lifted z w v θ η) = _ at h
  have hh := congrArg (fun i => i.hom) h
  simpa only [lifted, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Category.assoc] using hh

/-- The original left exterior comparison after forgetting balanced transformations. -/
@[expose]
noncomputable def GivenProduct.nativeLeftIso (d : GivenProduct (T := T) A B H) (z : Center C) :
    d.q ⋙ (H.left.obj z).obj.toFunctor ≅
      (A.left.obj z).obj.toFunctor.prod (𝟭 N) ⋙ d.q :=
  (d.view.app (H.left.obj z)).symm ≪≫
    (d.forgetBalance.mapIso (d.leftExterior.app z) ≪≫ d.leftView.app (A.left.obj z))

/-- The original right exterior comparison after forgetting balanced transformations. -/
@[expose]
noncomputable def GivenProduct.nativeRightIso (d : GivenProduct (T := T) A B H) (v : Center E) :
    d.q ⋙ (H.right.obj v).obj.toFunctor ≅
      (𝟭 M).prod (B.right.obj v).obj.toFunctor ⋙ d.q :=
  ((d.view.app (H.right.obj v)).symm ≪≫
    d.forgetBalance.mapIso (d.rightExterior.app v)) ≪≫ d.rightView.app (B.right.obj v)

/-- The original single middle slide on the native generator bifunctors. -/
@[expose]
noncomputable def GivenProduct.nativeSlide (d : GivenProduct (T := T) A B H) (w : Center D) :
    (A.right.obj w).obj.toFunctor.prod (𝟭 N) ⋙ d.q ≅
      (𝟭 M).prod (B.left.obj w).obj.toFunctor ⋙ d.q :=
  (d.leftView.app (A.right.obj w)).symm ≪≫
    (d.forgetBalance.mapIso (d.middleSlide.app w) ≪≫ d.rightView.app (B.left.obj w))

theorem GivenProduct.native_bare_generator
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) (m : M) (n : N) :
    (d.comparison z w v θ η).hom.val.app (d.q.obj (m, n)) =
      (d.nativeLeftIso z).hom.app (m, n) ≫
        d.q.map (Prod.mkHom (θ.hom.val.app m) (𝟙 n)) ≫
        (d.nativeSlide w).hom.app (m, n) ≫
        d.q.map (Prod.mkHom (𝟙 m) (η.hom.val.app n)) ≫
        (d.nativeRightIso v).inv.app (m, n) := by
  have h := d.view.inv.naturality (d.lifted z w v θ η).hom =≫
    d.view.hom.app (H.right.obj v)
  have hc : (Rex.nativeRestriction d.q).map (d.lifted z w v θ η).hom =
      d.view.inv.app (H.left.obj z) ≫
        d.forgetBalance.map (d.restriction.map (d.lifted z w v θ η).hom) ≫
        d.view.hom.app (H.right.obj v) := by
    simpa only [Functor.comp_map, Category.assoc, ← NatTrans.comp_app,
      Iso.inv_hom_id, NatTrans.id_app, Functor.comp_obj, Category.comp_id] using h
  rw [GivenProduct.restriction_lifted] at hc
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at hc
  erw [← NatIso.naturality_2 d.leftView ((Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).isoMk θ).hom,
    ← NatIso.naturality_2 d.rightView ((Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).isoMk η).hom] at hc
  have hx := congrArg (fun t => t.app (m, n)) hc
  change (d.comparison z w v θ η).hom.val.app (d.q.obj (m, n)) = _ at hx
  change _ =
    (d.view.inv.app (H.left.obj z) ≫ d.forgetBalance.map (d.leftExterior.hom.app z) ≫
      d.leftView.hom.app (A.left.obj z)).app (m, n) ≫
    d.q.map (Prod.mkHom (θ.hom.val.app m) (𝟙 n)) ≫
    (d.leftView.inv.app (A.right.obj w) ≫ d.forgetBalance.map (d.middleSlide.hom.app w) ≫
      d.rightView.hom.app (B.left.obj w)).app (m, n) ≫
    d.q.map (Prod.mkHom (𝟙 m) (η.hom.val.app n)) ≫
    (d.rightView.inv.app (B.right.obj v) ≫ d.forgetBalance.map (d.rightExterior.inv.app v) ≫
      d.view.hom.app (H.right.obj v)).app (m, n)
  simp only [NatTrans.comp_app] at hx ⊢
  dsimp only [Rex.leftGenerator, Rex.rightGenerator, Rex.nativeRestriction,
    Functor.comp_obj, Functor.prod_obj, Functor.whiskeringLeft,
    TauCeti.ModuleFunctor.forget, ObjectProperty.ι] at hx ⊢
  simpa only [Functor.whiskerRight_app, NatTrans.prod, ObjectProperty.isoMk,
    ObjectProperty.homMk, NatTrans.id_app, Functor.id_obj, Prod.mkHom, Category.assoc] using hx

theorem GivenProduct.natural
    {z z' : Center C} {w w' : Center D} {v v' : Center E}
    (fz : z ⟶ z') (fw : w ⟶ w') (fv : v ⟶ v')
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (θ' : (A.left.obj z').obj ≅ (A.right.obj w').obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (η' : (B.left.obj w').obj ≅ (B.right.obj v').obj)
    (hθ : (A.left.map fz).hom ≫ θ'.hom = θ.hom ≫ (A.right.map fw).hom)
    (hη : (B.left.map fw).hom ≫ η'.hom = η.hom ≫ (B.right.map fv).hom) :
    (H.left.map fz).hom ≫ (d.comparison z' w' v' θ' η').hom =
      (d.comparison z w v θ η).hom ≫ (H.right.map fv).hom := by
  have hθ' : A.left.map fz ≫ ((Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).isoMk θ').hom =
      ((Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).isoMk θ).hom ≫ A.right.map fw :=
    (Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).hom_ext hθ
  have hη' : B.left.map fw ≫ ((Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).isoMk η').hom =
      ((Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).isoMk η).hom ≫ B.right.map fv :=
    (Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).hom_ext hη
  have hl := d.leftExterior.hom.naturality fz
  have hs := d.middleSlide.hom.naturality fw
  have hr := d.rightExterior.inv.naturality fv
  have hθq := congrArg d.leftProduct.map hθ'
  have hηq := congrArg d.rightProduct.map hη'
  have hh : H.left.map fz ≫ (d.lifted z' w' v' θ' η').hom =
      (d.lifted z w v θ η).hom ≫ H.right.map fv := by
    apply d.hrestriction.map_injective
    simp only [Functor.map_comp]
    rw [GivenProduct.restriction_lifted, restriction_lifted]
    simp only [Functor.comp_map] at hl hs hr
    simp only [Functor.map_comp] at hθq hηq
    simp only [Category.assoc]
    rw [reassoc_of% hl, reassoc_of% hθq, reassoc_of% hs, reassoc_of% hηq, hr]
  exact congrArg (fun f => f.hom) hh

/-- The underlying comparison at the actual native action endpoints. -/
@[expose]
noncomputable def GivenProduct.underlying (d : GivenProduct (T := T) A B H)
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) :
    actionLeft P (z.1, 𝟙_ Eᴹᵒᵖ) ≅ actionLeft P (𝟙_ C, mop v.1) :=
  H.underlyingComparison z v (d.comparison z w v θ η)

theorem GivenProduct.generator (d : GivenProduct (T := T) A B H)
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) (m : M) (n : N) :
    (d.underlying z w v θ η).hom.app (d.q.obj (m, n)) =
      (d.qL z).hom.app (m, n) ≫
        d.q.map (Prod.mkHom ((A.underlyingComparison z w θ).hom.app m) (𝟙 n)) ≫
        (d.b m w.1 n).hom ≫
        d.q.map (Prod.mkHom (𝟙 m) ((B.underlyingComparison w v η).hom.app n)) ≫
        (d.qR v).inv.app (m, n) :=
by
  have h := d.native_bare_generator z w v θ η m n
  change (d.comparison z w v θ η).hom.val.app (d.q.obj (m, n)) =
    (d.view.inv.app (H.left.obj z) ≫ d.forgetBalance.map (d.leftExterior.hom.app z) ≫
      d.leftView.hom.app (A.left.obj z)).app (m, n) ≫
    d.q.map (Prod.mkHom (θ.hom.val.app m) (𝟙 n)) ≫
    (d.leftView.inv.app (A.right.obj w) ≫ d.forgetBalance.map (d.middleSlide.hom.app w) ≫
      d.rightView.hom.app (B.left.obj w)).app (m, n) ≫
    d.q.map (Prod.mkHom (𝟙 m) (η.hom.val.app n)) ≫
    (d.rightView.inv.app (B.right.obj v) ≫ d.forgetBalance.map (d.rightExterior.inv.app v) ≫
      d.view.hom.app (H.right.obj v)).app (m, n) at h
  rw [d.original_left z m n, d.original_middle w m n, d.original_right v m n] at h
  change (eqToIso (H.left_toFunctor z)).inv.app (d.q.obj (m, n)) ≫
    (d.comparison z w v θ η).hom.val.app (d.q.obj (m, n)) ≫
    (eqToIso (H.right_toFunctor v)).hom.app (d.q.obj (m, n)) = _
  rw [h]
  have hg := unbundle_word A B H d.q z w v θ η (d.qL z) (d.qR v) d.b m n
  repeat' erw [Category.assoc] at hg
  repeat' erw [Category.assoc]
  exact hg

theorem GivenProduct.native_generator (d : GivenProduct (T := T) A B H)
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) (m : M) (n : N) :
    (d.comparison z w v θ η).hom.val.app (d.q.obj (m, n)) ≫
        (d.nativeRightIso v).hom.app (m, n) =
      (d.nativeLeftIso z).hom.app (m, n) ≫
        d.q.map (Prod.mkHom (θ.hom.val.app m) (𝟙 n)) ≫
        (d.nativeSlide w).hom.app (m, n) ≫
        d.q.map (Prod.mkHom (𝟙 m) (η.hom.val.app n)) := by
  have h := d.native_bare_generator z w v θ η m n
  dsimp only [Functor.comp_obj, Iso.app] at h ⊢
  apply (Iso.eq_comp_inv ((d.nativeRightIso v).app (m, n))).mp
  simpa only [Functor.comp_obj, Iso.app, Category.assoc] using h

theorem GivenProduct.middle_iso (d : GivenProduct (T := T) A B H)
    (z : Center C) {w w' : Center D} (v : Center E) (e : w ≅ w')
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj) :
    d.comparison z w' v
        (θ ≪≫ (Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).ι.mapIso (A.right.mapIso e))
        (((Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).ι.mapIso (B.left.mapIso e)).symm ≪≫ η) =
      d.comparison z w v θ η := by
  let eM := (Rex.rexModuleFunctors K (C × Dᴹᵒᵖ) M M).ι.mapIso (A.right.mapIso e)
  let eN := (Rex.rexModuleFunctors K (D × Eᴹᵒᵖ) N N).ι.mapIso (B.left.mapIso e)
  apply Iso.ext
  have h := d.natural (𝟙 z) e.hom (𝟙 v)
    θ (θ ≪≫ eM) η (eN.symm ≪≫ η)
    (by
      rw [A.left.map_id]
      change 𝟙 _ ≫ (θ.hom ≫ eM.hom) = θ.hom ≫ eM.hom
      exact Category.id_comp _)
    (by
      rw [B.right.map_id]
      change eN.hom ≫ (eN.inv ≫ η.hom) = η.hom ≫ 𝟙 _
      rw [← Category.assoc, eN.hom_inv_id, Category.id_comp, Category.comp_id])
  rw [H.left.map_id, H.right.map_id] at h
  change 𝟙 _ ≫ (d.comparison z w' v (θ ≪≫ eM) (eN.symm ≪≫ η)).hom =
    (d.comparison z w v θ η).hom ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

end CategoryTheory.Center.MoritaWitnessComposition
