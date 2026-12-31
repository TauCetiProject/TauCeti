/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Basic

/-!
# The group of rigidified line bundles

Let `s : T ⟶ Y` be a morphism of schemes. The tensor product of two line bundles `L`, `K` on `Y`
rigidified along `s`, by `α : s^* L ≅ 𝒪_T` and `β : s^* K ≅ 𝒪_T`, is rigidified by
```
s^* (L ⊗ K) ≅ s^* L ⊗ s^* K ≅ 𝒪_T ⊗ 𝒪_T ≅ 𝒪_T,
```
using the tensor comparison of pullback, which is invertible for arbitrary module sheaves
(`Scheme.Modules.isIso_pullback_δ`).
The dual of `L` is rigidified so that the canonical isomorphism `L ⊗ L^∨ ≅ 𝒪_Y`
respects the rigidifications. On isomorphism classes this makes the classes of line bundles
rigidified along `s` a commutative group, with the canonically rigidified structure sheaf as
identity. Forgetting the rigidification is a group homomorphism to the Picard group of `Y`, and
pullback along a commutative square is a group homomorphism.

When `s` is the base change of a section of a morphism `X ⟶ S`, this is the group law of the
rigidified Picard functor.

## Main declarations

* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.tensorProduct`: the tensor product of two
  rigidified line bundles, with `RigidifiedLineBundle.tensorProduct_rigidification`, compatible with
  restriction of the rigidification by `RigidifiedLineBundle.restrict_tensorProduct`;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.dual`: the dual of a rigidified line bundle,
  with `RigidifiedLineBundle.dual_rigidification`;
* `RigidifiedLineBundleClass.mk_tensorProduct_comm`,
  `RigidifiedLineBundleClass.mk_tensorProduct_assoc`,
  `RigidifiedLineBundleClass.mk_tensorProduct_trivial_left` and
  `RigidifiedLineBundleClass.mk_tensorProduct_dual`: the group laws up to isomorphism of
  rigidified line bundles;
* the `CommGroup` instance on `TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass s`, with
  `RigidifiedLineBundleClass.mk_mul_mk`, `RigidifiedLineBundleClass.one_def` and
  `RigidifiedLineBundleClass.inv_mk`;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.toLineBundleClassHom`: forgetting the
  rigidification, as a group homomorphism;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.pullbackHom`: pullback along a commutative
  square, as a group homomorphism, from `RigidifiedLineBundleClass.mk_pullback_tensorProduct`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.1.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {T Y : Scheme.{u}} {s : T ⟶ Y}

namespace RigidifiedLineBundle

/-- The tensor product of two line bundles rigidified along `s`: the rigidification of `L ⊗ K` is
`s^* (L ⊗ K) ≅ s^* L ⊗ s^* K ≅ 𝒪_T ⊗ 𝒪_T ≅ 𝒪_T`. -/
-- Reducible, so that morphisms out of the line bundle of a tensor product typecheck against the
-- rigidification at reducible transparency, as `simp` and `rw` require.
abbrev tensorProduct (P Q : RigidifiedLineBundle s) : RigidifiedLineBundle s where
  lineBundle := InvertibleSheaf.tensorProduct P.lineBundle Q.lineBundle
  rigidification := (Scheme.Modules.pullback s).mapIso (InvertibleSheaf.tensorProductObjIso _ _) ≪≫
    asIso (δ (Scheme.Modules.pullback s) P.lineBundle.obj Q.lineBundle.obj) ≪≫
    (P.rigidification ⊗ᵢ Q.rigidification) ≪≫ λ_ (𝟙_ T.Modules)

/-- The line bundle of a tensor product of rigidified line bundles is the tensor product of their
line bundles. -/
-- Not `@[simp]`: `simp` already unfolds the reducible `tensorProduct` and reaches the same normal
-- form.
lemma tensorProduct_lineBundle (P Q : RigidifiedLineBundle s) :
    (tensorProduct P Q).lineBundle = InvertibleSheaf.tensorProduct P.lineBundle Q.lineBundle :=
  (rfl)

/-- The rigidification of a tensor product of rigidified line bundles is
`s^* (L ⊗ K) ≅ s^* L ⊗ s^* K ≅ 𝒪_T ⊗ 𝒪_T ≅ 𝒪_T`. -/
-- Not `@[simp]`, for the same reason as `tensorProduct_lineBundle`.
lemma tensorProduct_rigidification (P Q : RigidifiedLineBundle s) :
    (tensorProduct P Q).rigidification =
      (Scheme.Modules.pullback s).mapIso (InvertibleSheaf.tensorProductObjIso _ _) ≪≫
        asIso (δ (Scheme.Modules.pullback s) P.lineBundle.obj Q.lineBundle.obj) ≪≫
        (P.rigidification ⊗ᵢ Q.rigidification) ≪≫ λ_ (𝟙_ T.Modules) :=
  (rfl)

/-- For a tensor product, the rigidification as an isomorphism of line bundles is the tensor product
of the rigidifications, up to the tensor comparison of the pullback of line bundles. -/
lemma rigidificationIso_tensorProduct_hom (P Q : RigidifiedLineBundle s) :
    (tensorProduct P Q).rigidificationIso.hom =
      (InvertibleSheaf.pullback s).map
          (InvertibleSheaf.tensorProductIsoTensor P.lineBundle Q.lineBundle).hom ≫
        δ (InvertibleSheaf.pullback s) P.lineBundle Q.lineBundle ≫
          (P.rigidificationIso.hom ⊗ₘ Q.rigidificationIso.hom) ≫ (λ_ _).hom := by
  apply ObjectProperty.hom_ext
  simp [InvertibleSheaf.pullback_map, ← tensorHom_comp_tensorHom, eqToHom_tensorHom_eqToHom]

/-- The restriction along `g` of the rigidification of a tensor product is the tensor product of the
restricted rigidifications. -/
lemma restrictRigidification_tensorProduct_hom {T' : Scheme.{u}} {s' : T' ⟶ Y} (g : T' ⟶ T)
    (hs : g ≫ s = s') (P Q : RigidifiedLineBundle s) :
    (restrictRigidification g hs _ (tensorProduct P Q).rigidification).hom =
      (Scheme.Modules.pullback s').map
          (InvertibleSheaf.tensorProductObjIso P.lineBundle Q.lineBundle).hom ≫
        δ (Scheme.Modules.pullback s') _ _ ≫
          ((restrictRigidification g hs _ P.rigidification).hom ⊗ₘ
            (restrictRigidification g hs _ Q.rigidification).hom) ≫ (λ_ (𝟙_ T'.Modules)).hom := by
  subst hs
  have hn := (Scheme.Modules.pullbackComp g s).inv.naturality
    (InvertibleSheaf.tensorProductObjIso P.lineBundle Q.lineBundle).hom
  rw [Functor.comp_map] at hn
  simp only [restrictRigidification_hom, Scheme.Modules.pullbackCongr_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    tensorIso_hom, Functor.map_comp, Category.assoc]
  -- Move the tensor comparisons of `s^*` and `g^*` past `(g ≫ s)^* ≅ g^* s^*`, which then cancels,
  -- and past the unit of `g^*`.
  rw [Scheme.Modules.pullback_comp_δ g s, ← reassoc_of% hn]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc]
  rw [← tensorHom_comp_tensorHom_assoc, δ_natural_assoc, ← Scheme.Modules.pullback_η,
    δ_comp_η_tensorHom_comp_leftUnitor_hom]

/-- Restricting the rigidification of a tensor product is the tensor product of the restricted
rigidified line bundles. -/
lemma restrict_tensorProduct {T' : Scheme.{u}} {s' : T' ⟶ Y} (P Q : RigidifiedLineBundle s)
    (g : T' ⟶ T) (hs : g ≫ s = s') :
    (tensorProduct P Q).restrict g hs = tensorProduct (P.restrict g hs) (Q.restrict g hs) :=
  -- The two sides have the same line bundle, by definition of `restrict` and `tensorProduct`.
  congrArg (mk _) (Iso.ext (restrictRigidification_tensorProduct_hom g hs P Q))

/-- The dual of a line bundle rigidified along `s`, rigidified so that the canonical isomorphism
`L ⊗ L^∨ ≅ 𝒪_Y` respects the rigidifications: `s^* L^∨` is identified with
`𝒪_T ⊗ s^* L^∨ ≅ s^* L ⊗ s^* L^∨ ≅ s^* (L ⊗ L^∨) ≅ s^* 𝒪_Y ≅ 𝒪_T`. -/
-- Reducible for the same reason as `RigidifiedLineBundle.tensorProduct`.
abbrev dual (P : RigidifiedLineBundle s) : RigidifiedLineBundle s where
  lineBundle := InvertibleSheaf.dual P.lineBundle
  rigidification := (λ_ _).symm ≪≫ whiskerRightIso P.rigidification.symm _ ≪≫
    (asIso (δ (Scheme.Modules.pullback s) P.lineBundle.obj
      (InvertibleSheaf.dual P.lineBundle).obj)).symm ≪≫
    (Scheme.Modules.pullback s).mapIso
      ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫
        InvertibleSheaf.tensorDualIsoSheaf P.lineBundle ≪≫ InvertibleSheaf.trivialObjIsoUnit Y) ≪≫
    Scheme.Modules.pullbackObjUnitIso s

/-- The line bundle of the dual of a rigidified line bundle is the dual line bundle. -/
@[simp]
lemma dual_lineBundle (P : RigidifiedLineBundle s) :
    (dual P).lineBundle = InvertibleSheaf.dual P.lineBundle :=
  (rfl)

/-- The rigidification of the dual of a rigidified line bundle is
`s^* L^∨ ≅ 𝒪_T ⊗ s^* L^∨ ≅ s^* L ⊗ s^* L^∨ ≅ s^* (L ⊗ L^∨) ≅ s^* 𝒪_Y ≅ 𝒪_T`. -/
-- Not `@[simp]`: `simp` already unfolds the reducible `dual` and reaches the same normal form.
lemma dual_rigidification (P : RigidifiedLineBundle s) :
    (dual P).rigidification = (λ_ _).symm ≪≫ whiskerRightIso P.rigidification.symm _ ≪≫
      (asIso (δ (Scheme.Modules.pullback s) P.lineBundle.obj
        (InvertibleSheaf.dual P.lineBundle).obj)).symm ≪≫
      (Scheme.Modules.pullback s).mapIso
        ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫
          InvertibleSheaf.tensorDualIsoSheaf P.lineBundle ≪≫ InvertibleSheaf.trivialObjIsoUnit Y) ≪≫
      Scheme.Modules.pullbackObjUnitIso s :=
  (rfl)

end RigidifiedLineBundle

namespace RigidifiedLineBundleClass

open RigidifiedLineBundle

/-- Tensor product of rigidified line bundles respects isomorphism of rigidified line bundles. -/
lemma mk_tensorProduct_eq_mk_tensorProduct {P P' Q Q' : RigidifiedLineBundle s}
    (hP : mk P = mk P') (hQ : mk Q = mk Q') :
    mk (tensorProduct P Q) = mk (tensorProduct P' Q') := by
  obtain ⟨⟨e, he⟩⟩ := mk_eq_mk_iff.mp hP
  obtain ⟨⟨e', he'⟩⟩ := mk_eq_mk_iff.mp hQ
  refine mk_eq_mk_iff.mpr ⟨⟨InvertibleSheaf.tensorProductObjIso _ _ ≪≫ (e ⊗ᵢ e') ≪≫
    (InvertibleSheaf.tensorProductObjIso _ _).symm, ?_⟩⟩
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.mapIso_hom, asIso_hom,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, he, he']

/-- Tensor product of rigidified line bundles is commutative up to isomorphism. -/
lemma mk_tensorProduct_comm (P Q : RigidifiedLineBundle s) :
    mk (tensorProduct P Q) = mk (tensorProduct Q P) := by
  refine mk_eq_mk_iff.mpr ⟨⟨InvertibleSheaf.tensorProductObjIso _ _ ≪≫ β_ _ _ ≪≫
    (InvertibleSheaf.tensorProductObjIso _ _).symm, ?_⟩⟩
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.mapIso_hom, asIso_hom,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [Scheme.Modules.pullback_map_braiding_hom_comp_δ_assoc,
    ← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left, unitors_equal]
  simp

/-- Tensor product of rigidified line bundles is associative up to isomorphism. -/
lemma mk_tensorProduct_assoc (P Q R : RigidifiedLineBundle s) :
    mk (tensorProduct (tensorProduct P Q) R) = mk (tensorProduct P (tensorProduct Q R)) := by
  refine mk_eq_mk_iff.mpr ⟨⟨InvertibleSheaf.tensorProductObjIso _ _ ≪≫
    whiskerRightIso (InvertibleSheaf.tensorProductObjIso _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫
    (InvertibleSheaf.tensorProductObjIso _ _).symm, ?_⟩⟩
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.mapIso_hom, asIso_hom,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  -- Move the identifications of the tensor products past the tensor comparisons of pullback,
  -- use the associativity of these comparisons, and conclude by monoidal coherence on `𝒪_T`.
  rw [← δ_natural_right_assoc, whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id_map_assoc,
    ← whiskerRight_comp_tensorHom, Category.assoc, δ_natural_left_assoc,
    ← whiskerLeft_comp_tensorHom_assoc, ← whiskerRight_comp_tensorHom_assoc,
    ← associativity_assoc]
  monoidal

/-- The canonically rigidified trivial line bundle, with its line bundle written as the monoidal
unit, so that morphisms to and from it typecheck at reducible transparency. -/
private lemma trivial_eq : RigidifiedLineBundle.trivial s =
    ⟨⟨𝟙_ Y.Modules, (RigidifiedLineBundle.trivial s).lineBundle.property⟩,
      Scheme.Modules.pullbackObjUnitIso s⟩ :=
  rfl

/-- The canonically rigidified trivial line bundle is a unit for the tensor product of rigidified
line bundles, up to isomorphism. -/
lemma mk_tensorProduct_trivial_left (P : RigidifiedLineBundle s) :
    mk (tensorProduct (RigidifiedLineBundle.trivial s) P) = mk P := by
  rw [trivial_eq, mk_eq_mk_iff]
  refine ⟨⟨InvertibleSheaf.tensorProductObjIso _ _ ≪≫ λ_ P.lineBundle.obj, ?_⟩⟩
  simp only [Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom, asIso_hom, Functor.map_comp,
    Category.assoc, ← Scheme.Modules.pullback_η]
  rw [δ_comp_η_tensorHom_comp_leftUnitor_hom]

/-- The tensor product of a rigidified line bundle with its dual is isomorphic to the canonically
rigidified trivial line bundle. -/
lemma mk_tensorProduct_dual (P : RigidifiedLineBundle s) :
    mk (tensorProduct P (dual P)) = mk (RigidifiedLineBundle.trivial s) := by
  rw [trivial_eq, mk_eq_mk_iff]
  refine ⟨⟨InvertibleSheaf.tensorDualIsoSheaf P.lineBundle ≪≫ InvertibleSheaf.trivialObjIsoUnit Y,
    ?_⟩⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, asIso_inv,
    whiskerRightIso_hom, tensorIso_hom, Category.assoc, tensorHom_def]
  rw [leftUnitor_naturality]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, IsIso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]

instance : Mul (RigidifiedLineBundleClass s) where
  mul a b := lift (fun P ↦ lift (fun Q ↦ mk (tensorProduct P Q))
      fun _ _ hQ ↦ mk_tensorProduct_eq_mk_tensorProduct rfl (mk_eq_mk_iff.mpr hQ))
    (fun _ _ hP ↦ funext fun b ↦ by
      obtain ⟨Q, rfl⟩ := mk_surjective b
      simp only [lift_mk]
      exact mk_tensorProduct_eq_mk_tensorProduct (mk_eq_mk_iff.mpr hP) rfl) a b

instance : One (RigidifiedLineBundleClass s) where
  one := mk (RigidifiedLineBundle.trivial s)

/-- The product of the classes of two rigidified line bundles is the class of their tensor
product. -/
@[simp]
lemma mk_mul_mk (P Q : RigidifiedLineBundle s) : mk P * mk Q = mk (tensorProduct P Q) :=
  (congrFun (lift_mk P) (mk Q)).trans (lift_mk Q)

/-- The identity class is the class of the canonically rigidified structure sheaf. -/
lemma one_def : (1 : RigidifiedLineBundleClass s) = mk (RigidifiedLineBundle.trivial s) :=
  (rfl)

instance : CommMonoid (RigidifiedLineBundleClass s) where
  mul_assoc a b c := by
    obtain ⟨P, rfl⟩ := mk_surjective a
    obtain ⟨Q, rfl⟩ := mk_surjective b
    obtain ⟨R, rfl⟩ := mk_surjective c
    simp only [mk_mul_mk, mk_tensorProduct_assoc]
  one_mul a := by
    obtain ⟨P, rfl⟩ := mk_surjective a
    rw [one_def, mk_mul_mk, mk_tensorProduct_trivial_left]
  mul_one a := by
    obtain ⟨P, rfl⟩ := mk_surjective a
    rw [one_def, mk_mul_mk, mk_tensorProduct_comm, mk_tensorProduct_trivial_left]
  mul_comm a b := by
    obtain ⟨P, rfl⟩ := mk_surjective a
    obtain ⟨Q, rfl⟩ := mk_surjective b
    rw [mk_mul_mk, mk_mul_mk, mk_tensorProduct_comm]

instance : CommGroup (RigidifiedLineBundleClass s) :=
  commGroupOfIsUnit fun a ↦ by
    obtain ⟨P, rfl⟩ := mk_surjective a
    exact isUnit_iff_exists_inv.mpr
      ⟨mk (dual P), by rw [mk_mul_mk, mk_tensorProduct_dual, one_def]⟩

/-- The inverse of the class of a rigidified line bundle is the class of its dual. -/
@[simp]
lemma inv_mk (P : RigidifiedLineBundle s) : (mk P)⁻¹ = mk (dual P) :=
  inv_eq_of_mul_eq_one_right (by rw [mk_mul_mk, mk_tensorProduct_dual, one_def])

/-- Forgetting the rigidification carries the product of classes to the product of line-bundle
classes. -/
@[simp]
lemma toLineBundleClass_mul (a b : RigidifiedLineBundleClass s) :
    toLineBundleClass (a * b) = toLineBundleClass a * toLineBundleClass b := by
  obtain ⟨P, rfl⟩ := mk_surjective a
  obtain ⟨Q, rfl⟩ := mk_surjective b
  rw [mk_mul_mk, toLineBundleClass_mk, toLineBundleClass_mk, toLineBundleClass_mk,
    tensorProduct_lineBundle, LineBundleClass.mk_tensorProduct]

/-- Forgetting the rigidification carries the identity class to the identity line-bundle class. -/
@[simp]
lemma toLineBundleClass_one : toLineBundleClass (1 : RigidifiedLineBundleClass s) = 1 :=
  toLineBundleClass_trivial

/-- Forgetting the rigidification, as a homomorphism to the Picard group of `Y`. -/
def toLineBundleClassHom : RigidifiedLineBundleClass s →* LineBundleClass Y :=
  MonoidHom.mk' toLineBundleClass toLineBundleClass_mul

/-- The homomorphism `toLineBundleClassHom` forgets the rigidification. -/
@[simp]
lemma toLineBundleClassHom_apply (a : RigidifiedLineBundleClass s) :
    toLineBundleClassHom a = toLineBundleClass a :=
  (rfl)

/-- Forgetting the rigidification carries the inverse class to the inverse line-bundle class. -/
@[simp]
lemma toLineBundleClass_inv (a : RigidifiedLineBundleClass s) :
    toLineBundleClass a⁻¹ = (toLineBundleClass a)⁻¹ := by
  simpa only [toLineBundleClassHom_apply] using map_inv toLineBundleClassHom a

variable {T' Y' : Scheme.{u}} {s' : T' ⟶ Y'} {h : Y' ⟶ Y} {g : T' ⟶ T}

/-- Pulling back the rigidification of a tensor product along a commutative square agrees with
the tensor product of the pulled-back rigidifications, through the tensor comparison of the
pullback along `h`. -/
private lemma pullbackRigidification_tensorProduct (w : s' ≫ h = g ≫ s)
    (P Q : RigidifiedLineBundle s) :
    (pullbackRigidification w _ (tensorProduct P Q).rigidification).hom =
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback h).map
          (InvertibleSheaf.tensorProductObjIso P.lineBundle Q.lineBundle).hom ≫
        δ (Scheme.Modules.pullback h) P.lineBundle.obj Q.lineBundle.obj) ≫
        δ (Scheme.Modules.pullback s') _ _ ≫
        ((pullbackRigidification w _ P.rigidification).hom ⊗ₘ
          (pullbackRigidification w _ Q.rigidification).hom) ≫ (λ_ (𝟙_ T'.Modules)).hom := by
  have hn := (Scheme.Modules.pullbackComp s' h).hom.naturality
    (InvertibleSheaf.tensorProductObjIso P.lineBundle Q.lineBundle).hom
  rw [Functor.comp_map] at hn
  rw [pullbackRigidification_hom_eq_restrictRigidification,
    restrictRigidification_tensorProduct_hom, pullbackRigidification_hom_eq_restrictRigidification,
    pullbackRigidification_hom_eq_restrictRigidification, ← tensorHom_comp_tensorHom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← pullbackComp_hom_app_comp_δ_assoc, reassoc_of% hn]

/-- Pullback along a commutative square carries the tensor product of two rigidified line bundles
to the tensor product of their pullbacks, up to isomorphism. -/
lemma mk_pullback_tensorProduct (w : s' ≫ h = g ≫ s) (P Q : RigidifiedLineBundle s) :
    mk (RigidifiedLineBundle.pullback w (tensorProduct P Q)) =
      mk (tensorProduct (RigidifiedLineBundle.pullback w P)
        (RigidifiedLineBundle.pullback w Q)) := by
  refine mk_eq_mk_iff.mpr ⟨⟨(SheafOfModules.isInvertible Y').ι.mapIso
    (InvertibleSheaf.pullbackTensorProductIso h P.lineBundle Q.lineBundle), ?_⟩⟩
  rw [RigidifiedLineBundle.pullback_rigidification, pullbackRigidification_tensorProduct]
  -- The line bundles of the pulled-back rigidified line bundles are the pulled-back line bundles
  -- only after unfolding `RigidifiedLineBundle.pullback`, which `simp` does not do. So the
  -- identification of the tensor product with the monoidal one is cancelled by
  -- `pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom` in a lemma applied up to that
  -- unfolding, where the transports along `InvertibleSheaf.pullback_obj_obj`, which is `rfl`, are
  -- identities. The two sides then agree after unfolding the composite isomorphisms and the
  -- pulled-back rigidifications (`RigidifiedLineBundle.pullback_rigidification`).
  have hcancel {Z : T'.Modules} (R : (Scheme.Modules.pullback s').obj
      (((InvertibleSheaf.pullback h).obj P.lineBundle).obj ⊗
        ((InvertibleSheaf.pullback h).obj Q.lineBundle).obj) ⟶ Z) :
      (Scheme.Modules.pullback s').map
          (InvertibleSheaf.pullbackTensorProductIso h P.lineBundle Q.lineBundle).hom.hom ≫
        (Scheme.Modules.pullback s').map (InvertibleSheaf.tensorProductObjIso _ _).hom ≫ R =
          (Scheme.Modules.pullback s').map
            ((Scheme.Modules.pullback h).map
                (InvertibleSheaf.tensorProductObjIso P.lineBundle Q.lineBundle).hom ≫
              δ (Scheme.Modules.pullback h) P.lineBundle.obj Q.lineBundle.obj) ≫ R := by
    have h₁ : eqToHom (InvertibleSheaf.pullback_obj_obj h
        (InvertibleSheaf.tensorProduct P.lineBundle Q.lineBundle)) =
          𝟙 ((Scheme.Modules.pullback h).obj
            (InvertibleSheaf.tensorProduct P.lineBundle Q.lineBundle).obj) :=
      eqToHom_refl _ _
    have h₂ : (eqToHom (InvertibleSheaf.pullback_obj_obj h P.lineBundle).symm ⊗ₘ
        eqToHom (InvertibleSheaf.pullback_obj_obj h Q.lineBundle).symm) =
          𝟙 ((Scheme.Modules.pullback h).obj P.lineBundle.obj ⊗
            (Scheme.Modules.pullback h).obj Q.lineBundle.obj) := by
      have hP : eqToHom (InvertibleSheaf.pullback_obj_obj h P.lineBundle).symm =
          𝟙 ((Scheme.Modules.pullback h).obj P.lineBundle.obj) := eqToHom_refl _ _
      have hQ : eqToHom (InvertibleSheaf.pullback_obj_obj h Q.lineBundle).symm =
          𝟙 ((Scheme.Modules.pullback h).obj Q.lineBundle.obj) := eqToHom_refl _ _
      rw [hP, hQ]
      exact id_tensorHom_id _ _
    rw [← Functor.map_comp_assoc,
      InvertibleSheaf.pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom, h₁, h₂]
    refine congrArg (fun φ ↦ (Scheme.Modules.pullback s').map φ ≫ R) ?_
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.comp_id _))
  exact (hcancel _).trans rfl

/-- Pullback of classes of rigidified line bundles along a commutative square is compatible with
products. -/
@[simp]
lemma pullback_mul (w : s' ≫ h = g ≫ s) (a b : RigidifiedLineBundleClass s) :
    pullback w (a * b) = pullback w a * pullback w b := by
  obtain ⟨P, rfl⟩ := mk_surjective a
  obtain ⟨Q, rfl⟩ := mk_surjective b
  rw [mk_mul_mk, pullback_mk, pullback_mk, pullback_mk, mk_mul_mk, mk_pullback_tensorProduct]

/-- Pullback of classes of rigidified line bundles along a commutative square, as a group
homomorphism. -/
def pullbackHom (w : s' ≫ h = g ≫ s) :
    RigidifiedLineBundleClass s →* RigidifiedLineBundleClass s' :=
  MonoidHom.mk' (pullback w) (pullback_mul w)

/-- The homomorphism `pullbackHom w` is pullback of classes. -/
@[simp]
lemma pullbackHom_apply (w : s' ≫ h = g ≫ s) (a : RigidifiedLineBundleClass s) :
    pullbackHom w a = pullback w a :=
  (rfl)

/-- Pullback homomorphisms along two stacked squares compose to the pullback homomorphism along
the composite square. -/
lemma pullbackHom_comp {T'' Y'' : Scheme.{u}} {s'' : T'' ⟶ Y''} {h' : Y'' ⟶ Y'}
    {g' : T'' ⟶ T'} {h'' : Y'' ⟶ Y} {g'' : T'' ⟶ T} (hh : h' ≫ h = h'') (hg : g' ≫ g = g'')
    (w : s' ≫ h = g ≫ s) (w' : s'' ≫ h' = g' ≫ s') (w'' : s'' ≫ h'' = g'' ≫ s) :
    (pullbackHom w').comp (pullbackHom w) = pullbackHom w'' :=
  MonoidHom.ext (pullback_comp hh hg w w' w'')

/-- Pullback of classes of rigidified line bundles along a commutative square preserves the
identity class. -/
@[simp]
lemma pullback_one (w : s' ≫ h = g ≫ s) : pullback w (1 : RigidifiedLineBundleClass s) = 1 := by
  simpa only [pullbackHom_apply] using map_one (pullbackHom w)

/-- Pullback of classes of rigidified line bundles along a commutative square is compatible with
inverses. -/
@[simp]
lemma pullback_inv (w : s' ≫ h = g ≫ s) (a : RigidifiedLineBundleClass s) :
    pullback w a⁻¹ = (pullback w a)⁻¹ := by
  simpa only [pullbackHom_apply] using map_inv (pullbackHom w) a

end RigidifiedLineBundleClass

end

end AlgebraicGeometry

end TauCeti
