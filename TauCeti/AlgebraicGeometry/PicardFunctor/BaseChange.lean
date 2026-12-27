/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Adjunction.Representable
public import TauCeti.CategoryTheory.Sites.CoverLifting

/-!
# Base change of the relative Picard presheaf and fppf sheaf

Let `f : X ⟶ S` be a morphism of schemes and `g : S' ⟶ S` a morphism of bases, with base change
`f' : X' = S' ×_S X ⟶ S'` (`pullback.fst g f`). A scheme `T` over `S'` is a scheme over `S`
through `g` (`Over.map g`), and the two base changes of `X` agree:
`T ×_{S'} X' = T ×_{S'} (S' ×_S X) ≅ T ×_S X` (`pullbackRightPullbackFstIso`), compatibly with
the projections to `T`. Pullback along this isomorphism identifies `Pic(T ×_{S'} X') / Pic(T)`
with `Pic(T ×_S X) / Pic(T)`, naturally in `T`. So the relative Picard presheaf of `f'` is the
restriction of the relative Picard presheaf of `f` to schemes over `S'`
(`relativePicardPresheafBaseChangeIso`). Since restriction along `Over.map g` commutes with fppf
sheafification, the same holds for the relative Picard fppf sheaves
(`relativePicardFppfSheafBaseChangeIso`).

When `f` has a section `x₀`, its base change `x₀' : S' ⟶ X'` is a section of `f'`, and the
same holds for the rigidified Picard functors (`rigidifiedPicardFunctorBaseChangeIso`). The
restriction functor `Over.map g` is left adjoint to `Over.pullback g`, so if an `S`-scheme `P`
represents the rigidified Picard functor of `(X, x₀)`, then `P_{S'} = P ×_S S'` represents that
of `(X', x₀')` (`rigidifiedPicardFunctorBaseChangeRepresentableBy`). In particular, for a
pointed scheme over a field `k` and a field extension `K` of `k`, the base change to `K` of a
`k`-scheme representing its rigidified Picard functor represents that of its base change to `K`.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardPresheafBaseChangeIso`: the relative Picard presheaf
  of `S' ×_S X ⟶ S'` is the relative Picard presheaf of `X ⟶ S` restricted along
  `Over.map g`;
* `TauCeti.AlgebraicGeometry.relativePicardAddPresheafBaseChangeIso`: the same in additive
  notation;
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafBaseChangeIso`: the same for the relative
  Picard fppf sheaves; on the class of a line bundle it is the class of its pullback
  (`relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk`);
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafTypeBaseChangeIso`: the underlying
  comparison of type-valued presheaves;
* `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorBaseChangeIso`: the same for the rigidified
  Picard functors, with the base-changed section; it is pullback of rigidified classes
  (`rigidifiedPicardFunctorBaseChangeIso_hom_app_apply`);
* `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorBaseChangeRepresentableBy`,
  `TauCeti.AlgebraicGeometry.isRepresentable_rigidifiedPicardFunctor_baseChange`: a representing
  scheme of the rigidified Picard functor base changes to a representing scheme.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.1.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

/-- Pullback along `T ×_S X ≅ T ×_{S'} (S' ×_S X)` identifies the line-bundle classes pulled back
from `T` on both sides. -/
private lemma range_pullbackHom_baseChange (T : Over S') :
    (LineBundleClass.pullbackHom (pullback.fst T.hom (pullback.fst g f))).range.map
        (LineBundleClass.pullbackHom (pullbackRightPullbackFstIso g f T.hom).inv) =
      (LineBundleClass.pullbackHom (pullback.fst (T.hom ≫ g) f)).range := by
  rw [MonoidHom.map_range, LineBundleClass.pullbackHom_comp, pullbackRightPullbackFstIso_inv_fst]

/-- The component at `T` of `relativePicardPresheafBaseChangeIso`: pullback along
`T ×_S X ≅ T ×_{S'} (S' ×_S X)` on `Pic(-) / Pic(T)`. -/
private def relativePicardBaseChangeMulEquiv (T : Over S') :
    LineBundleClass (pullback T.hom (pullback.fst g f)) ⧸
        (LineBundleClass.pullbackHom (pullback.fst T.hom (pullback.fst g f))).range ≃*
      LineBundleClass (pullback (T.hom ≫ g) f) ⧸
        (LineBundleClass.pullbackHom (pullback.fst (T.hom ≫ g) f)).range :=
  QuotientGroup.congr _ _
    (MonoidHom.toMulEquiv
      (LineBundleClass.pullbackHom (pullbackRightPullbackFstIso g f T.hom).inv)
      (LineBundleClass.pullbackHom (pullbackRightPullbackFstIso g f T.hom).hom)
      (by rw [LineBundleClass.pullbackHom_comp, Iso.hom_inv_id, LineBundleClass.pullbackHom_id])
      (by rw [LineBundleClass.pullbackHom_comp, Iso.inv_hom_id, LineBundleClass.pullbackHom_id]))
    (range_pullbackHom_baseChange f g T)

private lemma relativePicardBaseChangeMulEquiv_mk (T : Over S')
    (a : LineBundleClass (pullback T.hom (pullback.fst g f))) :
    relativePicardBaseChangeMulEquiv f g T (QuotientGroup.mk a) =
      QuotientGroup.mk (LineBundleClass.pullback (pullbackRightPullbackFstIso g f T.hom).inv a) :=
  (QuotientGroup.congr_mk _ _ _ _ a).trans
    (congrArg QuotientGroup.mk (LineBundleClass.pullbackHom_apply _ a))

/-- Pullback along `T ×_S X ≅ T ×_{S'} (S' ×_S X)` commutes with the pullbacks along morphisms
`T ⟶ T'` of schemes over `S'`. -/
private lemma relativePicardBaseChangeMulEquiv_naturality {T T' : (Over S')ᵒᵖ} (φ : T ⟶ T')
    (a : LineBundleClass (pullback T.unop.hom (pullback.fst g f))) :
    relativePicardBaseChangeMulEquiv f g T'.unop
        ((relativePicardPresheaf (pullback.fst g f)).map φ (QuotientGroup.mk a)) =
      (relativePicardPresheaf f).map ((Over.map g).op.map φ)
        (relativePicardBaseChangeMulEquiv f g T.unop (QuotientGroup.mk a)) := by
  rw [relativePicardPresheaf_map_mk, relativePicardBaseChangeMulEquiv_mk,
    relativePicardBaseChangeMulEquiv_mk, relativePicardPresheaf_map_mk,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  congr 2
  exact Over.pullbackRightPullbackFstIso_inv_comp_pullback_map f g φ.unop

/-- **Base change of the relative Picard presheaf.** For `f : X ⟶ S` and `g : S' ⟶ S`, the
relative Picard presheaf `T ↦ Pic(T ×_{S'} X') / Pic(T)` of the base change
`X' = S' ×_S X ⟶ S'` is the relative Picard presheaf `T ↦ Pic(T ×_S X) / Pic(T)` of `f`,
restricted to schemes over `S'` along `Over.map g`. The isomorphism is pullback along
`T ×_S X ≅ T ×_{S'} X'` (`relativePicardPresheafBaseChangeIso_hom_app_mk`). -/
def relativePicardPresheafBaseChangeIso :
    relativePicardPresheaf (pullback.fst g f) ≅ (Over.map g).op ⋙ relativePicardPresheaf f :=
  NatIso.ofComponents (fun T ↦ (relativePicardBaseChangeMulEquiv f g T.unop).toCommGrpIso) (by
    intro T T' φ
    ext c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    -- The components are typed on the carriers, which the functors' objects only unfold to at
    -- default transparency, so the rewriting lemmas for `MulEquiv.toCommGrpIso` do not apply;
    -- `exact` checks the unfolding at default transparency.
    exact relativePicardBaseChangeMulEquiv_naturality f g φ a)

/-- `relativePicardPresheafBaseChangeIso` sends the class of a line bundle on `T ×_{S'} X'` to
the class of its pullback along `T ×_S X ≅ T ×_{S'} X'`. -/
-- Not `@[simp]`: `simp` rewrites the codomain `((Over.map g).op ⋙ _).obj T` inside the type of the
-- coercion by `Functor.comp_obj`, after which this left-hand side no longer matches.
lemma relativePicardPresheafBaseChangeIso_hom_app_mk (T : (Over S')ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom (pullback.fst g f))) :
    (relativePicardPresheafBaseChangeIso f g).hom.app T (QuotientGroup.mk a) =
      (QuotientGroup.mk
          (LineBundleClass.pullback (pullbackRightPullbackFstIso g f T.unop.hom).inv a) :
        (relativePicardPresheaf f).obj (Opposite.op ((Over.map g).obj T.unop))) :=
  -- As in `relativePicardPresheafBaseChangeIso`, the component is
  -- `relativePicardBaseChangeMulEquiv` only after unfolding at default transparency.
  relativePicardBaseChangeMulEquiv_mk f g T.unop a

/-- **Base change of the additive relative Picard presheaf**: `relativePicardPresheafBaseChangeIso`
in additive notation. It is the presheaf comparison sheafified by
`relativePicardFppfSheafBaseChangeIso`. -/
def relativePicardAddPresheafBaseChangeIso :
    relativePicardAddPresheaf (pullback.fst g f) ≅ (Over.map g).op ⋙ relativePicardAddPresheaf f :=
  eqToIso (relativePicardAddPresheaf_eq _) ≪≫
    Functor.isoWhiskerRight (relativePicardPresheafBaseChangeIso f g) CommGrpCat.toAddCommGrp ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Over.map g).op (eqToIso (relativePicardAddPresheaf_eq f).symm)

/-- The additive comparison is the multiplicative comparison transported along the
additive presheaf identifications. -/
theorem relativePicardAddPresheafBaseChangeIso_hom_def :
    (relativePicardAddPresheafBaseChangeIso f g).hom =
      eqToHom (relativePicardAddPresheaf_eq _) ≫
        Functor.whiskerRight (relativePicardPresheafBaseChangeIso f g).hom
          CommGrpCat.toAddCommGrp ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (Over.map g).op (eqToHom (relativePicardAddPresheaf_eq f).symm) := by
  simp only [relativePicardAddPresheafBaseChangeIso, Iso.trans_hom, eqToIso.hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]

/-- `relativePicardAddPresheafBaseChangeIso` sends the class of a line bundle on `T ×_{S'} X'` to
the class of its pullback along `T ×_S X ≅ T ×_{S'} X'`. -/
lemma relativePicardAddPresheafBaseChangeIso_hom_app_mk (T : (Over S')ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom (pullback.fst g f))) :
    (relativePicardAddPresheafBaseChangeIso f g).hom.app T
        (relativePicardAddPresheafMk (pullback.fst g f) T a) =
      relativePicardAddPresheafMk f ((Over.map g).op.obj T)
        (LineBundleClass.pullback (pullbackRightPullbackFstIso g f T.unop.hom).inv a) := by
  rw [relativePicardAddPresheafMk_eq f]
  simp only [relativePicardAddPresheafBaseChangeIso, Iso.trans_hom, eqToIso.hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    ConcreteCategory.comp_apply, relativePicardAddPresheaf_eqToHom_app_mk]
  -- The identity component and the image of the multiplicative comparison under
  -- `CommGrpCat.toAddCommGrp` act on `Additive.ofMul` by definition.
  exact congrArg _
    (congrArg Additive.ofMul (relativePicardPresheafBaseChangeIso_hom_app_mk f g T a))

/-- **Base change of the relative Picard fppf sheaf.** For `f : X ⟶ S` and `g : S' ⟶ S`, the
relative Picard fppf sheaf of the base change `S' ×_S X ⟶ S'` is the relative Picard fppf sheaf
of `f` restricted to schemes over `S'` along `Over.map g`. It is the base change comparison of
the relative Picard presheaves (`relativePicardPresheafBaseChangeIso`) after sheafification, as
restriction along `Over.map g` commutes with fppf sheafification. -/
def relativePicardFppfSheafBaseChangeIso :
    relativePicardFppfSheaf (pullback.fst g f) ≅
      (Over.map g).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S) |>.obj
          (relativePicardFppfSheaf f) :=
  eqToIso (relativePicardFppfSheaf_eq _) ≪≫
    (presheafToSheaf _ _).mapIso (relativePicardAddPresheafBaseChangeIso f g) ≪≫
    ((Over.map g).pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u + 1}
      (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).app
        (relativePicardAddPresheaf f) ≪≫
    ((Over.map g).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).mapIso
        (eqToIso (relativePicardFppfSheaf_eq f).symm)

/-- Base change of the relative Picard fppf sheaf on underlying types. -/
def relativePicardFppfSheafTypeBaseChangeIso :
    (relativePicardFppfSheaf (pullback.fst g f)).obj ⋙ forget AddCommGrpCat ≅
      (Over.map g).op ⋙ ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat) :=
  Functor.isoWhiskerRight
    ((sheafToPresheaf _ _).mapIso (relativePicardFppfSheafBaseChangeIso f g)) _ ≪≫
    Functor.associator _ _ _

/-- The forward comparison on types applies the forward sheaf comparison to a section. -/
@[simp↓]
theorem relativePicardFppfSheafTypeBaseChangeIso_hom_app {T : (Over S')ᵒᵖ}
    (σ : (relativePicardFppfSheaf (pullback.fst g f)).obj.obj T) :
    (relativePicardFppfSheafTypeBaseChangeIso f g).hom.app T σ =
      (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T σ := (rfl)

/-- The inverse comparison on types applies the inverse sheaf comparison to a section. -/
@[simp↓]
theorem relativePicardFppfSheafTypeBaseChangeIso_inv_app {T : (Over S')ᵒᵖ}
    (σ : (relativePicardFppfSheaf f).obj.obj ((Over.map g).op.obj T)) :
    (relativePicardFppfSheafTypeBaseChangeIso f g).inv.app T σ =
      (relativePicardFppfSheafBaseChangeIso f g).inv.hom.app T σ := (rfl)

/-- After identifying the source with its sheafification, the comparison is the sheafified
presheaf comparison followed by the pushforward comparison and the target identification. -/
private theorem relativePicardFppfSheafBaseChangeIso_hom_eq :
    eqToHom (relativePicardFppfSheaf_obj (pullback.fst g f)).symm ≫
        (relativePicardFppfSheafBaseChangeIso f g).hom.hom =
      sheafifyMap (Scheme.fppfTopology.over S') (relativePicardAddPresheafBaseChangeIso f g).hom ≫
        (((Over.map g).pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u + 1}
          (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).hom.app
            (relativePicardAddPresheaf f)).hom ≫
        Functor.whiskerLeft (Over.map g).op (eqToHom (relativePicardFppfSheaf_obj f).symm) := by
  simp only [relativePicardFppfSheafBaseChangeIso, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, ObjectProperty.FullSubcategory.comp_hom]
  simp only [← ObjectProperty.ι_map, eqToHom_map, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, sheafifyMap]
  congr 2
  exact (eqToHom_map ((Functor.whiskeringLeft _ _ _).obj (Over.map g).op) _).symm

/-- The sheaf comparison sends the image of a relative Picard class to the image of its
base-change comparison. -/
@[reassoc (attr := simp)]
theorem relativePicardToFppfSheaf_comp_baseChangeIso_hom :
    relativePicardToFppfSheaf (pullback.fst g f) ≫
        (relativePicardFppfSheafBaseChangeIso f g).hom.hom =
      (relativePicardAddPresheafBaseChangeIso f g).hom ≫
        Functor.whiskerLeft (Over.map g).op (relativePicardToFppfSheaf f) := by
  rw [relativePicardToFppfSheaf_eq, Category.assoc, relativePicardFppfSheafBaseChangeIso_hom_eq,
    relativePicardToFppfSheaf_eq, Functor.whiskerLeft_comp]
  -- The underlying presheaf of the pushforward sheaf is `(Over.map g).op ⋙ _` only after
  -- unfolding `sheafPushforwardContinuous`, so the compatibility applies by `exact`, not `rw`.
  exact Functor.toSheafify_comp_sheafifyMap_comp_sheafificationCompatibility_hom_assoc _ _ _ _ _ _

/-- On the class of a line bundle on `T ×_{S'} X'`, the sheaf comparison is the class of its
pullback along `T ×_S X ≅ T ×_{S'} X'`. -/
@[simp]
theorem relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk {T : (Over S')ᵒᵖ}
    (a : LineBundleClass (pullback T.unop.hom (pullback.fst g f))) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T
        ((relativePicardToFppfSheaf (pullback.fst g f)).app T
          (relativePicardAddPresheafMk (pullback.fst g f) T a)) =
      (relativePicardToFppfSheaf f).app ((Over.map g).op.obj T)
        (relativePicardAddPresheafMk f ((Over.map g).op.obj T)
          (LineBundleClass.pullback (pullbackRightPullbackFstIso g f T.unop.hom).inv a)) := by
  rw [← relativePicardAddPresheafBaseChangeIso_hom_app_mk]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (relativePicardToFppfSheaf_comp_baseChangeIso_hom f g) T) _

variable (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- **Base change of the rigidified Picard functor.** For a section `x₀` of `f : X ⟶ S` and
`g : S' ⟶ S`, the rigidified Picard functor of the base change `X' = S' ×_S X ⟶ S'` with the
base-changed section `x₀' : S' ⟶ X'` is the rigidified Picard functor of `(X, x₀)` restricted to
schemes over `S'` along `Over.map g`. -/
def rigidifiedPicardFunctorBaseChangeIso :
    rigidifiedPicardFunctor (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
        (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) ≅
      (Over.map g).op ⋙ rigidifiedPicardFunctor f x₀ hx₀ :=
  rigidifiedPicardFunctorIso _ _ _ ≪≫ relativePicardPresheafBaseChangeIso f g ≪≫
    Functor.isoWhiskerLeft (Over.map g).op (rigidifiedPicardFunctorIso f x₀ hx₀).symm

/-- Under the comparison with the relative Picard presheaf, rigidified base change is
relative Picard base change. -/
@[reassoc]
theorem rigidifiedPicardFunctorBaseChangeIso_hom_comp_whiskerLeft_iso_hom :
    (rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).hom ≫
      Functor.whiskerLeft (Over.map g).op (rigidifiedPicardFunctorIso f x₀ hx₀).hom =
        (rigidifiedPicardFunctorIso _ _ _).hom ≫ (relativePicardPresheafBaseChangeIso f g).hom := by
  simp [rigidifiedPicardFunctorBaseChangeIso, ← Functor.whiskerLeft_comp]

/-- Under the comparison with the relative Picard presheaf, the base change isomorphism of the
rigidified Picard functors is pullback of underlying line bundles. -/
private lemma rigidifiedPicardFunctorIso_hom_app_baseChangeIso_hom_app (T : (Over S')ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection (pullback.fst g f)
      (baseChangeSection f x₀ hx₀ (Over.mk g)) (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
        T.unop)) :
    (rigidifiedPicardFunctorIso f x₀ hx₀).hom.app (Opposite.op ((Over.map g).obj T.unop))
        ((rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).hom.app T a) =
      (QuotientGroup.mk (LineBundleClass.pullback (pullbackRightPullbackFstIso g f T.unop.hom).inv
          (RigidifiedLineBundleClass.toLineBundleClass a)) :
        (relativePicardPresheaf f).obj (Opposite.op ((Over.map g).obj T.unop))) := by
  have h := rigidifiedPicardFunctorBaseChangeIso_hom_comp_whiskerLeft_iso_hom f g x₀ hx₀
  -- Both sides are elements of the carriers, which the functors' objects only unfold to at
  -- default transparency, so the composites are compared by `refine` and `exact`.
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h T) a).trans ?_
  exact (congrArg (ConcreteCategory.hom ((relativePicardPresheafBaseChangeIso f g).hom.app T))
    (rigidifiedPicardFunctorIso_hom_app_apply _ _ _ T a)).trans
      (relativePicardPresheafBaseChangeIso_hom_app_mk f g T _)

/-- `rigidifiedPicardFunctorBaseChangeIso` is pullback of rigidified line-bundle classes along
`T ×_S X ≅ T ×_{S'} X'`, which carries the base-changed section of `X'` to that of `X`. -/
-- Not `@[simp]`, for the reason given at `relativePicardPresheafBaseChangeIso_hom_app_mk`.
lemma rigidifiedPicardFunctorBaseChangeIso_hom_app_apply (T : (Over S')ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection (pullback.fst g f)
      (baseChangeSection f x₀ hx₀ (Over.mk g)) (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
        T.unop)) :
    (rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).hom.app T a =
      RigidifiedLineBundleClass.pullback
        (baseChangeSection_comp_pullbackRightPullbackFstIso_inv f x₀ hx₀ g T.unop) a := by
  apply (Iso.commGroupIsoToMulEquiv
    ((rigidifiedPicardFunctorIso f x₀ hx₀).app (Opposite.op ((Over.map g).obj T.unop)))).injective
  refine (rigidifiedPicardFunctorIso_hom_app_baseChangeIso_hom_app f g x₀ hx₀ T a).trans ?_
  -- As above, the carriers only unfold to rigidified classes at default transparency.
  exact (congrArg QuotientGroup.mk
    (RigidifiedLineBundleClass.toLineBundleClass_pullback _ a)).symm.trans
      (rigidifiedPicardFunctorIso_hom_app_apply f x₀ hx₀ _ _).symm

/-- **A representing scheme of the rigidified Picard functor base changes to a representing
scheme.** If the `S`-scheme `P` represents the rigidified Picard functor of `(X, x₀)`, then
`P_{S'} = P ×_S S'` represents the rigidified Picard functor of the base change
`(S' ×_S X, x₀')` over `S'`. -/
def rigidifiedPicardFunctorBaseChangeRepresentableBy {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    (rigidifiedPicardFunctor (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
        (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) ⋙ forget CommGrpCat).RepresentableBy
      ((Over.pullback g).obj P) :=
  (Over.mapPullbackAdj g).representableByCompOfIso
    (rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀) e

/-- If the rigidified Picard functor of `(X, x₀)` is representable, so is that of its base change
along any `g : S' ⟶ S`. -/
theorem isRepresentable_rigidifiedPicardFunctor_baseChange
    [(rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).IsRepresentable] :
    (rigidifiedPicardFunctor (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
        (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) ⋙ forget CommGrpCat).IsRepresentable :=
  (rigidifiedPicardFunctorBaseChangeRepresentableBy f g x₀ hx₀
    (Functor.representableBy _)).isRepresentable

end

end AlgebraicGeometry

end TauCeti
