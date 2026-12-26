/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# The rigidified Picard functor

Let `f : X ⟶ S` be a morphism of schemes with a section `x₀ : S ⟶ X`. For a scheme `T` over `S`,
the base change `X_T = T ×_S X` of `X` has the section `x₀_T : T ⟶ X_T` induced by `x₀`. The
*rigidified Picard functor* of `(X, x₀)` sends `T` to the set of isomorphism classes of line
bundles on `X_T` rigidified along `x₀_T`: line bundles `L` on `X_T` together with a trivialization
`x₀_T^* L ≅ 𝒪_T`, up to isomorphisms of line bundles respecting the trivializations. These classes
form a commutative group under tensor product
(`TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct`), and a morphism `T' ⟶ T` over
`S` acts by the group homomorphism of pullback along the induced morphism `X_{T'} ⟶ X_T`.

The rigidification is how the section `x₀` enters the construction of the Picard scheme: when
`f_* 𝒪_X = 𝒪_S` holds universally, a rigidified line bundle has no automorphisms other than the
identity, and for every section the rigidified functor is the relative Picard presheaf
`T ↦ Pic(X_T) / Pic(T)`. The first statement is the rigidity theorem
`TauCeti.AlgebraicGeometry.RigidifiedLineBundle.autSubgroup_eq_bot_iff` of the separate module
`TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms`, which this file does not import;
it identifies the automorphisms of a rigidified line bundle with the kernel of the pullback of
global units along the section. The second statement is
`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorIso` of the module
`TauCeti.AlgebraicGeometry.PicardFunctor.Relative`; this file constructs the functor and its
pullback along morphisms of pointed schemes.

The functor is contravariant in the pointed scheme: a morphism `h : X ⟶ Y` over `S` carrying a
section `x₀` of `X` to a section `y₀` of `Y` induces pullback of rigidified line bundles along
every `h_T : X_T ⟶ Y_T`, a morphism of presheaves of commutative groups from the rigidified
Picard functor of `(Y, y₀)` to that of `(X, x₀)`. For a homomorphism of abelian schemes,
restricting this morphism to the identity components gives the dual homomorphism once those are
represented.

## Main declarations

* `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor`: the rigidified Picard functor
  `(Over S)ᵒᵖ ⥤ CommGrpCat`, with `rigidifiedPicardFunctor_map_apply` computing its action on
  classes and `rigidifiedPicardFunctor_map_mk` on representatives.
* `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorPullback`: pullback along a morphism of
  pointed schemes over `S`, with `rigidifiedPicardFunctorPullback_app_mk` computing pullback on
  representatives, and `rigidifiedPicardFunctorPullback_id` and
  `rigidifiedPicardFunctorPullback_comp` giving the functoriality laws.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.1.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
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

section Functor

variable {S X : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- Successive pullbacks of a rigidified line bundle along parameter maps agree with
pullback along their composite. -/
def rigidifiedParameterPullbackCompIso {T U V : Over S} (a : T ⟶ U) (b : U ⟶ V)
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ V)) :
    RigidifiedIso ((P.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ b)).pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ a))
      (P.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ (a ≫ b))) := by
  have hcomp : ((Over.pullback f).map (a ≫ b)).left =
      ((Over.pullback f).map a).left ≫ ((Over.pullback f).map b).left :=
    (Over.pullback f ⋙ Over.forget X).map_comp a b
  have h := baseChangeSection_comp_pullback_map f x₀ hx₀ (a ≫ b)
  have hh : baseChangeSection f x₀ hx₀ T ≫
      (((Over.pullback f).map a).left ≫ ((Over.pullback f).map b).left) =
      (a.left ≫ b.left) ≫ baseChangeSection f x₀ hx₀ V := by
    rw [← hcomp]
    exact h
  exact (RigidifiedIso.pullbackComp (baseChangeSection_comp_pullback_map f x₀ hx₀ b)
    (baseChangeSection_comp_pullback_map f x₀ hx₀ a) hh P).trans
    (RigidifiedIso.pullbackCongr hcomp.symm hh h P)

/-- The underlying module isomorphism of rigidified parameter pullback composition. -/
@[simp]
theorem rigidifiedParameterPullbackCompIso_iso {T U V : Over S} (a : T ⟶ U) (b : U ⟶ V)
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ V)) :
    (rigidifiedParameterPullbackCompIso f x₀ hx₀ a b P).iso =
      (Scheme.Modules.pullbackComp ((Over.pullback f).map a).left
        ((Over.pullback f).map b).left).app P.lineBundle.obj ≪≫
      (Scheme.Modules.pullbackCongr ((Over.pullback f ⋙ Over.forget X).map_comp a b).symm).app
        P.lineBundle.obj := by
  rw [rigidifiedParameterPullbackCompIso, RigidifiedIso.trans_iso,
    RigidifiedIso.pullbackComp_iso, RigidifiedIso.pullbackCongr_iso]
  rfl

/-- The **rigidified Picard functor** of a morphism `f : X ⟶ S` with a section `x₀`: it sends a
scheme `T` over `S` to the commutative group, under tensor product, of isomorphism classes of line
bundles on `X_T = T ×_S X` rigidified along the base-changed section `x₀_T`, and a morphism over `S`
to pullback along the induced morphism of base changes. -/
-- Expose the object type so the functor's action can be stated directly on rigidified classes.
@[expose]
def rigidifiedPicardFunctor : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj T := CommGrpCat.of (RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop))
  map φ := CommGrpCat.ofHom <| RigidifiedLineBundleClass.pullbackHom
    (baseChangeSection_comp_pullback_map f x₀ hx₀ φ.unop)
  map_id T := by
    ext a
    simpa using RigidifiedLineBundleClass.pullback_id (by simp) (by simp) _ a
  map_comp φ ψ := by
    ext a
    simp only [CommGrpCat.hom_comp, CommGrpCat.hom_ofHom, MonoidHom.coe_comp,
      Function.comp_apply, RigidifiedLineBundleClass.pullbackHom_apply]
    refine (RigidifiedLineBundleClass.pullback_comp ?_ (by simp) _ _ _ a).symm
    rw [← Over.comp_left, ← Functor.map_comp, ← unop_comp]

/-- The value of the rigidified Picard functor at `T` is the group of classes of line bundles on
`X_T` rigidified along the base-changed section. -/
lemma rigidifiedPicardFunctor_obj (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardFunctor f x₀ hx₀).obj T =
      CommGrpCat.of (RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :=
  rfl

/-- The rigidified Picard functor acts by pullback along the induced map of base changes. -/
@[simp]
lemma rigidifiedPicardFunctor_map_apply {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    (rigidifiedPicardFunctor f x₀ hx₀).map φ a = RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ φ.unop) a :=
  RigidifiedLineBundleClass.pullbackHom_apply _ a

/-- The rigidified Picard functor acts on the class of a rigidified line bundle by pulling it
back along the induced morphism of base changes. -/
lemma rigidifiedPicardFunctor_map_mk {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T.unop)) :
    (rigidifiedPicardFunctor f x₀ hx₀).map φ (RigidifiedLineBundleClass.mk P) =
      RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_pullback_map f x₀ hx₀ φ.unop) P) := by
  rw [rigidifiedPicardFunctor_map_apply]
  exact RigidifiedLineBundleClass.pullback_mk _ P

end Functor

section Pullback

open MonoidalCategory

variable {S : Scheme.{u}} {X Y Z : Over S} {x₀ : S ⟶ X.left} {y₀ : S ⟶ Y.left}
  {z₀ : S ⟶ Z.left} (hx₀ : x₀ ≫ X.hom = 𝟙 S) (hy₀ : y₀ ≫ Y.hom = 𝟙 S) (hz₀ : z₀ ≫ Z.hom = 𝟙 S)

/-- Pullback along `h_T` commutes with restriction of the test scheme. -/
private lemma pullback_rigidifiedPicardFunctor_map (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass (baseChangeSection Y.hom y₀ hy₀ T.unop)) :
    RigidifiedLineBundleClass.pullbackHom
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T'.unop).trans
          (Category.id_comp _).symm)
        ((rigidifiedPicardFunctor Y.hom y₀ hy₀).map φ a) =
      (rigidifiedPicardFunctor X.hom x₀ hx₀).map φ (RigidifiedLineBundleClass.pullbackHom
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans
          (Category.id_comp _).symm) a) := by
  -- Both sides are pullback along the composite square `X_{T'} ⟶ Y_{T'} ⟶ Y_T`.
  have hcomp : ((Over.pullback X.hom).map φ.unop).left ≫ (T.unop ◁ h).left =
      (T'.unop ◁ h).left ≫ ((Over.pullback Y.hom).map φ.unop).left := by
    apply pullback.hom_ext <;> simp
  simp only [RigidifiedLineBundleClass.pullbackHom_apply, rigidifiedPicardFunctor_map_apply]
  exact (RigidifiedLineBundleClass.pullback_comp rfl rfl _ _ (by
      rw [baseChangeSection_comp_whiskerLeft_left_assoc hx₀ hy₀ h hxy,
        baseChangeSection_comp_pullback_map, Category.id_comp]) a).trans
    (RigidifiedLineBundleClass.pullback_comp hcomp
      ((Category.comp_id _).trans (Category.id_comp _).symm) _ _ _ a).symm

/-- **Pullback of rigidified Picard functors.** A morphism `h : X ⟶ Y` over `S` carrying the
section `x₀` to the section `y₀` induces, on every scheme `T` over `S`, pullback of rigidified
line bundles along `h_T : X_T ⟶ Y_T`. These maps form a morphism of presheaves of commutative
groups from the rigidified Picard functor of `(Y, y₀)` to that of `(X, x₀)`.

For a homomorphism of abelian schemes, pointed by their zero sections, this is the morphism of
rigidified Picard functors whose restriction to the identity components is the dual
homomorphism. -/
def rigidifiedPicardFunctorPullback (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀) :
    rigidifiedPicardFunctor Y.hom y₀ hy₀ ⟶ rigidifiedPicardFunctor X.hom x₀ hx₀ where
  app T := CommGrpCat.ofHom <| RigidifiedLineBundleClass.pullbackHom
    ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans (Category.id_comp _).symm)
  naturality T T' φ := by
    ext a
    exact pullback_rigidifiedPicardFunctor_map hx₀ hy₀ h hxy φ a

/-- The component of pullback of rigidified Picard functors at `T` is pullback of rigidified
classes along `h_T : X_T ⟶ Y_T`, as a group homomorphism. -/
lemma rigidifiedPicardFunctorPullback_app (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀)
    (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy).app T =
      CommGrpCat.ofHom (RigidifiedLineBundleClass.pullbackHom
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans
          (Category.id_comp _).symm)) :=
  (rfl)

/-- On the classes over `T`, pullback of rigidified Picard functors is pullback of rigidified
classes along `h_T : X_T ⟶ Y_T`. -/
@[simp]
lemma rigidifiedPicardFunctorPullback_app_apply (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀)
    (T : (Over S)ᵒᵖ) (a : RigidifiedLineBundleClass (baseChangeSection Y.hom y₀ hy₀ T.unop)) :
    (rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy).app T a =
      RigidifiedLineBundleClass.pullback
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans
          (Category.id_comp _).symm) a :=
  RigidifiedLineBundleClass.pullbackHom_apply _ a

/-- The pullback of the class of a rigidified line bundle along a pointed morphism is the
class of the pulled-back rigidified line bundle. -/
lemma rigidifiedPicardFunctorPullback_app_mk (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀)
    (T : (Over S)ᵒᵖ) (L : RigidifiedLineBundle (baseChangeSection Y.hom y₀ hy₀ T.unop)) :
    (rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy).app T (RigidifiedLineBundleClass.mk L) =
      RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans
          (Category.id_comp _).symm) L) := by
  rw [rigidifiedPicardFunctorPullback_app_apply, RigidifiedLineBundleClass.pullback_mk]

/-- Pullback along the identity is the identity of the rigidified Picard functor. -/
@[simp]
lemma rigidifiedPicardFunctorPullback_id :
    rigidifiedPicardFunctorPullback hx₀ hx₀ (𝟙 X) (Category.comp_id x₀) =
      𝟙 (rigidifiedPicardFunctor X.hom x₀ hx₀) := by
  refine NatTrans.ext (funext fun T ↦ ?_)
  rw [rigidifiedPicardFunctorPullback_app, NatTrans.id_app]
  refine CommGrpCat.hom_ext (MonoidHom.ext fun a ↦ ?_)
  rw [CommGrpCat.hom_ofHom, RigidifiedLineBundleClass.pullbackHom_apply]
  exact RigidifiedLineBundleClass.pullback_id (by simp) rfl _ a

/-- Pullback of rigidified Picard functors reverses composition of pointed morphisms. -/
@[reassoc]
lemma rigidifiedPicardFunctorPullback_comp (h : X ⟶ Y) (k : Y ⟶ Z) (hxy : x₀ ≫ h.left = y₀)
    (hyz : y₀ ≫ k.left = z₀) :
    rigidifiedPicardFunctorPullback hx₀ hz₀ (h ≫ k)
        (by rw [Over.comp_left, ← Category.assoc, hxy, hyz]) =
      rigidifiedPicardFunctorPullback hy₀ hz₀ k hyz ≫
        rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy := by
  refine NatTrans.ext (funext fun T ↦ ?_)
  rw [NatTrans.comp_app, rigidifiedPicardFunctorPullback_app, rigidifiedPicardFunctorPullback_app,
    rigidifiedPicardFunctorPullback_app]
  -- `ofHom f ≫ ofHom g` is `ofHom (g.comp f)` by definition; the middle object is the value of
  -- the functor, which unfolds to the class group only at default transparency.
  exact congrArg CommGrpCat.ofHom
    (RigidifiedLineBundleClass.pullbackHom_comp (by simp) (Category.id_comp _) _ _ _).symm

end Pullback

end

end AlgebraicGeometry

end TauCeti
