/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# The relative Picard presheaf and the rigidified Picard functor

Let `f : X ⟶ S` be a morphism of schemes. The *relative Picard presheaf* of `f` sends a scheme `T`
over `S` to the quotient `Pic(X_T) / Pic(T)` of the Picard group of the base change
`X_T = T ×_S X` by the line-bundle classes pulled back from `T`, and a morphism `T' ⟶ T` over `S`
to pullback along the induced morphism `X_{T'} ⟶ X_T`. The relative Picard functor `Pic_{X/S}`
is its sheafification for the fppf (or étale) topology.

When `f` has a section `x₀`, the presheaf `T ↦ Pic(X_T) / Pic(T)` is already the rigidified Picard
functor: forgetting the rigidification is a natural bijection from the classes of line bundles on
`X_T` rigidified along the base-changed section `x₀_T` onto `Pic(X_T) / Pic(T)`. Pointwise this is
a statement about any section `s` of a morphism `p : Y ⟶ T`: forgetting the rigidification is
injective on classes rigidified along `s`, with image the kernel of `s^* : Pic(Y) → Pic(T)`, and
`p^*` splits `s^*`, so that this kernel maps isomorphically onto `Pic(Y) / p^* Pic(T)`
(`TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.mk_toLineBundleClass_bijective`). No
hypothesis on `f` beyond the existence of the section is needed.

The bijection respects the group laws. Rigidified line bundles form a group under tensor product
(`TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct`), pullback of rigidified classes
is a group homomorphism, and forgetting the rigidification is a group homomorphism, so the
rigidified Picard functor is a presheaf of commutative groups isomorphic to the relative Picard
presheaf.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardPresheaf`: the presheaf of commutative groups
  `T ↦ Pic(X_T) / Pic(T)` on schemes over `S`;
* `TauCeti.AlgebraicGeometry.relativePicardPresheafObjMulEquiv`: its value at a scheme `T` with
  trivial Picard group, such as the spectrum of a field, is `Pic(X_T)`;
* `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorIso`: the rigidified Picard functor of
  `(X, x₀)` is naturally isomorphic to the relative Picard presheaf, as presheaves of commutative
  groups.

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

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- Pullback along the morphism `X_{T'} ⟶ X_T` induced by `φ : T' ⟶ T` over `S` carries the
line-bundle classes pulled back from `T` to line-bundle classes pulled back from `T'`. -/
lemma range_pullbackHom_fst_le_comap {T' T : Over S} (φ : T' ⟶ T) :
    (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range ≤
      (LineBundleClass.pullbackHom (pullback.fst T'.hom f)).range.comap
        (LineBundleClass.pullbackHom ((Over.pullback f).map φ).left) := by
  rintro _ ⟨c, rfl⟩
  refine ⟨LineBundleClass.pullbackHom φ.left c, ?_⟩
  simp only [← MonoidHom.comp_apply, LineBundleClass.pullbackHom_comp, Over.pullback_map_left,
    pullback.lift_fst]

/-- The **relative Picard presheaf** of a morphism `f : X ⟶ S`: it sends a scheme `T` over `S` to
the quotient `Pic(X_T) / Pic(T)` of the Picard group of `X_T = T ×_S X` by the classes pulled back
along the projection `X_T ⟶ T`, and a morphism over `S` to pullback along the induced morphism of
base changes. -/
-- Expose the object type so elements can be written as classes of line bundles on `X_T`.
@[expose]
def relativePicardPresheaf : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj T := CommGrpCat.of (LineBundleClass (pullback T.unop.hom f) ⧸
    (LineBundleClass.pullbackHom (pullback.fst T.unop.hom f)).range)
  map φ := CommGrpCat.ofHom <| QuotientGroup.map _ _
    (LineBundleClass.pullbackHom ((Over.pullback f).map φ.unop).left)
    (range_pullbackHom_fst_le_comap f φ.unop)
  map_id T := by
    ext a
    simp
  map_comp φ ψ := by
    ext a
    simp

/-- The value of the relative Picard presheaf at `T` is `Pic(X_T) / Pic(T)`. -/
lemma relativePicardPresheaf_obj (T : (Over S)ᵒᵖ) :
    (relativePicardPresheaf f).obj T = CommGrpCat.of (LineBundleClass (pullback T.unop.hom f) ⧸
      (LineBundleClass.pullbackHom (pullback.fst T.unop.hom f)).range) :=
  rfl

/-- A line-bundle class pulled back from `T` is trivial in `Pic(X_T) / Pic(T)`. -/
@[simp]
lemma relativePicardPresheaf_mk_pullback_eq_one (T : (Over S)ᵒᵖ)
    (a : LineBundleClass T.unop.left) :
    (QuotientGroup.mk (LineBundleClass.pullback (pullback.fst T.unop.hom f) a) :
      (relativePicardPresheaf f).obj T) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨a, LineBundleClass.pullbackHom_apply _ _⟩

/-- The class of a line bundle pulled back from `T` is trivial in the relative Picard presheaf. -/
@[simp]
lemma relativePicardPresheaf_mk_pullback_obj_eq_one (T : (Over S)ᵒᵖ)
    (N : InvertibleSheaf T.unop.left) :
    (QuotientGroup.mk (LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst T.unop.hom f)).obj N)) :
        (relativePicardPresheaf f).obj T) = 1 := by
  rw [← LineBundleClass.pullback_mk, relativePicardPresheaf_mk_pullback_eq_one]

/-- The relative Picard presheaf acts on the image of a line-bundle class on `X_T` by pulling it
back along the induced morphism of base changes. -/
@[simp]
lemma relativePicardPresheaf_map_mk {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardPresheaf f).map φ (QuotientGroup.mk a) =
      QuotientGroup.mk (LineBundleClass.pullback ((Over.pullback f).map φ.unop).left a) :=
  (QuotientGroup.map_mk _ _ _ (range_pullbackHom_fst_le_comap f φ.unop) a).trans
    (by rw [LineBundleClass.pullbackHom_apply])

/-- **`Pic(X_T) / Pic(T)` is `Pic(X_T)` when `T` has trivial Picard group**, for instance when `T`
is the spectrum of a field or of a local ring
(`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isLocalRing`): no nontrivial
class is pulled back from `T`, so the quotient map is an isomorphism. -/
def relativePicardPresheafObjMulEquiv (T : (Over S)ᵒᵖ)
    [Subsingleton (LineBundleClass T.unop.left)] :
    (relativePicardPresheaf f).obj T ≃* LineBundleClass (pullback T.unop.hom f) :=
  (QuotientGroup.quotientMulEquivOfEq (MonoidHom.range_eq_bot_iff.mpr
    (MonoidHom.ext fun a ↦ by rw [Subsingleton.elim a 1, map_one, MonoidHom.one_apply]))).trans
    QuotientGroup.quotientBot

/-- The isomorphism `relativePicardPresheafObjMulEquiv` sends the image in `Pic(X_T) / Pic(T)` of
a line-bundle class on `X_T` to that class. -/
@[simp]
lemma relativePicardPresheafObjMulEquiv_mk (T : (Over S)ᵒᵖ)
    [Subsingleton (LineBundleClass T.unop.left)] (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardPresheafObjMulEquiv f T (QuotientGroup.mk a) = a :=
  (rfl)

/-- The inverse of `relativePicardPresheafObjMulEquiv` is the quotient map. -/
@[simp]
lemma relativePicardPresheafObjMulEquiv_symm_apply (T : (Over S)ᵒᵖ)
    [Subsingleton (LineBundleClass T.unop.left)] (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardPresheafObjMulEquiv f T).symm a = QuotientGroup.mk a :=
  (MulEquiv.symm_apply_eq _).mpr (relativePicardPresheafObjMulEquiv_mk f T a).symm

variable (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

private def rigidifiedPicardComparisonHom (T : (Over S)ᵒᵖ) :
    RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop) →*
      LineBundleClass (pullback T.unop.hom f) ⧸
        (LineBundleClass.pullbackHom (pullback.fst T.unop.hom f)).range :=
  (QuotientGroup.mk' _).comp RigidifiedLineBundleClass.toLineBundleClassHom

@[simp]
private lemma rigidifiedPicardComparisonHom_apply (T : (Over S)ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    rigidifiedPicardComparisonHom f x₀ hx₀ T a =
      (QuotientGroup.mk (RigidifiedLineBundleClass.toLineBundleClass a) :
        LineBundleClass (pullback T.unop.hom f) ⧸
          (LineBundleClass.pullbackHom (pullback.fst T.unop.hom f)).range) := by
  rw [rigidifiedPicardComparisonHom, MonoidHom.comp_apply,
    RigidifiedLineBundleClass.toLineBundleClassHom_apply, QuotientGroup.mk'_apply]

private lemma rigidifiedPicardComparisonHom_bijective (T : (Over S)ᵒᵖ) :
    Function.Bijective (rigidifiedPicardComparisonHom f x₀ hx₀ T) := by
  have h := RigidifiedLineBundleClass.mk_toLineBundleClass_bijective
    (baseChangeSection_fst f x₀ hx₀ T.unop)
  constructor
  · intro a b hab
    apply h.1
    simpa only [rigidifiedPicardComparisonHom_apply] using hab
  · intro b
    obtain ⟨a, ha⟩ := h.2 b
    exact ⟨a, by simpa only [rigidifiedPicardComparisonHom_apply] using ha⟩

/-- Forgetting the rigidification commutes with pullback along morphisms over `S`. -/
private lemma rigidifiedPicardComparisonHom_naturality {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    rigidifiedPicardComparisonHom f x₀ hx₀ T' ((rigidifiedPicardFunctor f x₀ hx₀).map φ a) =
      (relativePicardPresheaf f).map φ (rigidifiedPicardComparisonHom f x₀ hx₀ T a) := by
  rw [rigidifiedPicardFunctor_map_apply, rigidifiedPicardComparisonHom_apply,
    rigidifiedPicardComparisonHom_apply, relativePicardPresheaf_map_mk]
  exact congrArg QuotientGroup.mk (RigidifiedLineBundleClass.toLineBundleClass_pullback _ a)

/-- **The rigidified Picard functor is the relative Picard presheaf.** For a morphism
`f : X ⟶ S` with a section `x₀`, forgetting the rigidification identifies the group of classes of
line bundles on `X_T` rigidified along `x₀_T`, under tensor product, with `Pic(X_T) / Pic(T)`,
naturally in the scheme `T` over `S`. -/
def rigidifiedPicardFunctorIso :
    rigidifiedPicardFunctor f x₀ hx₀ ≅ relativePicardPresheaf f :=
  NatIso.ofComponents (fun T ↦ (MulEquiv.ofBijective
    (rigidifiedPicardComparisonHom f x₀ hx₀ T)
    (rigidifiedPicardComparisonHom_bijective f x₀ hx₀ T)).toCommGrpIso) (by
      intro T T' φ
      ext a
      -- The components are typed on the carriers, which the functors' objects only unfold to at
      -- default transparency, so the rewriting lemmas for `MulEquiv.toCommGrpIso` and
      -- `MulEquiv.ofBijective` do not apply; `exact` checks the unfolding at default transparency.
      exact rigidifiedPicardComparisonHom_naturality f x₀ hx₀ φ a)

/-- The comparison `rigidifiedPicardFunctorIso` sends the class of a rigidified line bundle to the
image of its underlying line-bundle class. -/
@[simp]
lemma rigidifiedPicardFunctorIso_hom_app_apply (T : (Over S)ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    (rigidifiedPicardFunctorIso f x₀ hx₀).hom.app T a =
      (QuotientGroup.mk (RigidifiedLineBundleClass.toLineBundleClass a) :
        (relativePicardPresheaf f).obj T) :=
  -- As in `rigidifiedPicardFunctorIso`, the component is `rigidifiedPicardComparisonHom` only
  -- after unfolding at default transparency.
  rigidifiedPicardComparisonHom_apply f x₀ hx₀ T a

end

end AlgebraicGeometry

end TauCeti
