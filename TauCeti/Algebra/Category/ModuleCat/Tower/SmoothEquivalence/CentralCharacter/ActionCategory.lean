/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.ActionCategory
public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence.CentralCharacter.Twist
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty

/-!
# Smooth modules with a varying central character over an action category

Let `A` be an algebra over a commutative ring `R` with a decreasing family of left ideals `Jₙ`
satisfying the right-shift estimate, `Â = lim A ⧸ Jₙ` its completion and `ι : A → Â` the canonical
map. Let a monoid `G` act on `A` and `Â` by algebra automorphisms `α g` and `β g`, with
`β g ∘ ι = ι ∘ α g` and `(β g)⁻¹` continuous, and on a type `X` of parameters. Suppose every
parameter `x` carries a character `χ x` of the center of `Â`, with `χ (g • x) = χ x ∘ (β g)⁻¹`.

The strict discrete character fibers of `Â` form the family
`TauCeti.discreteCentralCharacterFamily X β hβ χ hχ` of categories over the action category `G ⋉ X`.
This file constructs the same family in terms of smooth `A`-modules, on which only `A` acts.

* `TauCeti.ModuleTower.smoothCentralCharacterFamily`: the smooth `A`-modules on which the center of
  `Â` acts through `χ x`, as a pseudofunctor out of `G ⋉ X`. An arrow labelled `g` restricts scalars
  along `(α g)⁻¹`, and the unit and composition comparisons are those of restriction of scalars.
* `TauCeti.ModuleTower.discreteToSmoothCentralCharacterFamily`: restriction of scalars along `ι` is
  a strong transformation from the family of discrete `Â`-modules to the family of smooth
  `A`-modules, with identity naturality isomorphisms.
* `TauCeti.ModuleTower.discreteSmoothCentralCharacterFamilyEquivalence`: it is an equivalence of
  pseudofunctors, which over a point `x` is the equivalence
  `TauCeti.ModuleTower.smoothCentralCharacterModulesEquivalence` for the character `χ x`.

At a point `x` fixed by the image of `φ : K →* G`, the smooth family restricts to the coherent
twisting action `TauCeti.ModuleTower.smoothCentralCharacterMonoidalLeftAction` of `K` on the fiber
of `x` (`TauCeti.ModuleTower.monoidalLeftAction_comp_smoothCentralCharacterFamily`).

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3.4–1.3.6, for the twists of categories
  of smooth modules by groups of automorphisms, and §10.1, for the subcategories with a fixed
  central character at the critical level.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Bicategory
-- The bicategory of pseudofunctors, strong transformations and modifications.
open scoped Pseudofunctor.StrongTrans

universe w u

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {J : ℕ → Submodule A A}
  {hJ : Antitone J} (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  {G : Type*} [Monoid G] (X : Type*) [MulAction G X] (α : G →* (A ≃ₐ[R] A))
  (β : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    G →* ((quotients J hJ).lim ≃ₐ[R] (quotients J hJ).lim))
  (hαβ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    ∀ g x, β g (toLimQuotients J hJ x) = toLimQuotients J hJ (α g x))
  (hβ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    ∀ g, Continuous (β g).symm)
  (χ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    X → (Subalgebra.center R (quotients J hJ).lim →ₐ[R] R))
  (hχ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    ∀ (g : G) (x : X), χ (g • x) = (χ x).comp (Subalgebra.centerCongr (β g).symm).toAlgHom)

/-- The automorphisms `α g` of `A` as ring automorphisms. -/
local notation "αR" => MonoidHom.comp (MulSemiringAction.toRingAut (A ≃ₐ[R] A) A) α

/-- The automorphisms `β g` of the completion as ring automorphisms. -/
local notation "βR" => MonoidHom.comp (MulSemiringAction.toRingAut
  (ModuleTower.lim (quotients J hJ) ≃ₐ[R] ModuleTower.lim (quotients J hJ))
  (ModuleTower.lim (quotients J hJ))) β

/-! ### The family of smooth modules -/

/-- The smooth `A`-modules on which the center of the completion acts through `χ x`, as a property
of objects of the twisting family `actionCategoryTwist` of the automorphisms `α g`. -/
-- Exposed so that the objects over `x` are definitionally the smooth modules with character `χ x`.
@[expose]
def smoothCentralCharacterObjectProperty :
    Pseudofunctor.ObjectProperty (actionCategoryTwist.{w} X (αR)) where
  prop x := smoothCentralCharacterModules.{w} hJr (χ x.as.back)

include hαβ hβ hχ in
/-- The twists carry the smooth modules with character `χ x` to those with the transported
character. -/
theorem isClosedUnderMapObj_smoothCentralCharacterObjectProperty :
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ).IsClosedUnderMapObj where
  map_obj {_ _ _} hM f := by
    let := limRing (hJ := hJ) hJr
    let := limAlgebra (hJ := hJ) hJr R
    dsimp only [smoothCentralCharacterObjectProperty] at hM ⊢
    rw [eq_comp_centerCongr_symm_of_hom χ hχ f]
    exact smoothCentralCharacterModules_restrictScalars hJr _ hJr (α f.as.hom).symm.toAlgHom
      (β f.as.hom)
      -- The underlying bijections of the inverse automorphisms are by definition the inverses.
      (symm_toLimQuotients (φ := (α f.as.hom).toEquiv) (ψ := (β f.as.hom).toEquiv)
        (hαβ f.as.hom)) (hβ _) hM

/-- **Smooth modules with a varying central character.** The categories of smooth `A`-modules on
which the center of the completion acts through `χ x`, for `x` in the action category `G ⋉ X`, with
restriction of scalars along `(α g)⁻¹` as the transport functor of an arrow labelled `g`. It is the
restriction of `actionCategoryTwist` to these subcategories. -/
-- Exposed so that the fibers and the transport functors can be computed by unfolding.
@[expose]
def smoothCentralCharacterFamily :
    LocallyDiscrete (ActionCategory G X) ⥤ᵖ Cat.{w, max u (w + 1)} :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  (smoothCentralCharacterObjectProperty.{w} hJr X α χ).fullsubcategory

section Family

variable {hJr X α β hαβ hβ χ hχ}

@[simp]
lemma smoothCentralCharacterFamily_obj (x : LocallyDiscrete (ActionCategory G X)) :
    (smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).obj x =
      Cat.of (smoothCentralCharacterModules.{w} hJr (χ x.as.back)).FullSubcategory :=
  rfl

/-- The underlying module of a transported smooth module is the restriction of scalars along the
inverse of the label. -/
@[simp]
lemma smoothCentralCharacterFamily_map_toFunctor_obj_obj
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y)
    (M : (smoothCentralCharacterModules.{w} hJr (χ x.as.back)).FullSubcategory) :
    (((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).map f).toFunctor.obj M).obj =
      (ModuleCat.restrictScalars (α f.as.hom).symm.toRingHom).obj M.obj :=
  rfl

/-- Transport of smooth modules does not change the underlying maps of modules. -/
@[simp]
lemma smoothCentralCharacterFamily_map_toFunctor_map_hom
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y)
    {M N : (smoothCentralCharacterModules.{w} hJr (χ x.as.back)).FullSubcategory} (φ : M ⟶ N) :
    (((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).map f).toFunctor.map φ).hom =
      (ModuleCat.restrictScalars (α f.as.hom).symm.toRingHom).map φ.hom :=
  rfl

/-- Forgetting after transport of smooth modules is restriction of scalars after forgetting. -/
lemma smoothCentralCharacterFamily_map_toFunctor_comp_ι
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) :
    ((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).map f).toFunctor ⋙
        (smoothCentralCharacterModules hJr (χ y.as.back)).ι =
      (smoothCentralCharacterModules hJr (χ x.as.back)).ι ⋙
        ModuleCat.restrictScalars (α f.as.hom).symm.toRingHom :=
  rfl

/-- The composition comparison of the smooth family at a factorization `f ≫ g = fg` is that of
restriction of scalars. The composite `fg` need not be syntactically `f ≫ g`. -/
lemma smoothCentralCharacterFamily_mapComp'_app {x y z : LocallyDiscrete (ActionCategory G X)}
    (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg)
    (M : (smoothCentralCharacterModules.{w} hJr (χ x.as.back)).FullSubcategory) :
    (smoothCentralCharacterModules hJr (χ z.as.back)).ι.mapIso
        ((Cat.Hom.toNatIso
          ((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).mapComp' f g fg h)).app M) =
      ModuleCat.restrictScalarsComp'App (α g.as.hom).symm.toRingHom (α f.as.hom).symm.toRingHom
        (α fg.as.hom).symm.toRingHom
        (by subst h; ext; simp [← AlgEquiv.aut_inv, mul_inv_rev]) M.obj :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  fullsubcategory_actionCategoryTwist_mapComp'_app
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) f g fg h M

/-- The unit comparison of the smooth family at an arrow `f = 𝟙 x` is that of restriction of
scalars. The arrow `f` need not be syntactically `𝟙 x`. -/
lemma smoothCentralCharacterFamily_mapId'_app {x : LocallyDiscrete (ActionCategory G X)}
    (f : x ⟶ x) (hf : f = 𝟙 x)
    (M : (smoothCentralCharacterModules.{w} hJr (χ x.as.back)).FullSubcategory) :
    (smoothCentralCharacterModules hJr (χ x.as.back)).ι.mapIso
        ((Cat.Hom.toNatIso
          ((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).mapId' f hf)).app M) =
      ModuleCat.restrictScalarsId'App (α f.as.hom).symm.toRingHom
        (by subst hf; ext; simp [← AlgEquiv.aut_inv]) M.obj :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  fullsubcategory_actionCategoryTwist_mapId'_app
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) f hf M

/-- For a commutative square `t ≫ r = l ≫ b` of the action category, the comparison
`F t ≫ F r ≅ F l ≫ F b` of the smooth family is the inverse of the composition comparison of
restriction of scalars at `t ≫ r` followed by the one at `l ≫ b`. -/
lemma smoothCentralCharacterFamily_isoMapOfCommSq_app
    {x₁ x₂ y₁ y₂ : LocallyDiscrete (ActionCategory G X)} {t : x₁ ⟶ y₁} {l : x₁ ⟶ x₂}
    {r : y₁ ⟶ y₂} {b : x₂ ⟶ y₂} (sq : CommSq t l r b)
    (M : (smoothCentralCharacterModules.{w} hJr (χ x₁.as.back)).FullSubcategory) :
    (smoothCentralCharacterModules hJr (χ y₂.as.back)).ι.mapIso
        ((Cat.Hom.toNatIso
          ((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).isoMapOfCommSq sq)).app M) =
      (ModuleCat.restrictScalarsComp'App (α r.as.hom).symm.toRingHom (α t.as.hom).symm.toRingHom
        (α (t ≫ r).as.hom).symm.toRingHom
        (by ext; simp [← AlgEquiv.aut_inv, mul_inv_rev]) M.obj).symm ≪≫
      ModuleCat.restrictScalarsComp'App (α b.as.hom).symm.toRingHom (α l.as.hom).symm.toRingHom
        (α (t ≫ r).as.hom).symm.toRingHom
        (by rw [sq.w]; ext; simp [← AlgEquiv.aut_inv, mul_inv_rev]) M.obj :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  fullsubcategory_actionCategoryTwist_isoMapOfCommSq_app
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) sq M

/-- The comparison of the two sides of a commutative square is the identity map of the underlying
abelian groups. -/
@[simp]
lemma smoothCentralCharacterFamily_isoMapOfCommSq_hom_app_hom_hom_apply
    {x₁ x₂ y₁ y₂ : LocallyDiscrete (ActionCategory G X)} {t : x₁ ⟶ y₁} {l : x₁ ⟶ x₂}
    {r : y₁ ⟶ y₂} {b : x₂ ⟶ y₂} (sq : CommSq t l r b)
    (M : (smoothCentralCharacterModules.{w} hJr (χ x₁.as.back)).FullSubcategory) (m : M.obj) :
    (((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).isoMapOfCommSq sq).hom.toNatTrans.app
      M).hom.hom m = m :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  fullsubcategory_actionCategoryTwist_isoMapOfCommSq_hom_app_hom_hom_apply
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) sq M m

/-- The inverse of the comparison of the two sides of a commutative square is the identity map of
the underlying abelian groups. -/
@[simp]
lemma smoothCentralCharacterFamily_isoMapOfCommSq_inv_app_hom_hom_apply
    {x₁ x₂ y₁ y₂ : LocallyDiscrete (ActionCategory G X)} {t : x₁ ⟶ y₁} {l : x₁ ⟶ x₂}
    {r : y₁ ⟶ y₂} {b : x₂ ⟶ y₂} (sq : CommSq t l r b)
    (M : (smoothCentralCharacterModules.{w} hJr (χ x₁.as.back)).FullSubcategory) (m : M.obj) :
    (((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).isoMapOfCommSq sq).inv.toNatTrans.app
      M).hom.hom m = m :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  fullsubcategory_actionCategoryTwist_isoMapOfCommSq_inv_app_hom_hom_apply
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) sq M m

/-- The transport functors of the smooth family are additive. The categories of the fibers are given
explicitly: the values of the family are only definitionally the full subcategories, so instance
search does not find their structure. -/
lemma additive_smoothCentralCharacterFamily_map
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) :
    @Functor.Additive (smoothCentralCharacterModules.{w} hJr (χ x.as.back)).FullSubcategory
      (smoothCentralCharacterModules.{w} hJr (χ y.as.back)).FullSubcategory
      (ObjectProperty.FullSubcategory.category _) (ObjectProperty.FullSubcategory.category _)
      (Preadditive.fullSubcategory _) (Preadditive.fullSubcategory _)
      ((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).map f).toFunctor :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  additive_fullsubcategory_actionCategoryTwist_map
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) f

open ModuleCat.Algebra in
/-- The transport functors of the smooth family are `R`-linear. As for
`additive_smoothCentralCharacterFamily_map`, the categories of the fibers are given explicitly. -/
lemma linear_smoothCentralCharacterFamily_map
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) :
    @Functor.Linear R _ (smoothCentralCharacterModules.{w} hJr (χ x.as.back)).FullSubcategory
      (smoothCentralCharacterModules.{w} hJr (χ y.as.back)).FullSubcategory
      (ObjectProperty.FullSubcategory.category _) (ObjectProperty.FullSubcategory.category _)
      (Preadditive.fullSubcategory _) (Preadditive.fullSubcategory _)
      (Linear.fullSubcategory _) (Linear.fullSubcategory _)
      ((smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).map f).toFunctor :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  linear_fullsubcategory_actionCategoryTwist_map
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) R (fun g ↦ (α g).commutes) f

end Family

/-- **The smooth family restricts to twisting actions at fixed points.** At a point `x` fixed by the
image of `φ : K →* G`, the restriction of the family along
`CategoryTheory.ActionCategory.singleObjFunctor` is the coherent twisting action of `K` through
`α ∘ φ` on the smooth modules with character `χ x`. The two actions agree in all their data: action
functors, associators and unitors. -/
theorem monoidalLeftAction_comp_smoothCentralCharacterFamily {K : Type*} [Monoid K] (φ : K →* G)
    (x : X) (hx : ∀ k, φ k • x = x) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ((ActionCategory.singleObjFunctor φ x hx).toPseudofunctor.comp
        (smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ)).monoidalLeftAction =
      smoothCentralCharacterMonoidalLeftAction hJr (χ x) (α.comp φ) (β.comp φ)
        (fun _ ↦ hαβ _) (fun _ ↦ hβ _) (comp_centerCongr_symm_eq_of_smul_eq φ x hx hχ) :=
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty hJr X α β hαβ hβ χ hχ
  -- Both actions are by definition those on full subcategories of `ModuleCat A`.
  monoidalLeftAction_comp_fullsubcategory_actionCategoryTwist
    (smoothCentralCharacterObjectProperty.{w} hJr X α χ) φ x hx

/-! ### Comparison with discrete modules over the completion -/

/-- **Restriction of scalars from the completion commutes with transport.** Restricting discrete
`Â`-modules along `ι : A → Â` is a strong transformation from the family of strict discrete
character fibers of `Â` to the family of smooth `A`-modules. Its components are the functors
inverse to those of `smoothCentralCharacterModulesEquivalence`, and its naturality isomorphisms are
identity maps
(`TauCeti.ModuleTower.discreteToSmoothCentralCharacterFamily_naturality_hom_app_hom_hom_apply`). -/
-- Exposed so that the components are definitionally the inverse functors of
-- `smoothCentralCharacterModulesEquivalence`. The equivalence of families below and the statements
-- about the naturality isomorphisms do not typecheck otherwise.
@[expose]
def discreteToSmoothCentralCharacterFamily :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    discreteCentralCharacterFamily.{w} X β hβ χ hχ ⟶
      smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  haveI := isClosedUnderMapObj_smoothCentralCharacterObjectProperty.{w} hJr X α β hαβ hβ χ hχ
  (smoothCentralCharacterObjectProperty.{w} hJr X α χ).lift
    ((discreteCentralCharacterFamilyι.{w} X β hβ χ hχ).vcomp
      (actionCategoryTwistRestrictScalars.{w} X (a := αR) (b := βR) (toLimRingHom hJr)
        fun g x ↦ by
          rw [coe_toLimRingHom]
          exact (hαβ g x).symm))
    fun x M ↦ ((smoothCentralCharacterModulesEquivalence hJr (χ x.as.back)).inverse.obj M).property

/-- **The discrete and the smooth families are equivalent.** Restriction of scalars along
`ι : A → Â` is an equivalence of pseudofunctors from the family of strict discrete character fibers
of `Â` to the family of smooth `A`-modules. Over a point `x`, its inverse extends the action of `A`
to `Â`, by the functor of `smoothCentralCharacterModulesEquivalence`. -/
-- Exposed so that its components are definitionally the functors of
-- `smoothCentralCharacterModulesEquivalence`. The statements about the components of the unit and
-- the counit do not typecheck otherwise.
@[expose]
def discreteSmoothCentralCharacterFamilyEquivalence :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    Bicategory.Equivalence (discreteCentralCharacterFamily.{w} X β hβ χ hχ)
      (smoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ) :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  (discreteToSmoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).equivalenceMk
    (fun x ↦ (smoothCentralCharacterModulesEquivalence.{w} hJr (χ x.as.back)).functor.toCatHom)
    (fun x ↦ Cat.Hom.isoMk
      (smoothCentralCharacterModulesEquivalence.{w} hJr (χ x.as.back)).symm.unitIso)
    (fun x ↦ Cat.Hom.isoMk
      (smoothCentralCharacterModulesEquivalence.{w} hJr (χ x.as.back)).symm.counitIso)
    fun x ↦ by
      apply Iso.ext
      ext M
      -- All the maps in the triangle have the identity as underlying map.
      rfl

section Comparison

variable {hJr X α β hαβ hβ χ hχ}

/-- Over a point `x`, restriction of scalars from the completion is the inverse functor of the
equivalence of character fibers. -/
@[simp]
lemma discreteToSmoothCentralCharacterFamily_app_toFunctor
    (x : LocallyDiscrete (ActionCategory G X)) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ((discreteToSmoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).app x).toFunctor =
      (smoothCentralCharacterModulesEquivalence hJr (χ x.as.back)).inverse :=
  rfl

/-- The naturality isomorphisms of restriction of scalars from the completion are identity maps of
the underlying abelian groups. -/
@[simp]
lemma discreteToSmoothCentralCharacterFamily_naturality_hom_app_hom_hom_apply
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ∀ (M : (discreteCentralCharacterModules.{w} (χ x.as.back)).FullSubcategory) (m : M.obj),
      (((discreteToSmoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).naturality
        f).hom.toNatTrans.app M).hom.hom m = m := by
  let := limRing (hJ := hJ) hJr
  let := limAlgebra (hJ := hJ) hJr R
  -- The inclusion of the fibers has identity naturality isomorphisms, so by definition only those
  -- of restriction of scalars on all modules remain.
  exact fun M m ↦ actionCategoryTwistRestrictScalars_naturality_hom_app_hom_apply _ _ f M.obj m

/-- The inverses of the naturality isomorphisms of restriction of scalars from the completion are
identity maps of the underlying abelian groups. -/
@[simp]
lemma discreteToSmoothCentralCharacterFamily_naturality_inv_app_hom_hom_apply
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ∀ (M : (discreteCentralCharacterModules.{w} (χ x.as.back)).FullSubcategory) (m : M.obj),
      (((discreteToSmoothCentralCharacterFamily.{w} hJr X α β hαβ hβ χ hχ).naturality
        f).inv.toNatTrans.app M).hom.hom m = m := by
  let := limRing (hJ := hJ) hJr
  let := limAlgebra (hJ := hJ) hJr R
  -- As for the forward direction, by definition only the naturality isomorphism of restriction of
  -- scalars on all modules remains.
  exact fun M m ↦ actionCategoryTwistRestrictScalars_naturality_inv_app_hom_apply _ _ f M.obj m

/-- The equivalence of families is given by restriction of scalars. -/
@[simp]
lemma discreteSmoothCentralCharacterFamilyEquivalence_hom :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    (discreteSmoothCentralCharacterFamilyEquivalence.{w} hJr X α β hαβ hβ χ hχ).hom =
      discreteToSmoothCentralCharacterFamily hJr X α β hαβ hβ χ hχ :=
  rfl

/-- Over a point `x`, the inverse of the equivalence of families extends the action of `A` to its
completion. -/
@[simp]
lemma discreteSmoothCentralCharacterFamilyEquivalence_inv_app_toFunctor
    (x : LocallyDiscrete (ActionCategory G X)) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ((discreteSmoothCentralCharacterFamilyEquivalence.{w} hJr X α β hαβ hβ χ hχ).inv.app
        x).toFunctor =
      (smoothCentralCharacterModulesEquivalence hJr (χ x.as.back)).functor :=
  rfl

/-- Over a point `x`, the unit of the equivalence of families is the inverse of the counit of
`smoothCentralCharacterModulesEquivalence`. -/
lemma discreteSmoothCentralCharacterFamilyEquivalence_unit_hom_as_app_toNatTrans
    (x : LocallyDiscrete (ActionCategory G X)) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ((discreteSmoothCentralCharacterFamilyEquivalence.{w} hJr X α β hαβ hβ χ hχ).unit.hom.as.app
        x).toNatTrans =
      (smoothCentralCharacterModulesEquivalence hJr (χ x.as.back)).counitIso.inv :=
  rfl

/-- Over a point `x`, the inverse of the unit of the equivalence of families is the counit of
`smoothCentralCharacterModulesEquivalence`. -/
lemma discreteSmoothCentralCharacterFamilyEquivalence_unit_inv_as_app_toNatTrans
    (x : LocallyDiscrete (ActionCategory G X)) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ((discreteSmoothCentralCharacterFamilyEquivalence.{w} hJr X α β hαβ hβ χ hχ).unit.inv.as.app
        x).toNatTrans =
      (smoothCentralCharacterModulesEquivalence hJr (χ x.as.back)).counitIso.hom :=
  rfl

/-- Over a point `x`, the counit of the equivalence of families is the inverse of the unit of
`smoothCentralCharacterModulesEquivalence`. -/
lemma discreteSmoothCentralCharacterFamilyEquivalence_counit_hom_as_app_toNatTrans
    (x : LocallyDiscrete (ActionCategory G X)) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ((discreteSmoothCentralCharacterFamilyEquivalence.{w} hJr X α β hαβ hβ χ hχ).counit.hom.as.app
        x).toNatTrans =
      (smoothCentralCharacterModulesEquivalence hJr (χ x.as.back)).unitIso.inv :=
  rfl

/-- Over a point `x`, the inverse of the counit of the equivalence of families is the unit of
`smoothCentralCharacterModulesEquivalence`. -/
lemma discreteSmoothCentralCharacterFamilyEquivalence_counit_inv_as_app_toNatTrans
    (x : LocallyDiscrete (ActionCategory G X)) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ((discreteSmoothCentralCharacterFamilyEquivalence.{w} hJr X α β hαβ hβ χ hχ).counit.inv.as.app
        x).toNatTrans =
      (smoothCentralCharacterModulesEquivalence hJr (χ x.as.back)).unitIso.hom :=
  rfl

end Comparison

end TauCeti.ModuleTower
