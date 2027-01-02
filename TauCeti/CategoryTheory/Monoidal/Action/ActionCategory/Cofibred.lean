/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Basic

/-!
# The projection `S⁻¹X ⥤ ⟨S, S⟩` is cofibred

Let a monoidal category `S` act on categories `Y` and `X`, and hence diagonally on `Y × X`. We study
the projection `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` of action categories
(`TauCeti.MonoidalActionCategory.prodProj`). For `Y = S` it is Quillen's projection
`S⁻¹X ⥤ ⟨S, S⟩` (`TauCeti.MonoidalActionCategory.locProj`).

A morphism `y ⟶ y'` of `⟨S, Y⟩` is represented by an object `t` of `S` and a morphism
`φ : t ⊙ₗ y ⟶ y'`. Its lifts with source `(y, x)` are represented by the pairs `(φ, ψ)` with
`ψ : t ⊙ₗ x ⟶ x'`, and the candidate for a cocartesian lift is `(φ, 𝟙)`, with target
`(y', t ⊙ₗ x)`. It is cocartesian if the lift `(φ, ψ)` determines `ψ`. This holds if no nontrivial
automorphism of `t` fixes `φ`, that is, if `Aut t` acts freely on the translation arrows
`t ⊙ₗ y ⟶ y'`. We call this condition on the action of `S` on `Y`
`TauCeti.MonoidalActionCategory.HasFreeTranslationAutomorphisms`. For a groupoid `S` acting on
itself it says that the translations `t ↦ t ⊗ s` are faithful, which is the usual assumption on `S`
in Quillen's construction. There is no condition on `X`, and `S` need not be symmetric.

Under this condition the projection is cofibred, in the sense that its opposite is fibred. The
strict fibre over each object `y` is equivalent to `X`, by `x ↦ (y, x)`, and under these
equivalences the pushforward along the morphism represented by `φ : t ⊙ₗ y ⟶ y'` is the functor
`x ↦ t ⊙ₗ x`.

## Main definitions

* `TauCeti.MonoidalActionCategory.HasFreeTranslationAutomorphisms`: no translation arrow
  `t ⊙ₗ y ⟶ y'` is fixed by a nontrivial automorphism of `t`.
* `TauCeti.MonoidalActionCategory.toProdFiber`: the functor `x ↦ (y, x)` from `X` to the strict
  fibre over `y`.
* `TauCeti.MonoidalActionCategory.toProdFiberHom`: the morphism `(y, x) ⟶ (y', t ⊙ₗ x)` over the
  morphism represented by `φ : t ⊙ₗ y ⟶ y'`. It is cocartesian if `S` acts on `Y` with free
  translation automorphisms.
* `TauCeti.MonoidalActionCategory.toProdFiberCompPushforwardIso`: if `S` acts on `Y` with free
  translation automorphisms, then pushforward along the morphism represented by `φ : t ⊙ₗ y ⟶ y'`
  corresponds to `x ↦ t ⊙ₗ x`.

## Main results

The last three results assume that `S` acts on `Y` with free translation automorphisms.

* `TauCeti.MonoidalActionCategory.hasFreeTranslationAutomorphisms_self_iff_faithful`: a monoidal
  groupoid acts on itself with free translation automorphisms exactly when the translations
  `t ↦ t ⊗ s` are faithful.
* `TauCeti.MonoidalActionCategory.isStronglyCocartesian_homMk`: a morphism represented by `(φ, ψ)`
  with `ψ` an isomorphism is strongly cocartesian.
* `TauCeti.MonoidalActionCategory.isFibered_op_prodProj`: the projection is cofibred.
* `TauCeti.MonoidalActionCategory.isEquivalence_toProdFiber`: the strict fibres are equivalent to
  `X`.

## References

* D. Grayson, *Higher algebraic K-theory II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Exercise 4.5, p. IV.46.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

namespace TauCeti.MonoidalActionCategory

section FreeTranslationAutomorphisms

variable (S : Type u₁) [Category.{v₁} S] [MonoidalCategory S]
  (Y : Type u₂) [Category.{v₂} Y] [MonoidalLeftAction S Y]

/-- A monoidal category `S` acts on `Y` with *free translation automorphisms* if `Aut t` acts freely
on the translation arrows `φ : t ⊙ₗ y ⟶ y'`, that is, every automorphism `e` of `t` with
`e.hom ⊵ₗ y ≫ φ = φ` is the identity. -/
class HasFreeTranslationAutomorphisms : Prop where
  /-- An automorphism of `t` which fixes a translation arrow `t ⊙ₗ y ⟶ y'` is the identity. -/
  hom_eq_id {t : S} {y y' : Y} (φ : t ⊙ₗ y ⟶ y') (e : t ≅ t) (h : e.hom ⊵ₗ y ≫ φ = φ) :
    e.hom = 𝟙 t

variable {S Y}

/-- If all morphisms of `Y` are monomorphisms, for example if `Y` is a groupoid, then `S` acts on
`Y` with free translation automorphisms exactly when the homomorphisms `Aut t → Aut (t ⊙ₗ y)` are
injective. -/
lemma hasFreeTranslationAutomorphisms_iff_injective_mapAut [∀ {y y' : Y} (f : y ⟶ y'), Mono f] :
    HasFreeTranslationAutomorphisms S Y ↔
      ∀ (t : S) (y : Y), Function.Injective ((actionRight S y).mapAut t) := by
  have key {t : S} (y : Y) (e : Aut t) :
      (actionRight S y).mapAut t e = 1 ↔ e.asIso.hom ⊵ₗ y = 𝟙 (t ⊙ₗ y) := by
    rw [Aut.ext_iff, Iso.ext_iff, mapAut_apply_asIso, Aut.one_asIso, mapIso_hom, Iso.refl_hom]
    -- The functor `actionRight S y` is `t ↦ t ⊙ₗ y` on objects and `f ↦ f ⊵ₗ y` on morphisms, by
    -- definition. Its simp lemmas do not rewrite the object in the type of this equation.
    exact Iff.rfl
  simp only [injective_iff_map_eq_one, key]
  refine ⟨fun _ t y e he ↦ ?_, fun h ↦ ⟨fun {t y y'} φ e he ↦ ?_⟩⟩
  · ext
    simpa using HasFreeTranslationAutomorphisms.hom_eq_id (𝟙 (t ⊙ₗ y)) e.asIso (by simp [he])
  · have he' : e.hom ⊵ₗ y = 𝟙 _ := (cancel_mono φ).1 (by simpa using he)
    simpa using congrArg (fun a ↦ a.asIso.hom) (h t y (.of e) he')

/-- A monoidal groupoid `S` acts on itself with free translation automorphisms exactly when the
translations `t ↦ t ⊗ s` are faithful. -/
lemma hasFreeTranslationAutomorphisms_self_iff_faithful [IsGroupoid S] :
    HasFreeTranslationAutomorphisms S S ↔ ∀ s : S, (tensorRight s).Faithful := by
  refine ⟨fun _ s ↦ ⟨fun {t t'} f g h ↦ ?_⟩, fun _ ↦ ⟨fun {t s s'} φ e he ↦ ?_⟩⟩
  · have := HasFreeTranslationAutomorphisms.hom_eq_id (𝟙 (t ⊗ s)) (asIso f ≪≫ (asIso g).symm) (by
      have h' : f ▷ s = g ▷ s := by simpa using h
      simp [h'])
    simpa [IsIso.comp_inv_eq] using this
  · have he' : e.hom ▷ s = 𝟙 _ := (cancel_mono φ).1 (by simpa using he)
    exact (tensorRight s).map_injective (by simpa using he')

/-- A monoidal groupoid with faithful translations acts on itself with free translation
automorphisms. -/
instance [IsGroupoid S] [∀ s : S, (tensorRight s).Faithful] : HasFreeTranslationAutomorphisms S S :=
  hasFreeTranslationAutomorphisms_self_iff_faithful.2 inferInstance

end FreeTranslationAutomorphisms

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction S Y]
  {X : Type u₃} [Category.{v₃} X] [MonoidalLeftAction S X]

/-! ### Cocartesian morphisms -/

/-- The morphisms of `⟨S, Y × X⟩` over the morphism represented by `φ : t ⊙ₗ y ⟶ y'` are those
represented by `(φ, ψ)` for some `ψ : t ⊙ₗ x ⟶ x'`. -/
lemma isHomLift_homMk_iff {p q : MonoidalActionCategory S (Y × X)} {t : S}
    {φ : t ⊙ₗ p.of.1 ⟶ q.of.1} {f : p ⟶ q} :
    (prodProj S Y X).IsHomLift (homMk (x := ⟨p.of.1⟩) (y := ⟨q.of.1⟩) t φ) f ↔
      ∃ ψ : t ⊙ₗ p.of.2 ⟶ q.of.2, homMk t (Prod.mkHom φ ψ) = f := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · have hf := IsHomLift.eq_of_isHomLift (prodProj S Y X) (a := p) (b := q) (homMk t φ) f
    induction f using hom_induction with | homMk s χ => ?_
    rw [prodProj_map_homMk, homMk_eq_homMk_iff] at hf
    obtain ⟨e, he⟩ := hf
    exact ⟨e.hom ⊵ₗ p.of.2 ≫ χ.2, (prod_homMk_eq_homMk_iff _ _).2 ⟨e, he, rfl⟩⟩
  · rintro ⟨ψ, rfl⟩
    rw [← prodProj_map_homMk t (Prod.mkHom φ ψ)]
    infer_instance

/-- The morphism represented by `(φ, ψ)` lies over the morphism represented by `φ`. -/
instance isHomLift_homMk {p q : MonoidalActionCategory S (Y × X)} {t : S}
    (φ : t ⊙ₗ p.of.1 ⟶ q.of.1) (ψ : t ⊙ₗ p.of.2 ⟶ q.of.2) :
    (prodProj S Y X).IsHomLift (homMk (x := ⟨p.of.1⟩) (y := ⟨q.of.1⟩) t φ)
      (homMk t (Prod.mkHom φ ψ) : p ⟶ q) :=
  isHomLift_homMk_iff.2 ⟨ψ, rfl⟩

/-- If `S` acts on `Y` with free translation automorphisms, then a morphism of `⟨S, Y × X⟩`
represented by `(φ, ψ)` determines `ψ`, once `φ : t ⊙ₗ y ⟶ y'` is fixed. -/
@[simp]
lemma homMk_prodMkHom_inj [HasFreeTranslationAutomorphisms S Y]
    {p q : MonoidalActionCategory S (Y × X)} {t : S} {φ : t ⊙ₗ p.of.1 ⟶ q.of.1}
    {ψ ψ' : t ⊙ₗ p.of.2 ⟶ q.of.2} :
    (homMk t (Prod.mkHom φ ψ) : p ⟶ q) = homMk t (Prod.mkHom φ ψ') ↔ ψ = ψ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨e, he, he'⟩ := (prod_homMk_eq_homMk_iff _ _).1 h
  rw [HasFreeTranslationAutomorphisms.hom_eq_id φ e he, id_actionHomLeft, Category.id_comp] at he'
  exact he'.symm

/-- **Cocartesian morphisms of `⟨S, Y × X⟩`.** If `S` acts on `Y` with free translation
automorphisms, then the morphism represented by `φ : t ⊙ₗ y ⟶ y'` and an isomorphism
`ψ : t ⊙ₗ x ⟶ x'` is strongly cocartesian for the projection to `⟨S, Y⟩`. -/
instance isStronglyCocartesian_homMk [HasFreeTranslationAutomorphisms S Y] {y y' : Y} {x x' : X}
    {t : S} (φ : t ⊙ₗ y ⟶ y') (ψ : t ⊙ₗ x ⟶ x') [IsIso ψ] :
    (prodProj S Y X).IsStronglyCocartesian (homMk (x := ⟨y⟩) (y := ⟨y'⟩) t φ)
      (homMk (x := ⟨(y, x)⟩) (y := ⟨(y', x')⟩) t (Prod.mkHom φ ψ)) where
  toIsHomLift := isHomLift_homMk (p := ⟨(y, x)⟩) (q := ⟨(y', x')⟩) φ ψ
  universal_property' {q} g f hf := by
    induction g using hom_induction with | homMk u γ => ?_
    rw [homMk_comp_homMk] at hf
    obtain ⟨χ, rfl⟩ := (isHomLift_homMk_iff (p := ⟨(y, x)⟩)).1 hf
    refine ⟨homMk u (Prod.mkHom γ (u ⊴ₗ inv ψ ≫ (αₗ u t x).inv ≫ χ)),
      ⟨isHomLift_homMk (p := ⟨(y', x')⟩) γ _, ?_⟩, ?_⟩
    · rw [homMk_comp_homMk]
      exact congrArg (homMk _) (Prod.hom_ext rfl (by simp))
    · rintro k ⟨hk, hk'⟩
      obtain ⟨κ, rfl⟩ := (isHomLift_homMk_iff (p := ⟨(y', x')⟩)).1 hk
      rw [homMk_comp_homMk] at hk'
      have h := (homMk_prodMkHom_inj (p := ⟨(y, x)⟩)).1 hk'
      simp [← h]

/-- **The projection `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` is cofibred** if `S` acts on `Y` with free translation
automorphisms: the opposite functor is fibred. -/
instance isFibered_op_prodProj [HasFreeTranslationAutomorphisms S Y] :
    (prodProj S Y X).op.IsFibered :=
  .of_exists_isStronglyCartesian fun p R f ↦ by
    obtain ⟨t, φ, hf⟩ := homMk_surjective f.unop
    rw [← f.op_unop, ← hf]
    exact ⟨_, (homMk (x := p.unop) (y := ⟨(R.unop.of, t ⊙ₗ p.unop.of.2)⟩) t
      (Prod.mkHom φ (𝟙 _))).op, inferInstance⟩

/-! ### The fibres -/

section Fiber

variable (S X) in
/-- The functor `X ⥤ ⟨S, Y × X⟩`, `x ↦ (y, x)`, with values in the strict fibre over `y` of the
projection to `⟨S, Y⟩`. -/
@[expose]
def toProdFiber (y : Y) : X ⥤ Fiber (prodProj S Y X) ⟨y⟩ :=
  Fiber.inducedFunctor (toProd_comp_prodProj y)

/-- The object `(y, x)` of the fibre over `y`. -/
@[simp]
lemma fiberInclusion_obj_toProdFiber_obj (y : Y) (x : X) :
    Fiber.fiberInclusion.obj ((toProdFiber S X y).obj x) = ⟨(y, x)⟩ :=
  rfl

/-- On morphisms, `toProdFiber S X y` is `toProd S X y`. -/
@[simp]
lemma fiberInclusion_map_toProdFiber_map (y : Y) {x x' : X} (f : x ⟶ x') :
    Fiber.fiberInclusion.map ((toProdFiber S X y).map f) = (toProd S X y).map f :=
  rfl

/-- Composed with the inclusion of the fibre, `toProdFiber S X y` is `toProd S X y`. -/
@[simp]
lemma toProdFiber_comp_fiberInclusion (y : Y) :
    toProdFiber S X y ⋙ Fiber.fiberInclusion = toProd S X y :=
  Fiber.inducedFunctor_comp _

/-- **The fibres of `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` are `X`**: if `S` acts on `Y` with free translation
automorphisms, then `x ↦ (y, x)` is an equivalence from `X` to the strict fibre over `y`. -/
instance isEquivalence_toProdFiber [HasFreeTranslationAutomorphisms S Y] (y : Y) :
    (toProdFiber S X y).IsEquivalence where
  faithful := ⟨fun {x x'} f g h ↦ by
    have h' := congrArg Fiber.fiberInclusion.map h
    simp only [fiberInclusion_map_toProdFiber_map, toProd_map, inclusion_map] at h'
    have := homMk_prodMkHom_inj (p := ⟨(y, x)⟩) (q := ⟨(y, x')⟩).1 h'
    simpa using this⟩
  full := ⟨fun {x x'} f ↦ by
    -- A morphism over the identity is represented by the unit isomorphism of `y` and some `ψ`.
    have h : (prodProj S Y X).IsHomLift (𝟙 ⟨y⟩) (Fiber.fiberInclusion.map f) := inferInstance
    rw [id_eq_homMk] at h
    obtain ⟨ψ, hψ⟩ := (isHomLift_homMk_iff (p := ⟨(y, x)⟩) (q := ⟨(y, x')⟩)).1 h
    refine ⟨(λₗ x).inv ≫ ψ, Fiber.hom_ext ?_⟩
    rw [fiberInclusion_map_toProdFiber_map, toProd_map, inclusion_map, ← hψ]
    exact congrArg (homMk _) (Prod.hom_ext (by simp) (by simp))⟩
  essSurj := ⟨fun ⟨⟨(y', x)⟩, h⟩ ↦ by
    obtain rfl : y' = y := congrArg of h
    exact ⟨x, ⟨Iso.refl _⟩⟩⟩

/-- The morphism `(y, x) ⟶ (y', t ⊙ₗ x)` represented by `φ : t ⊙ₗ y ⟶ y'` and the identity of
`t ⊙ₗ x`, between objects of the strict fibres over `y` and `y'`. If `S` acts on `Y` with free
translation automorphisms, it is a cocartesian lift of the morphism represented by `φ`. -/
def toProdFiberHom {y y' : Y} {t : S} (φ : t ⊙ₗ y ⟶ y') (x : X) :
    Fiber.fiberInclusion.obj ((toProdFiber S X y).obj x) ⟶
      Fiber.fiberInclusion.obj ((toProdFiber S X y').obj (t ⊙ₗ x)) :=
  homMk t (Prod.mkHom φ (𝟙 (t ⊙ₗ x)))

/-- The morphism `toProdFiberHom φ x` is represented by `φ` and the identity of `t ⊙ₗ x`. -/
lemma toProdFiberHom_def {y y' : Y} {t : S} (φ : t ⊙ₗ y ⟶ y') (x : X) :
    toProdFiberHom φ x =
      homMk (x := ⟨(y, x)⟩) (y := ⟨(y', t ⊙ₗ x)⟩) t (Prod.mkHom φ (𝟙 (t ⊙ₗ x))) :=
  (rfl)

instance isStronglyCocartesian_toProdFiberHom [HasFreeTranslationAutomorphisms S Y] {y y' : Y}
    {t : S} (φ : t ⊙ₗ y ⟶ y') (x : X) :
    (prodProj S Y X).IsStronglyCocartesian (homMk (x := ⟨y⟩) (y := ⟨y'⟩) t φ)
      (toProdFiberHom φ x) :=
  isStronglyCocartesian_homMk φ (𝟙 (t ⊙ₗ x))

/-- The morphisms `toProdFiberHom φ x` are natural in `x`. -/
@[reassoc (attr := simp)]
lemma toProd_map_comp_toProdFiberHom {y y' : Y} {t : S} (φ : t ⊙ₗ y ⟶ y') {x x' : X}
    (f : x ⟶ x') :
    (toProd S X y).map f ≫ toProdFiberHom φ x' =
      toProdFiberHom φ x ≫ (toProd S X y').map (t ⊴ₗ f) := by
  rw [toProd_map, toProd_map, toProdFiberHom_def, toProdFiberHom_def]
  refine (inclusion_map_comp_homMk _ _ _).trans (.trans ?_ (homMk_comp_inclusion_map _ _ _).symm)
  exact congrArg (homMk t) (Prod.hom_ext (by simp)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **The transition functors of `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` are the translations of `X`.** If `S` acts on
`Y` with free translation automorphisms, then for every cocleavage `K` of the projection, the
pushforward along the morphism represented by `φ : t ⊙ₗ y ⟶ y'` corresponds to the functor
`x ↦ t ⊙ₗ x` under the equivalences `TauCeti.MonoidalActionCategory.toProdFiber` of `X` with the
fibres. -/
noncomputable def toProdFiberCompPushforwardIso [HasFreeTranslationAutomorphisms S Y]
    (K : (prodProj S Y X).Cocleavage) {y y' : Y} {t : S} (φ : t ⊙ₗ y ⟶ y') :
    toProdFiber S X y ⋙ K.pushforward (homMk (x := ⟨y⟩) (y := ⟨y'⟩) t φ) ≅
      actionLeft X t ⋙ toProdFiber S X y' :=
  NatIso.ofComponents
    (fun x ↦ Fiber.isoOfIsCocartesian (homMk (x := ⟨y⟩) (y := ⟨y'⟩) t φ)
      (c := (toProdFiber S X y').obj (t ⊙ₗ x)) (K.hom _ ((toProdFiber S X y).obj x))
      (toProdFiberHom φ x))
    fun {x x'} f ↦ K.hom_ext (by
      simp only [Functor.comp_map, Functor.map_comp]
      refine (K.pushforward_map_fac_assoc _ _ _).trans
        (Eq.trans ?_ (Fiber.isoOfIsCocartesian_hom_fac_assoc
          (c := (toProdFiber S X y').obj (t ⊙ₗ x)) _ _ _ _).symm)
      exact (congrArg _ (Fiber.isoOfIsCocartesian_hom_fac
        (c := (toProdFiber S X y').obj (t ⊙ₗ x')) _ _ _)).trans
        (toProd_map_comp_toProdFiberHom φ f))

/-- The isomorphism `toProdFiberCompPushforwardIso K φ` carries the chosen cocartesian morphism out
of `(y, x)` to the one represented by `φ` and the identity of `t ⊙ₗ x`. -/
@[reassoc (attr := simp)]
lemma hom_comp_toProdFiberCompPushforwardIso_hom_app [HasFreeTranslationAutomorphisms S Y]
    (K : (prodProj S Y X).Cocleavage) {y y' : Y} {t : S} (φ : t ⊙ₗ y ⟶ y') (x : X) :
    K.hom (homMk (x := ⟨y⟩) (y := ⟨y'⟩) t φ) ((toProdFiber S X y).obj x) ≫
        Fiber.fiberInclusion.map ((toProdFiberCompPushforwardIso K φ).hom.app x) =
      toProdFiberHom φ x :=
  Fiber.isoOfIsCocartesian_hom_fac (c := (toProdFiber S X y').obj (t ⊙ₗ x)) _ _ _

/-- The inverse of `toProdFiberCompPushforwardIso K φ` carries the cocartesian morphism represented
by `φ` and the identity of `t ⊙ₗ x` to the chosen one. -/
@[reassoc (attr := simp)]
lemma toProdFiberHom_comp_toProdFiberCompPushforwardIso_inv_app
    [HasFreeTranslationAutomorphisms S Y]
    (K : (prodProj S Y X).Cocleavage) {y y' : Y} {t : S} (φ : t ⊙ₗ y ⟶ y') (x : X) :
    toProdFiberHom φ x ≫
        Fiber.fiberInclusion.map ((toProdFiberCompPushforwardIso K φ).inv.app x) =
      K.hom (homMk (x := ⟨y⟩) (y := ⟨y'⟩) t φ) ((toProdFiber S X y).obj x) :=
  Fiber.isoOfIsCocartesian_inv_fac (c := (toProdFiber S X y').obj (t ⊙ₗ x)) _ _ _

end Fiber

end TauCeti.MonoidalActionCategory
