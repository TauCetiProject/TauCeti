/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic

/-!
# Refinements of pullbacks of an action groupoid

Let a group `G` act on `M`, and let `σ : X → M` and `τ : Y → M` be two maps. The pullback of the
action groupoid `G ⋉ M` along `σ`, Mathlib's induced category
`CategoryTheory.InducedCategory (ActionCategory G M) (fun x ↦ ActionCategory.objEquiv G M (σ x))`,
has the points of `X` as objects and the elements `g` with `g • σ x = σ x'` as arrows from `x` to
`x'`. A *refinement* of `σ` by `τ` is a map
`φ : Y → X` with labels `b : Y → G` such that

`b y • σ (φ y) = τ y`.

It moves the point `σ (φ y)` along its orbit to `τ y`, and it induces a functor from the pullback
along `τ` to the pullback along `σ` (`CategoryTheory.InducedCategory.actionCategoryRefine`), which
is `φ` on objects and sends an arrow from `y` to `y'` labelled `g` to the arrow from `φ y` to
`φ y'` labelled `(b y')⁻¹ * g * b y`. The labels `b` are the components of a natural isomorphism
between this functor followed by the inclusion of the pullback along `σ` into `G ⋉ M`, and the
inclusion of the pullback along `τ` (`CategoryTheory.InducedCategory.actionCategoryRefineIso`). So
the functor is always fully faithful, and it is an equivalence as soon as every point `σ x` lies
in the orbit of some `τ y`.

## Main declarations

* `CategoryTheory.InducedCategory.actionCategoryRefine`: the functor of a refinement.
* `CategoryTheory.InducedCategory.actionCategoryRefineIso`: its compatibility with the inclusions
  into the action groupoid.
* `CategoryTheory.InducedCategory.actionCategoryRefine_id_one`,
  `CategoryTheory.InducedCategory.actionCategoryRefine_comp_actionCategoryRefine`: it is functorial
  in the refinement.
* `CategoryTheory.InducedCategory.essSurj_actionCategoryRefine`: it is essentially surjective when
  every point `σ x` lies in the orbit of some `τ y`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.4.
-/

public section

namespace CategoryTheory.InducedCategory

variable {G M X Y : Type*} [Group G] [MulAction G M] {σ : X → M} {τ : Y → M} {φ : Y → X}
  {b : Y → G}

/-- **The functor of a refinement.** If `b y • σ (φ y) = τ y` for all `y`, the functor from the
pullback of `G ⋉ M` along `τ` to its pullback along `σ` which is `φ` on objects and sends an arrow
from `y` to `y'` labelled `g` to the arrow from `φ y` to `φ y'` labelled `(b y')⁻¹ * g * b y`. -/
def actionCategoryRefine (h : ∀ y, b y • σ (φ y) = τ y) :
    InducedCategory (ActionCategory G M) (fun y : Y ↦ ActionCategory.objEquiv G M (τ y)) ⥤
      InducedCategory (ActionCategory G M) (fun x : X ↦ ActionCategory.objEquiv G M (σ x)) where
  obj y := φ y
  map {y y'} a := homMk (Functor.Elements.homMk ((b y')⁻¹ * a.hom.hom * b y) (by
    have ha : a.hom.hom • τ y = τ y' := ActionCategory.hom_smul a.hom
    -- The action functor sends the label `g` to `g • ·`.
    change ((b y')⁻¹ * a.hom.hom * b y) • σ (φ y) = σ (φ y')
    rw [mul_smul, mul_smul, h, ha, ← h y', inv_smul_smul]))
  map_id y := InducedCategory.hom_ext <| Functor.Elements.hom_ext <|
    -- Identity arrows are labelled by `1`, by `ActionCategory.id_hom`.
    show (b y)⁻¹ * 1 * b y = 1 by simp
  map_comp a a' := InducedCategory.hom_ext <| Functor.Elements.hom_ext <| by
    simp [ActionCategory.comp_hom, mul_assoc]

variable (h : ∀ y, b y • σ (φ y) = τ y)

/-- The functor of a refinement is `φ` on objects. -/
@[simp]
theorem actionCategoryRefine_obj (y : Y) : (actionCategoryRefine h).obj y = φ y :=
  (rfl)

/-- The object map of the functor of a refinement is `φ`. -/
theorem actionCategoryRefine_obj_eq : (actionCategoryRefine h).obj = φ :=
  (rfl)

/-- The functor of a refinement sends an arrow from `y` to `y'` labelled `g` to the arrow labelled
`(b y')⁻¹ * g * b y`. -/
@[simp]
theorem actionCategoryRefine_map_hom_hom {y y' : InducedCategory (ActionCategory G M)
    fun y : Y ↦ ActionCategory.objEquiv G M (τ y)} (a : y ⟶ y') :
    ((actionCategoryRefine h).map a).hom.hom = (b y')⁻¹ * a.hom.hom * b y :=
  (rfl)

/-- **A refinement does not change the inclusion into the action groupoid.** The labels `b y`, as
arrows of `G ⋉ M` from `σ (φ y)` to `τ y`, are a natural isomorphism from the functor of the
refinement followed by the inclusion of the pullback along `σ` to the inclusion of the pullback
along `τ`. -/
noncomputable def actionCategoryRefineIso :
    actionCategoryRefine h ⋙ inducedFunctor (fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ≅
      inducedFunctor fun y : Y ↦ ActionCategory.objEquiv G M (τ y) :=
  NatIso.ofComponents (fun y ↦ asIso (Functor.Elements.homMk (b y) (h y))) fun {y y'} a ↦
    Functor.Elements.hom_ext <| by simp [ActionCategory.comp_hom, mul_assoc]

/-- The natural isomorphism of a refinement is labelled `b y` at `y`. -/
@[simp]
theorem actionCategoryRefineIso_hom_app_hom (y : Y) :
    ((actionCategoryRefineIso h).hom.app y).hom = b y :=
  (rfl)

/-- The inverse of the natural isomorphism of a refinement is labelled `(b y)⁻¹` at `y`. -/
@[simp]
theorem actionCategoryRefineIso_inv_app_hom (y : Y) :
    ((actionCategoryRefineIso h).inv.app y).hom = (b y)⁻¹ := by
  rw [← Iso.app_inv, ← IsIso.Iso.inv_hom, ActionCategory.inv_hom, Iso.app_hom,
    actionCategoryRefineIso_hom_app_hom]

/-- The functor of the identity refinement, with all labels `1`, is the identity functor. -/
@[simp]
theorem actionCategoryRefine_id_one :
    actionCategoryRefine (σ := σ) (φ := id) (b := fun _ ↦ (1 : G)) (fun x ↦ one_smul G (σ x)) =
      𝟭 _ :=
  Functor.hext (fun _ ↦ rfl) fun _ _ a ↦ heq_of_eq <|
    InducedCategory.hom_ext <| Functor.Elements.hom_ext <| by simp

/-- **Composite refinements.** The functor of a refinement `(ψ, c)` of `τ` by `ρ` followed by the
functor of `(φ, b)` is the functor of the refinement of `σ` by `ρ` along `φ ∘ ψ` with labels
`c z * b (ψ z)`. -/
theorem actionCategoryRefine_comp_actionCategoryRefine {Z : Type*} {ρ : Z → M} {ψ : Z → Y}
    {c : Z → G} (h' : ∀ z, c z • τ (ψ z) = ρ z) :
    actionCategoryRefine h' ⋙ actionCategoryRefine h =
      actionCategoryRefine (φ := φ ∘ ψ) (b := fun z ↦ c z * b (ψ z))
        fun z ↦ by rw [mul_smul, Function.comp_apply, h, h'] :=
  Functor.hext (fun _ ↦ rfl) fun _ _ a ↦ heq_of_eq <|
    InducedCategory.hom_ext <| Functor.Elements.hom_ext <| by simp [mul_assoc]

/-- The functor of a refinement is faithful. -/
instance faithful_actionCategoryRefine : (actionCategoryRefine h).Faithful :=
  have : (actionCategoryRefine h ⋙ inducedFunctor
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)).Faithful :=
    .of_iso (actionCategoryRefineIso h).symm
  .of_comp _ (inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x))

/-- The functor of a refinement is full: conjugation by the labels `b` is a bijection from the
elements carrying `τ y` to `τ y'` to the elements carrying `σ (φ y)` to `σ (φ y')`. -/
instance full_actionCategoryRefine : (actionCategoryRefine h).Full :=
  have : (actionCategoryRefine h ⋙ inducedFunctor
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)).Full :=
    .of_iso (actionCategoryRefineIso h).symm
  .of_comp_faithful _ (inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x))

/-- The functor of a refinement is essentially surjective when every point `σ x` lies in the orbit
of some `τ y`, for instance when the image of `τ` meets every orbit of `G` on `M`. -/
theorem essSurj_actionCategoryRefine (hcov : ∀ x : X, ∃ g : G, ∃ y : Y, g • τ y = σ x) :
    (actionCategoryRefine h).EssSurj where
  mem_essImage x := by
    obtain ⟨g, y, hg⟩ := hcov x
    have hy : (g * b y) • σ (φ y) = σ x := by rw [mul_smul, h, hg]
    obtain ⟨f⟩ := ActionCategory.nonempty_hom_iff.2 ⟨g * b y, hy⟩
    exact ⟨y, ⟨isoMk ((Groupoid.isoEquivHom _ _).symm f)⟩⟩

end CategoryTheory.InducedCategory
