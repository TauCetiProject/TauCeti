/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import TauCeti.CategoryTheory.FiberedCategory.Cartesian.Basic

/-!
# Pullbacks in the Grothendieck construction

Let `F` be a contravariant pseudofunctor from a category `𝒮` to categories, and `∫ᶜ F` its
Grothendieck construction. A morphism `q : x ⟶ y` of `∫ᶜ F` whose fibre component is an isomorphism
exhibits the fibre of `x` as the pullback of the fibre of `y`. Such a morphism is strongly cartesian
(`CategoryTheory.Pseudofunctor.CoGrothendieck.isStronglyCartesian_of_isIso_fiber`), so a morphism to
`x` is the same as a morphism to `y` with a factorization of its base through `q.base`.

If moreover the base of `q` is the projection of a fibre product `x.base = y.base ×_S T` in `𝒮`,
then a morphism `z ⟶ x` is the same as a morphism `z ⟶ y` and a morphism `z.base ⟶ T` which agree
over `S`: this file constructs the morphism to `x` with given components
(`CategoryTheory.Pseudofunctor.CoGrothendieck.liftOfIsPullback`) and shows that a morphism is
determined by them (`CategoryTheory.Pseudofunctor.CoGrothendieck.hom_ext_of_isPullback`). For
instance, for a scheme `X` over `S` with a sheaf of modules `M` and a morphism `T ⟶ S`, this
describes the morphisms to the pair of `X ×_S T` and the pullback of `M`.

## Main definitions

* `CategoryTheory.Pseudofunctor.CoGrothendieck.liftOfIsPullback`: the morphism to `x` with given
  components.

## Main results

* `CategoryTheory.Pseudofunctor.CoGrothendieck.hom_ext_of_isIso_fiber` and
  `CategoryTheory.Pseudofunctor.CoGrothendieck.hom_ext_of_isPullback`: extensionality for morphisms
  to `x`.
* `CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso_comp_fiber`: cancellation for
  morphisms whose fibre component is an isomorphism.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Bicategory CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

variable {x y z : ∫ᶜ F}

/-- Two morphisms with the same base are equal if their composites with a morphism `q` agree, when
the fibre component of `q` is an isomorphism. -/
theorem hom_ext_of_isIso_fiber (q : x ⟶ y) [IsIso q.fiber] {φ ψ : z ⟶ x} (hb : φ.base = ψ.base)
    (h : φ ≫ q = ψ ≫ q) : φ = ψ := by
  have := isStronglyCartesian_of_isIso_fiber q
  have h₁ : IsHomLift (forget F) φ.base φ := IsHomLift.map (forget F) φ
  have h₂ : IsHomLift (forget F) φ.base ψ := hb ▸ IsHomLift.map (forget F) ψ
  exact IsStronglyCartesian.ext (forget F) q.base q φ.base h

/-- If the fibre components of `φ` and `ψ` are isomorphisms, so is that of `φ ≫ ψ`. -/
instance isIso_comp_fiber (φ : x ⟶ y) (ψ : y ⟶ z) [IsIso φ.fiber] [IsIso ψ.fiber] :
    IsIso (φ ≫ ψ).fiber := by
  have h₁ := isStronglyCartesian_of_isIso_fiber φ
  have h₂ := isStronglyCartesian_of_isIso_fiber ψ
  have : IsStronglyCartesian (forget F) (φ ≫ ψ).base (φ ≫ ψ) := .comp (p := forget F)
  exact isIso_fiber_of_isStronglyCartesian (φ ≫ ψ)

/-- If the fibre components of `q` and of `φ ≫ q` are isomorphisms, so is that of `φ`. -/
theorem isIso_fiber_of_isIso_comp_fiber (φ : z ⟶ x) (q : x ⟶ y) [IsIso q.fiber]
    [IsIso (φ ≫ q).fiber] : IsIso φ.fiber := by
  have h₁ := isStronglyCartesian_of_isIso_fiber q
  have h₂ : IsStronglyCartesian (forget F) (φ.base ≫ q.base) (φ ≫ q) :=
    isStronglyCartesian_of_isIso_fiber (φ ≫ q)
  have h₃ : IsHomLift (forget F) φ.base φ := IsHomLift.map (forget F) φ
  have : IsStronglyCartesian (forget F) φ.base φ := .of_comp (p := forget F) (g := q.base) (ψ := q)
  exact isIso_fiber_of_isStronglyCartesian φ

section IsPullback

variable {q : x ⟶ y} [IsIso q.fiber] {S T : 𝒮} {p : y.base ⟶ S} {r : x.base ⟶ T} {t : T ⟶ S}

/-- If the base of `q : x ⟶ y` is the projection of a fibre product `y.base ×_S T` and the fibre
component of `q` is an isomorphism, a morphism to `x` is determined by its components to `y` and to
`T`. -/
theorem hom_ext_of_isPullback (hq : IsPullback q.base r p t) {φ ψ : z ⟶ x} (h : φ ≫ q = ψ ≫ q)
    (h' : φ.base ≫ r = ψ.base ≫ r) : φ = ψ :=
  hom_ext_of_isIso_fiber q (hq.hom_ext (by simpa using congrArg Hom.base h) h') h

/-- Existence of `liftOfIsPullback`, because `q` is strongly cartesian. -/
private theorem exists_liftOfIsPullback (hq : IsPullback q.base r p t) (φ : z ⟶ y)
    (b : z.base ⟶ T) (w : φ.base ≫ p = b ≫ t) :
    ∃ ψ : z ⟶ x, ψ.base = hq.lift φ.base b w ∧ ψ ≫ q = φ :=
  have : IsStronglyCartesian (forget F) ((forget F).map q) q := isStronglyCartesian_of_isIso_fiber q
  IsStronglyCartesian.exists_map_eq_comp_eq (forget F) φ q _ (hq.lift_fst _ _ w)

/-- Let the base of `q : x ⟶ y` be the projection of a fibre product `y.base ×_S T`, and the fibre
component of `q` an isomorphism. This is the morphism to `x` with given components to `y` and to
`T`. -/
noncomputable def liftOfIsPullback (hq : IsPullback q.base r p t) (φ : z ⟶ y) (b : z.base ⟶ T)
    (w : φ.base ≫ p = b ≫ t) : z ⟶ x :=
  (exists_liftOfIsPullback hq φ b w).choose

/-- The base of `liftOfIsPullback` is the lift of the bases to the fibre product. -/
@[simp]
theorem liftOfIsPullback_base (hq : IsPullback q.base r p t) (φ : z ⟶ y) (b : z.base ⟶ T)
    (w : φ.base ≫ p = b ≫ t) : (liftOfIsPullback hq φ b w).base = hq.lift φ.base b w :=
  (exists_liftOfIsPullback hq φ b w).choose_spec.1

/-- The component of `liftOfIsPullback` to `y`. -/
@[reassoc (attr := simp)]
theorem liftOfIsPullback_comp (hq : IsPullback q.base r p t) (φ : z ⟶ y) (b : z.base ⟶ T)
    (w : φ.base ≫ p = b ≫ t) : liftOfIsPullback hq φ b w ≫ q = φ :=
  (exists_liftOfIsPullback hq φ b w).choose_spec.2

end IsPullback

end CategoryTheory.Pseudofunctor.CoGrothendieck
