/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The fibre of a morphism of schemes over the identity of its base

For a morphism of schemes `f : X ⟶ S`, the second projection identifies the fibre product
`S ×_S X` over the identity of `S` with `X`. In particular this fibre is integral when `X` is,
and a section of `f` lifts to a section of the first projection.

## Main declarations

* `AlgebraicGeometry.identityFiberIso`: the isomorphism `S ×_S X ≅ X`.
* `AlgebraicGeometry.identityFiberPoint`: the lift of a section of `f` to the fibre over the
  identity.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The fibre of `f : X ⟶ S` over the identity of `S` is `X`, through the second projection. -/
def identityFiberIso : pullback (𝟙 S) f ≅ X :=
  asIso (pullback.snd (𝟙 S) f)

@[simp]
lemma identityFiberIso_hom : (identityFiberIso f).hom = pullback.snd (𝟙 S) f :=
  asIso_hom _

lemma identityFiberIso_hom_comp : (identityFiberIso f).hom ≫ f = pullback.fst (𝟙 S) f := by
  rw [identityFiberIso_hom, ← pullback.condition, Category.comp_id]

lemma identityFiberIso_inv_comp : (identityFiberIso f).inv ≫ pullback.fst (𝟙 S) f = f :=
  (Iso.inv_comp_eq _).2 (identityFiberIso_hom_comp f).symm

/-- The fibre of a morphism from an integral scheme over the identity of its base is integral. -/
instance isIntegral_pullback_id [IsIntegral X] : IsIntegral (pullback (𝟙 S) f) :=
  IsIntegral.of_isIso (X := X) (identityFiberIso f).inv

/-- A section `x₀` of `f` as a section of the fibre of `f` over the identity of `S`. -/
def identityFiberPoint : S ⟶ pullback (𝟙 S) f :=
  pullback.lift (𝟙 S) x₀ (by rw [Category.id_comp, hx₀])

@[simp]
lemma identityFiberPoint_fst : identityFiberPoint f hx₀ ≫ pullback.fst (𝟙 S) f = 𝟙 S :=
  pullback.lift_fst _ _ _

@[simp]
lemma identityFiberPoint_snd : identityFiberPoint f hx₀ ≫ pullback.snd (𝟙 S) f = x₀ :=
  pullback.lift_snd _ _ _

end

end AlgebraicGeometry
