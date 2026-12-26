/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Automorphisms of an object with scalar endomorphisms

Let `X` be an object of an `R`-linear category whose endomorphisms are exactly the scalars, that is,
the structure map `R → End X` is bijective. Then the automorphisms of `X` are exactly the units of
`R`, acting by multiplication.

## Main definitions

* `CategoryTheory.Aut.unitsEquivAut`: the group isomorphism `Rˣ ≃* Aut X`.
-/

public section

namespace CategoryTheory.Aut

universe w v u

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {X : C} (h : Function.Bijective (algebraMap R (End X)))

/-- If the endomorphisms of `X` are exactly the scalars, the automorphisms of `X` are the units of
`R`. The unit `u` corresponds to multiplication by `u`. -/
noncomputable def unitsEquivAut : Rˣ ≃* Aut X :=
  (Units.mapEquiv (RingEquiv.ofBijective _ h).toMulEquiv).trans (unitsEndEquivAut X)

/-- The automorphism that corresponds to a unit `u` is multiplication by `u`. -/
@[simp]
theorem unitsEquivAut_apply_asIso_hom (u : Rˣ) :
    (unitsEquivAut h u).asIso.hom = (u : R) • 𝟙 X :=
  -- By definition the automorphism of a unit has the image under `algebraMap` as its morphism.
  End.algebraMap_asHom _

/-- The inverse of the automorphism that corresponds to a unit `u` is multiplication by `u⁻¹`. -/
@[simp]
theorem unitsEquivAut_apply_asIso_inv (u : Rˣ) :
    (unitsEquivAut h u).asIso.inv = ((u⁻¹ : Rˣ) : R) • 𝟙 X := by
  rw [← unitsEquivAut_apply_asIso_hom h, map_inv, inv_asIso, Iso.symm_hom]

end CategoryTheory.Aut
