/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The second isomorphism theorem for subobjects

For subobjects `S` and `T` of an object `A` of an abelian category, the inclusion of `S` into
`S ⊔ T` followed by the projection onto `(S ⊔ T) / T` is an epimorphism with kernel `S ⊓ T`, so
it identifies `S / (S ⊓ T)` with `(S ⊔ T) / T`. This is the categorical form of the second
isomorphism theorem (compare `LinearMap.quotientInfEquivSupQuotient` for submodules). It is used
to compare the quotients cut out by two subobjects, for instance to show that the classes in a
Grothendieck group of `S ⊔ T` and `S ⊓ T` add up to those of `S` and `T`.

## Main definitions

* `CategoryTheory.Subobject.cokernelOfLEInfIsoCokernelOfLESup`: the isomorphism
  `S / (S ⊓ T) ≅ (S ⊔ T) / T`, induced by the inclusion of `S` into `S ⊔ T`
  (`CategoryTheory.Subobject.π_cokernelOfLEInfIsoCokernelOfLESup_hom`).

## Main results

* `CategoryTheory.Subobject.kernelSubobject_ofLE_sup_comp_π` and the instance
  `CategoryTheory.Subobject.epi_ofLE_sup_comp_π`: the map `S ⟶ (S ⊔ T) / T` has kernel `S ⊓ T`
  and is an epimorphism.
-/

public section

open CategoryTheory Limits TauCeti

universe v u

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C] {A : C} (S T : Subobject A)

/-- The kernel of the inclusion of `S` into `S ⊔ T` followed by the projection onto
`(S ⊔ T) / T` is `S ⊓ T`, seen inside `S`. -/
lemma kernelSubobject_ofLE_sup_comp_π :
    kernelSubobject (ofLE S (S ⊔ T) le_sup_left ≫ cokernel.π (ofLE T (S ⊔ T) le_sup_right)) =
      (pullback S.arrow).obj (S ⊓ T) := by
  have hS : (pullback S.arrow).obj S = ⊤ := by simpa using pullback_self S.arrow
  calc _ = (pullback (ofLE S (S ⊔ T) le_sup_left)).obj
          (kernelSubobject (cokernel.π (ofLE T (S ⊔ T) le_sup_right))) :=
        (pullback_kernelSubobject _ _).symm
    -- The kernel of the projection onto `(S ⊔ T) / T` is `T`, seen inside `S ⊔ T`.
    _ = (pullback (ofLE S (S ⊔ T) le_sup_left)).obj ((pullback (S ⊔ T).arrow).obj T) := by
        rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory, pullback_arrow_of_le]
    _ = (pullback S.arrow).obj T := by rw [← pullback_comp, ofLE_arrow]
    _ = (pullback S.arrow).obj (S ⊓ T) := by simp [inf_pullback, hS]

/-- The inclusion of `S` into `S ⊔ T` followed by the projection onto `(S ⊔ T) / T` is an
epimorphism: the preimage of its image contains both `S` and `T`. -/
instance epi_ofLE_sup_comp_π :
    Epi (ofLE S (S ⊔ T) le_sup_left ≫ cokernel.π (ofLE T (S ⊔ T) le_sup_right)) := by
  let P := SubquotientPresentation.quotient T (S ⊔ T) le_sup_right
  rw [← imageSubobject_eq_top_iff_epi, ← P.preimage_eq_Z_iff]
  refine le_antisymm (P.preimage_le_Z _) (sup_le (le_of_factors ?_) (P.B_le_preimage _))
  rw [← ofLE_arrow (le_sup_left : S ≤ S ⊔ T)]
  refine (P.factors_preimage_iff _ _).2 ?_
  rw [SubquotientPresentation.π_quotient]
  exact (imageSubobject_le_iff_factors _ _).1 le_rfl

/-- **The second isomorphism theorem.** For subobjects `S` and `T`, the quotient `S / (S ⊓ T)` is
isomorphic to `(S ⊔ T) / T`, through the map induced by the inclusion of `S` into `S ⊔ T`. -/
noncomputable def cokernelOfLEInfIsoCokernelOfLESup :
    cokernel (ofLE (S ⊓ T) S _root_.inf_le_left) ≅ cokernel (ofLE T (S ⊔ T) le_sup_right) :=
  (SubquotientPresentation.ofEpi _root_.inf_le_left _ (kernelSubobject_ofLE_sup_comp_π S T)).iso

/-- The isomorphism `CategoryTheory.Subobject.cokernelOfLEInfIsoCokernelOfLESup` is induced by the
inclusion of `S` into `S ⊔ T`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEInfIsoCokernelOfLESup_hom :
    cokernel.π (ofLE (S ⊓ T) S _root_.inf_le_left) ≫ (cokernelOfLEInfIsoCokernelOfLESup S T).hom =
      ofLE S (S ⊔ T) le_sup_left ≫ cokernel.π (ofLE T (S ⊔ T) le_sup_right) :=
  (SubquotientPresentation.cokernel_π_iso_hom _).trans
    (SubquotientPresentation.π_ofEpi _root_.inf_le_left _ (kernelSubobject_ofLE_sup_comp_π S T))

end CategoryTheory.Subobject
