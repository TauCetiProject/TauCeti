/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Biproducts
public import TauCeti.CategoryTheory.Monoidal.SumOfUnits
import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous

/-!
# Sums of units in `VecTwisted`

A sum of units (`TauCeti.IsSumOfUnits`) has zero components outside the identity degree
`0 : Additive G`. Over a field the converse holds: an object supported only in the identity degree
is a sum of units, using a finite basis of its identity-degree component and the degreewise
product model for finite biproducts. Zero objects are included.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

section Ring

variable {k G : Type u} [CommRing k] [Monoid G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- A finite product of units has zero components outside the identity degree. -/
private theorem isZero_pi_tensorUnit_obj (ι : Type) [Finite ι] {g : Additive G} (hg : g ≠ 0) :
    IsZero ((pi fun _ : ι ↦ 𝟙_ (VecTwisted k G c)).obj g) := by
  rw [pi_obj, ModuleCat.isZero_iff_subsingleton]
  have : Subsingleton ((𝟙_ (VecTwisted k G c)).obj g) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_tensorUnit_obj hg)
  exact inferInstanceAs (Subsingleton (ι → (𝟙_ (VecTwisted k G c)).obj g))

/-- A sum of units has zero components outside the identity degree. This also covers the
empty sum. -/
theorem isZero_obj_of_isSumOfUnits {X : VecTwisted k G c} (hX : IsSumOfUnits X)
    (g : Additive G) (hg : g ≠ 0) : IsZero (X.obj g) := by
  obtain ⟨ι, _, ⟨e⟩⟩ := isSumOfUnits_iff.mp hX
  have b := biproduct.uniqueUpToIso (fun _ : ι ↦ 𝟙_ (VecTwisted k G c)) (piBiconeIsBilimit _)
  rw [piBicone_pt] at b
  exact (((CategoryTheory.GradedObject.eval g).mapIso
    ((forget c).mapIso (e ≪≫ b.symm))).isZero_iff).2 (isZero_pi_tensorUnit_obj ι hg)

end Ring

variable {k G : Type u} [Field k] [Monoid G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- Over a field, every object with zero components outside the identity degree is a sum of
units: a basis of its identity-degree component identifies it with a finite product of units, and
the comparisons in all other degrees are the unique maps between zero objects. -/
theorem isSumOfUnits_of_isZero_obj (X : VecTwisted k G c)
    (hX : ∀ g : Additive G, g ≠ 0 → IsZero (X.obj g)) : IsSumOfUnits X := by
  let N := Module.finrank k (X.obj 0)
  let e : X ≅ pi fun _ : Fin N ↦ 𝟙_ (VecTwisted k G c) :=
    ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ fun g ↦ by
      by_cases hg : g = 0
      · subst g
        rw [pi_obj]
        exact ((Module.finBasis k (X.obj 0)).equivFun.trans
          (LinearEquiv.piCongrRight fun _ ↦
            (unitCoeff (R := k) (G := G) (c := c)).symm)).toModuleIso
      · exact (hX g hg).iso (isZero_pi_tensorUnit_obj _ hg))
  have b := biproduct.uniqueUpToIso (fun _ : Fin N ↦ 𝟙_ (VecTwisted k G c)) (piBiconeIsBilimit _)
  rw [piBicone_pt] at b
  exact .mk (e ≪≫ b)

end TauCeti.VecTwisted
