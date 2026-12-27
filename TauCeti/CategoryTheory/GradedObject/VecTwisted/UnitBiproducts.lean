/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Biproducts
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous

/-!
# Finite biproducts of the tensor unit

Over a field, an object supported only in degree one is a finite biproduct of
units. The comparison uses a finite basis of its degree-one component and the
native degreewise product model for finite biproducts. Zero objects are included.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

section Ring

variable {k G : Type u} [CommRing k] [Monoid G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- The native degreewise product of `N` copies of the tensor unit. -/
@[expose]
def unitPi (N : ℕ) : VecTwisted k G c := pi fun _ : Fin N ↦ 𝟙_ _

/-- A finite product of units has zero components outside degree one. -/
theorem isZero_unitPi_obj (N : ℕ) (g : Additive G) (hg : g ≠ 0) :
    IsZero ((unitPi (k := k) (G := G) (c := c) N).obj g) := by
  rw [unitPi, pi_obj, ModuleCat.isZero_iff_subsingleton]
  have : Subsingleton ((𝟙_ (VecTwisted k G c)).obj g) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_tensorUnit_obj hg)
  exact inferInstanceAs (Subsingleton (Fin N → (𝟙_ (VecTwisted k G c)).obj g))

/-- The degreewise product is the actual categorical finite biproduct of units. -/
@[expose]
def unitPiIsoBiproduct (N : ℕ) : unitPi (k := k) (G := G) (c := c) N ≅
    ⨁ fun _ : Fin N ↦ 𝟙_ (VecTwisted k G c) := by
  have e := biproduct.uniqueUpToIso (fun _ : Fin N ↦ 𝟙_ (VecTwisted k G c))
    (piBiconeIsBilimit _)
  rw [piBicone_pt] at e
  exact e

/-- Isomorphism to a finite biproduct of units forces every non-unit component to
be zero. This also covers the empty biproduct. -/
theorem isZero_obj_of_iso_unitBiproduct {X : VecTwisted k G c} {N : ℕ}
    (e : X ≅ ⨁ fun _ : Fin N ↦ 𝟙_ (VecTwisted k G c)) (g : Additive G) (hg : g ≠ 0) :
    IsZero (X.obj g) := by
  let e' := e ≪≫ (unitPiIsoBiproduct (k := k) (G := G) (c := c) N).symm
  exact (((CategoryTheory.GradedObject.eval g).mapIso ((forget c).mapIso e')).isZero_iff).2
    (isZero_unitPi_obj N g hg)

end Ring

variable {k G : Type u} [Field k] [Monoid G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- A basis in degree one gives an explicit finite-unit-product decomposition;
the comparisons in all other degrees are the unique maps between zero objects. -/
@[expose]
def isoUnitPiOfSupportZero (X : VecTwisted k G c)
    (hX : ∀ g : Additive G, g ≠ 0 → IsZero (X.obj g)) :
    X ≅ unitPi (k := k) (G := G) (c := c) (Module.finrank k (X.obj 0)) :=
  ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ fun g ↦ by
    by_cases hg : g = 0
    · subst g
      rw [unitPi, pi_obj]
      exact ((Module.finBasis k (X.obj 0)).equivFun.trans
        (LinearEquiv.piCongrRight fun _ ↦ (unitCoeff (R := k) (G := G) (c := c)).symm)).toModuleIso
    · exact (hX g hg).iso (isZero_unitPi_obj _ g hg))

/-- Every object supported in degree one is a genuine finite biproduct of units. -/
theorem exists_iso_unitBiproduct_of_supportZero (X : VecTwisted k G c)
    (hX : ∀ g : Additive G, g ≠ 0 → IsZero (X.obj g)) :
    ∃ N : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin N ↦ 𝟙_ (VecTwisted k G c)) :=
  ⟨_, ⟨isoUnitPiOfSupportZero X hX ≪≫ unitPiIsoBiproduct _⟩⟩


end TauCeti.VecTwisted
