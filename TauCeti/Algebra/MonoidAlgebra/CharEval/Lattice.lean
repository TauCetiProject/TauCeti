/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.Projective
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PrescribedValues
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing

/-!
# Point separation for a split torus

Characters with values in a domain with infinitely many units distinguish
the elements of a free abelian group. Artin's independence of characters then
distinguishes elements of the group algebra, including in positive characteristic.
-/

public section

/-- A regular function on a split torus is determined by evaluating at the
images of monoid-valued characters, provided that the units have infinite image
in the domain of values. -/
theorem MonoidAlgebra.eq_of_forall_lift_comp_eq_of_projective
    {R A K X : Type*} [CommSemiring R] [CommRing A] [IsDomain A] [Algebra R A]
    [FaithfulSMul R A] [CommMonoid K]
    [AddCommGroup X] [Module.Projective ℤ X] (σ : K →* A)
    (hσ : Set.Infinite (Set.range (Units.map σ)))
    {a b : MonoidAlgebra R (Multiplicative X)}
    (h : ∀ χ : Multiplicative X →* K,
      lift R A _ (σ.comp χ) a = lift R A _ (σ.comp χ) b) : a = b := by
  let P : Multiplicative X →* (Multiplicative X →* K) →* A :=
    (MonoidHom.compHom σ).comp MonoidHom.eval
  refine eq_of_forall_lift_mul_flip_eq (P := P) (r := 1) (by simp)
    (Function.Injective.injOn fun x y hxy ↦ ?_) fun χ ↦ ?_
  · have : Module.Projective ℤ (Additive (Multiplicative X)) :=
      .of_equiv' (AddEquiv.additiveMultiplicative X).symm.toIntLinearEquiv
    refine div_eq_one.mp
      (TauCeti.DiagonalizableGroup.eq_one_of_forall_monoidHom_apply_map_eq_one
        (Units.map σ) hσ fun ψ ↦ ?_)
    rw [map_div, map_div, div_eq_one]
    exact Units.ext (DFunLike.congr_fun hxy ((Units.coeHom K).comp ψ))
  · rw [one_mul]
    exact h χ
