/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing
import TauCeti.Algebra.Polynomial.Laurent.Detection

/-!
# Point separation for a split torus

Characters with values in a domain with infinitely many units distinguish
the elements of a free abelian group. Artin's independence of characters then
distinguishes elements of the group algebra, including in positive characteristic.
-/

public section

/-- A regular function on a split torus is determined by its points over any
faithful algebra that is a domain with infinitely many units. The lattice can
have arbitrary rank. -/
theorem MonoidAlgebra.eq_of_forall_algHom_apply_eq_of_projective
    {R A X : Type*} [CommSemiring R] [CommRing A] [IsDomain A] [Infinite Aˣ]
    [Algebra R A] [FaithfulSMul R A] [AddCommGroup X] [Module.Projective ℤ X]
    {a b : MonoidAlgebra R (Multiplicative X)}
    (h : ∀ φ : MonoidAlgebra R (Multiplicative X) →ₐ[R] A, φ a = φ b) : a = b := by
  let P : Multiplicative X →* (Multiplicative X →* Aˣ) →* A :=
    (MonoidHom.compHom (Units.coeHom A)).comp MonoidHom.eval
  have hP : Function.Injective P := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    apply Module.eval_apply_injective ℤ
    refine LinearMap.ext fun f ↦ Units.val_zpow_injective_of_infinite A (funext fun u ↦ ?_)
    exact DFunLike.congr_fun hxy ((zpowersHom Aˣ u).comp f.toAddMonoidHom.toMultiplicative)
  exact MonoidAlgebra.eq_of_forall_lift_mul_flip_eq (r := 1) (fun _ ↦ one_ne_zero)
    hP.injOn (fun _ ↦ h _)
