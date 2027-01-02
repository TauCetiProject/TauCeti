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

An infinite family of units detects powers of any integral linear form on a
projective lattice. The dual separates lattice elements, so Artin's independence
of characters distinguishes elements of the group algebra in every characteristic.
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
  · apply Multiplicative.toAdd.injective
    apply Module.eval_apply_injective ℤ
    refine LinearMap.ext fun f ↦ ?_
    apply Units.val_zpow_injective_of_infinite_range (Units.map σ) hσ
    funext u
    -- Test this linear form at every unit before applying the coefficient map.
    let d := (zpowersHom Kˣ u).comp f.toAddMonoidHom.toMultiplicative
    have he := DFunLike.congr_fun hxy ((Units.coeHom K).comp d)
    change ((Units.map σ u ^ f x.toAdd : Aˣ) : A) =
      ((Units.map σ u ^ f y.toAdd : Aˣ) : A)
    rw [← map_zpow, ← map_zpow]
    exact he
  · rw [one_mul]
    exact h χ
