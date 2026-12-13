/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Depletion
import TauCeti.NumberTheory.ModularForms.Newforms.Satake

/-!
# The Euler factor at three in level 27

A newform of weight two, level 27 and trivial character has `a₃ = 0` and local denominator
`P₃(X) = 1`. Its 3-depletion, taken at level 81, has the same entire L-function.
-/

open HeckeRing.GL2 UpperHalfPlane

example (f : Newform 27 2) (hχ : f.dirichletLift = 1) :
    (qExpansion 1 f.toCuspForm).coeff 3 = 0 ∧
      (∀ x : ℂ, ((f.satakeParameters 3).map fun α ↦ 1 - α * x).prod = 1) ∧
      ModularForm.L (by decide) (CuspForm.depletion 3 (L := 81) (by decide) (by decide)
        f.toCuspForm) = ModularForm.L (by decide) f.toCuspForm := by
  have hv : max 1 (f.dirichletLift.conductor.factorization 3) < (27 : ℕ).factorization 3 := by
    rw [hχ, DirichletCharacter.conductor_one, show (27 : ℕ) = 3 ^ 3 by decide,
      Nat.factorization_pow_self Nat.prime_three]
    norm_num
  have ha := (f.forall_dvd_qExpansion_coeff_eq_zero_iff Nat.prime_three).mpr hv 3 dvd_rfl
  refine ⟨ha, fun x ↦ ?_, (f.L_depletion_eq_iff (p := 3) (by decide) _ _).mpr hv⟩
  rw [f.prod_map_one_sub_mul_satakeParameters, f.dirichletLift_apply_eq_zero 3 (by decide), ha]
  simp
