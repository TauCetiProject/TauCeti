/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.TrivialBase
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Gaussian
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Splitting
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Split

/-!
# The Gaussian ray tower at split primes

In a fourth cyclotomic field the primary modulus `(1 + i)³` distinguishes the
four roots of unity and has trivial ray class group. Each prime `p ≡ 1 mod 4` splits,
and the Galois group is the product of two copies of the `p`-adic units.
-/

public noncomputable section

open NumberField Ideal TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory

namespace IsPrimitiveRoot

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  {i : K} (hi : IsPrimitiveRoot i 4)

/-- Over `(1 + i)³`, the Galois group for a prime `p ≡ 1 mod 4` is the product of two
copies of `ℤ_[p]ˣ`, one for each place above `p`. -/
theorem nonempty_gal_rayTowerField_gaussianPrimaryModulus_equiv_prod_padicInt_units
    (p : ℕ) [Fact p.Prime] (h : p % 4 = 1) :
    Nonempty (Gal(rayTowerField p hi.gaussianPrimaryModulus/K) ≃ₜ* ℤ_[p]ˣ × ℤ_[p]ˣ) := by
  have hc := hi.isCoprime_gaussianPrimaryModulus_finitePart_of_coprime
    (p := p) (by simp [Nat.Coprime, Nat.gcd_rec 4 p, h])
  obtain ⟨e⟩ := LocalUnitsAt.nonempty_equiv_prod_padicInt_units_of_split
    (finrank_eq_two_of_isCyclotomicExtension_four (K := K))
    (NumberField.ncard_primesOver_eq_two_of_mod_four_eq_one p h)
  exact ⟨(rayTowerUnitEquiv p hc hi.subsingleton_rayClassGroup_gaussianPrimaryModulus
    (by rw [hi.unitsCongruenceSubgroup_gaussianPrimaryModulus, Subgroup.map_bot])).symm.trans e⟩

end IsPrimitiveRoot
