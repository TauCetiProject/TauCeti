/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Translation

/-!
# Creation commutators of the complete oscillator factor

A finite oscillator generator vector gives its entire inverse-variable contraction.
The positive factor and the ordered oscillator factor satisfy the same multiplication
commutator on every Fock state. No fixed set of oscillator indices is chosen.
-/

public section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The canonical contraction polynomial becomes a finite sum of inverse Laurent monomials. -/
theorem positiveExponentialContraction_eval_inverse (B : LinearMap.BilinForm R H)
    (h : H) (v : ℕ →₀ H) :
    (positiveExponentialContraction B h v).eval₂ HahnSeries.C (HahnSeries.single (-1) 1) =
      v.sum (fun j k ↦
        HahnSeries.single (-((j + 1 : ℕ) : ℤ))
          (algebraMap R (HeisenbergFockSpace R H) (B h k))) := by
  classical
  rw [positiveExponentialContraction_apply]
  simp [
    Finsupp.sum, eval₂_finsetSum, HahnSeries.C_apply, HahnSeries.single_pow,
    HahnSeries.single_mul_single]

/-- Multiplication by any generator vector has its full positive Laurent contraction. -/
theorem positiveExponentialLaurent_creation (B : LinearMap.BilinForm R H)
    (h : H) (v : ℕ →₀ H) (p : HeisenbergFockSpace R H) :
    HahnSeries.C (ι R (ℕ →₀ H) v) * positiveExponentialLaurent B h p -
        positiveExponentialLaurent B h (ι R (ℕ →₀ H) v * p) =
      (positiveExponentialContraction B h v).eval₂ HahnSeries.C
          (HahnSeries.single (-1) 1) * positiveExponentialLaurent B h p := by
  have hi := positiveExponential_ι B h v
  have hc : v.sum (fun j k ↦ C (algebraMap R (HeisenbergFockSpace R H) (B h k)) *
      X ^ (j + 1)) = positiveExponentialContraction B h v := by
    exact (positiveExponentialContraction_apply B h v).symm
  rw [hc] at hi
  have he := congrArg
    (fun f : Polynomial (HeisenbergFockSpace R H) ↦
      f.eval₂ HahnSeries.C (HahnSeries.single (-1) 1)) hi
  rw [← positiveExponentialLaurent_apply] at he
  simp only [eval₂_sub, eval₂_C] at he
  rw [map_mul, he, sub_mul]
  ring

variable [Algebra ℚ R]

/-- Every generator multiplication commutator of the whole oscillator factor is scalar Laurent. -/
theorem oscillatorExponentialField_creation (B : LinearMap.BilinForm R H)
    (h : H) (v : ℕ →₀ H) (p : HeisenbergFockSpace R H) :
    HahnSeries.C (ι R (ℕ →₀ H) v) * oscillatorExponentialField B h p -
        oscillatorExponentialField B h (ι R (ℕ →₀ H) v * p) =
      (positiveExponentialContraction B h v).eval₂ HahnSeries.C
          (HahnSeries.single (-1) 1) * oscillatorExponentialField B h p := by
  have he := positiveExponentialLaurent_creation B h v p
  simp only [oscillatorExponentialField_apply]
  linear_combination
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) * he

end TauCeti.HeisenbergFockSpace
