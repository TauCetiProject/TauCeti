/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Creation
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.PositiveMode

/-!
# Oscillator exponential fields and nonzero modes

The commutator with a nonzero current mode shifts the coefficient index by that mode
and multiplies by the bilinear pairing.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

open _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- For a symmetric pairing, the commutator of a nonzero oscillator mode with the
coefficient at `k` is the pairing times the coefficient at `k - m`. -/
theorem modeOperator_oscillatorExponentialField_coeff (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (u h : H) {m : ℤ} (hm : m ≠ 0)
    (p : HeisenbergFockSpace R H) (k : ℤ) :
    modeOperator B m u ((oscillatorExponentialField B h p).coeff k) -
        (oscillatorExponentialField B h (modeOperator B m u p)).coeff k =
      B u h • (oscillatorExponentialField B h p).coeff (k - m) := by
  cases m with
  | ofNat j =>
    cases j with
    | zero => exact (hm rfl).elim
    | succ j =>
      rw [modeOperator_ofNat_succ]
      have hc := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff k)
        (oscillatorExponentialField_annihilation B j u h p)
      simpa only [modeOperator_ofNat_succ, HahnSeries.coeff_sub, HahnSeries.map_coeff,
        HahnSeries.coeff_single_mul, Algebra.smul_def, Int.ofNat_eq_natCast,
        Derivation.coeFn_coe] using hc
  | negSucc j =>
    rw [modeOperator_negSucc]
    simp only [LinearMap.mulLeft_apply]
    have hc := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff k)
      (oscillatorExponentialField_creation B h (Finsupp.single j u) p)
    simpa only [positiveExponentialContraction_eval_inverse, HahnSeries.coeff_sub,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, Algebra.smul_def,
      hB.eq h u, Int.negSucc_eq, Finsupp.sum_single_index, map_zero,
      HahnSeries.single_eq_zero, Int.natCast_add, Int.natCast_one] using hc

end TauCeti.HeisenbergFockSpace
