/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Integral.Hecke.Pairing
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus

/-!
# Checks of the first-coefficient Hecke pairing in weight two

The pairing `(T, f) ↦ a₁(T f)` between the full Hecke algebra and `S₂(Γ₀(N))` is perfect
(`TauCeti.isPerfPair_firstCoefficientHeckePairing`). These checks evaluate it:

* the identity operator pairs with `f` to `a₁(f)`;
* at level `11`, the operator `U₁₁` pairs with `f` to `a₁₁(f)`;
* at level `11`, where `S₂(Γ₀(11))` is a line, the full Hecke algebra has dimension one, both over
  `ℂ` and over `ℚ`.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 Module
open scoped MatrixGroups

namespace TauCeti.Examples.HeckePairing

/-- The identity pairs with `f` to its first coefficient. -/
example {N : ℕ} [NeZero N] (f : cuspFormCharSpace (N := N) 2 1) :
    firstCoefficientHeckePairing 2 1 1 f =
      (qExpansion 1 (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 := by
  simp

/-- At level `11`, the operator `U₁₁` at the prime dividing the level pairs with `f` to `a₁₁(f)`. -/
example (f : cuspFormCharSpace (N := 11) 2 1) :
    firstCoefficientHeckePairing 2 1
        ⟨_, heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_cuspCharHeckeAlgebra 2 1 11⟩ f =
      (qExpansion 1 (f : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2)).coeff 11 :=
  firstCoefficientHeckePairing_heckeTCompositeGamma0 (by norm_num) f

/-- At level `11` the full complex Hecke algebra of `S₂(Γ₀(11))` has dimension one. -/
theorem finrank_cuspCharHeckeAlgebra_eleven :
    finrank ℂ (cuspCharHeckeAlgebra (N := 11) 2 1) = 1 :=
  (finrank_cuspCharHeckeAlgebra 2 1).trans Nebentypus.finrank_cuspFormCharSpace_one_eleven

/-- At level `11` the rational Hecke algebra of `S₂(Γ₀(11))` has dimension one. -/
theorem finrank_charDefinedOverHeckeAlgebra_eleven :
    finrank (⊥ : IntermediateField ℚ ℂ)
      (CuspForm.charDefinedOverHeckeAlgebra (N := 11) ⊥ 2 1) = 1 :=
  (CuspForm.finrank_charDefinedOverHeckeAlgebra ⊥ 2 1 (by simp)).trans
    finrank_cuspCharHeckeAlgebra_eleven

end TauCeti.Examples.HeckePairing
