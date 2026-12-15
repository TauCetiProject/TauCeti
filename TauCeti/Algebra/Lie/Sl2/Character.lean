/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Weyl.Inversion
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# An `sl₂`-module is determined by the eigenspaces of `h`

For `L = sl (Fin 2) K` with the diagonal Cartan `H = TauCeti.slTwoDiagonalCartan K`, spanned by
`h = E₀₀ - E₁₁`, a linear form on `H` is determined by its value `t` at `h`
(`TauCeti.slTwoWeight t`), and on a finite-dimensional module the weight space of `slTwoWeight t`
is the eigenspace of the action of `h` at `t`. So the formal character of a finite-dimensional
`sl₂`-module records exactly the dimensions of the eigenspaces of `h`, and the general theorem that
the formal character determines a finite-dimensional module
(`TauCeti.nonempty_lieModuleEquiv_iff_formalCharacter_eq`) reads, for `sl₂`: two
finite-dimensional modules over an algebraically closed field of characteristic zero are equivalent
exactly when the eigenspaces of `h` have the same dimensions.

This is the form in which a module restricted to `sl₂` along a triple is recognised from the
dimensions of the eigenspaces of the neutral element, without decomposing it into standard modules
by hand.

## Main results

* `TauCeti.genWeightSpace_slTwoWeight`: the weight space of `slTwoWeight t` is the eigenspace of
  `h` at `t`.
* `TauCeti.formalCharacter_coeff_slTwoWeight`: the coefficient of the formal character at
  `slTwoWeight t` is the dimension of that eigenspace.
* `TauCeti.nonempty_lieModuleEquiv_iff_finrank_eigenspace_eq_slFinTwo`: two
  finite-dimensional `sl₂`-modules are equivalent exactly when the eigenspaces of `h` have equal
  dimensions.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K]
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (SpecialLinear.sl (Fin 2) K) M]
  [LieModule K (SpecialLinear.sl (Fin 2) K) M] [FiniteDimensional K M]

/-- **Weight spaces of `sl₂` are eigenspaces of `h`.** On a finite-dimensional
`sl (Fin 2) K`-module, the weight space of the diagonal Cartan at `slTwoWeight t` is the eigenspace
of `h = E₀₀ - E₁₁` at `t`. -/
theorem genWeightSpace_slTwoWeight (t : K) :
    (genWeightSpace M (slTwoWeight t : slTwoDiagonalCartan K → K)).toSubmodule =
      (toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace t := by
  ext m
  rw [LieSubmodule.mem_toSubmodule, mem_genWeightSpace_iff_forall_lie_eq_smul,
    Module.End.mem_eigenspace_iff, toEnd_apply_apply]
  refine ⟨fun H ↦ ?_, fun H x ↦ ?_⟩
  · simpa using H (slTwoCartanGenerator K)
  · rw [eq_smul_slTwoCartanGenerator x]
    simp [smul_lie, coe_slTwoCartanGenerator, H, slTwoWeight_slTwoCartanGenerator, smul_smul]

/-- **The character of an `sl₂`-module in the coordinate of `h`.** The coefficient of the formal
character of a finite-dimensional `sl (Fin 2) K`-module at `slTwoWeight t` is the dimension of the
eigenspace of `h = E₀₀ - E₁₁` at `t`. -/
theorem formalCharacter_coeff_slTwoWeight (t : K) :
    (formalCharacter K (slTwoDiagonalCartan K) M).coeff (slTwoWeight t) =
      (finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace t) : ℤ) := by
  rw [formalCharacter_coeff, ← genWeightSpace_slTwoWeight, LieSubmodule.finrank_toSubmodule]

/-- Multiplying an `sl₂` formal character by the Weyl denominator takes the difference
of the eigenspace dimensions at `t` and `t + 2`. -/
theorem coeff_formalCharacter_mul_weylDenominator_slTwoWeight (t : K) :
    (formalCharacter K (slTwoDiagonalCartan K) M *
        weylDenominator (IsKilling.rootSystem (slTwoDiagonalCartan K))
          (slTwoPositiveBase K)).coeff (slTwoWeight t) =
      (finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace t) : ℤ) -
      (finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (t + 2)) : ℤ) := by
  rw [weylDenominator_slTwoPositiveBase, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_mul_single_apply, ← sub_eq_add_neg,
    ← slTwoWeight_sub, sub_neg_eq_add, formalCharacter_coeff_slTwoWeight,
    formalCharacter_coeff_slTwoWeight, mul_one]

/-- **An `sl₂`-module is determined by the eigenspaces of `h`.** Two finite-dimensional
`sl (Fin 2) K`-modules over an algebraically closed field of characteristic zero are equivalent
exactly when, for every scalar `t`, the eigenspaces of `h = E₀₀ - E₁₁` at `t` have the same
dimension. -/
theorem nonempty_lieModuleEquiv_iff_finrank_eigenspace_eq_slFinTwo [IsAlgClosed K]
    {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (SpecialLinear.sl (Fin 2) K) N]
    [LieModule K (SpecialLinear.sl (Fin 2) K) N] [FiniteDimensional K N] :
    Nonempty (M ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ N) ↔
      ∀ t : K,
        finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
          (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace t) =
        finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) N
          (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace t) := by
  rw [nonempty_lieModuleEquiv_iff_formalCharacter_eq (slTwoDiagonalCartan K)]
  refine ⟨fun H t ↦ ?_, fun H ↦ AddMonoidAlgebra.ext (Finsupp.ext fun χ ↦ ?_)⟩
  · have := congrArg (fun c ↦ c.coeff (slTwoWeight t)) H
    simp only [formalCharacter_coeff_slTwoWeight] at this
    exact_mod_cast this
  · have hχ : χ = slTwoWeight (χ (slTwoCartanGenerator K)) :=
      dual_ext_slTwoCartanGenerator (by rw [slTwoWeight_slTwoCartanGenerator])
    rw [hχ, formalCharacter_coeff_slTwoWeight, formalCharacter_coeff_slTwoWeight, H]

end TauCeti
