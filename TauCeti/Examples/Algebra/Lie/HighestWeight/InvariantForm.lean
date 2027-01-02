/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.InvariantForm
public import TauCeti.Algebra.Lie.Sl2.HighestWeight
public import TauCeti.Algebra.Lie.SpecialLinear.Root.Base
import TauCeti.Algebra.Lie.HighestWeight.Weight.Lattice
import TauCeti.Algebra.Lie.Sl2.InvariantForm
import TauCeti.Algebra.Lie.Sl2.Principal
import TauCeti.LinearAlgebra.BilinearForm.Flip

/-!
# The symmetry type of invariant forms in small cases

Checks of `RootPairing.Base.invariantForm_isSymm_iff_tits_sign` and of the criteria it rests on.
Throughout, the field has characteristic zero.

* For `sl₂` the only positive coroot is `h`, on which the weight `n` takes the value `n`. A nonzero
  invariant form on the standard module `L(1)` is alternating and not symmetric, and one on the
  adjoint module `L(2)` is symmetric and not alternating. Both modules are self-dual, so
  self-duality does not decide the symmetry type. In coordinates, the invariant form of the standard
  module has matrix `!![0, 1; -1, 0]`.
* If the highest weight is a root, for instance for the adjoint module of a simple Lie algebra, the
  exponent is twice the height of that root, so an invariant form is symmetric, as the Killing form
  is. For the highest root of `sl₃` the exponent is `4`.
* On the trivial module `L(0)` the exponent is `0`, and an invariant form is symmetric.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti.Examples

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the
-- finiteness instance that the root-system API takes.
attribute [local instance] TauCeti.finite_of_isKilling

section SpecialLinear

variable {K : Type*} [Field K] [CharZero K]

/-- For the weight `n` of `sl₂` the exponent of the sign is `n`. -/
theorem sum_coweightPairing_slTwoWeight (n : ℕ) :
    ∑ i ∈ posRootsFinset (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K),
      coweightPairing (slTwoWeight (n : K)) i = n := by
  rw [posRootsFinset_slTwoPositiveBase, Finset.sum_singleton]
  refine coweightPairing_eq_of_apply_coroot_eq_intCast ?_
  rw [← rootSystem_coroot'_apply, coroot'_slTwoRootIndex, slTwoWeight_slTwoCartanGenerator,
    Int.cast_natCast]

/-- A nonzero invariant form on the standard module `L(1)` of `sl₂` is alternating and not
symmetric. -/
example {B : LinearMap.BilinForm K
      (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight ((1 : ℕ) : K)))}
    (hB : B ≠ 0) (hBL : B.lieInvariant (SpecialLinear.sl (Fin 2) K)) : B.IsAlt ∧ ¬ B.IsSymm := by
  have h := (slTwoPositiveBase K).invariantForm_isSymm_iff_tits_sign
    (isDominantIntegral_slTwoWeight_natCast 1) hB hBL
  rw [sum_coweightPairing_slTwoWeight] at h
  exact ⟨h.2.mpr (by decide), fun hs ↦ absurd (h.1.mp hs) (by decide)⟩

/-- A nonzero invariant form on the adjoint module `L(2)` of `sl₂` is symmetric and not
alternating. -/
example {B : LinearMap.BilinForm K
      (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight ((2 : ℕ) : K)))}
    (hB : B ≠ 0) (hBL : B.lieInvariant (SpecialLinear.sl (Fin 2) K)) : B.IsSymm ∧ ¬ B.IsAlt := by
  have h := (slTwoPositiveBase K).invariantForm_isSymm_iff_tits_sign
    (isDominantIntegral_slTwoWeight_natCast 2) hB hBL
  rw [sum_coweightPairing_slTwoWeight] at h
  exact ⟨h.1.mpr (by decide), fun ha ↦ absurd (h.2.mp ha) (by decide)⟩

/-- On the coordinate model `Kⁿ⁺¹` of the irreducible `sl₂`-module of highest weight `n`, a nonzero
invariant form is symmetric exactly when `n` is even and alternating exactly when `n` is odd. The
proof goes through the criteria for highest weight modules, as a check of them; the sign
`TauCeti.Sl2Std.flip_invariantForm` is the direct computation. -/
theorem sl2Std_isSymm_iff_even_and_isAlt_iff_odd {n : ℕ} {B : LinearMap.BilinForm K (Sl2Std K n)}
    (hB : B ≠ 0) (hBL : B.lieInvariant (SpecialLinear.sl (Fin 2) K)) :
    (B.IsSymm ↔ Even n) ∧ (B.IsAlt ↔ Odd n) := by
  have hv := Sl2Std.isHighestWeightVector_basis_zero (K := K) (n := n)
  have hgen := lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := SpecialLinear.sl (Fin 2) K)
    hv.ne_zero
  have hn : slTwoWeight (n : K) (twoWeylVector
      (IsKilling.rootSystem (slTwoDiagonalCartan K)).flip (slTwoPositiveBase K).flip) = n := by
    rw [hv.isDominantIntegral.isIntegralWeight.apply_twoWeylVector_flip_eq_sum,
      sum_coweightPairing_slTwoWeight, Int.cast_natCast]
  exact ⟨hv.isSymm_iff_even_of_lieInvariant hgen hn hB hBL,
    hv.isAlt_iff_odd_of_lieInvariant hgen hn hB hBL⟩

/-- The invariant form of the standard module of `sl₂` has matrix `!![0, 1; -1, 0]`. In
characteristic zero it is alternating and not symmetric. -/
example :
    LinearMap.BilinForm.toMatrix (Sl2Std.basis K 1) (Sl2Std.invariantForm K 1) = !![0, 1; -1, 0] ∧
      (Sl2Std.invariantForm K 1).IsAlt ∧ ¬ (Sl2Std.invariantForm K 1).IsSymm := by
  have hM : LinearMap.BilinForm.toMatrix (Sl2Std.basis K 1) (Sl2Std.invariantForm K 1) =
      !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.BilinForm.toMatrix_apply]
  have hB : Sl2Std.invariantForm K 1 ≠ 0 := fun h ↦ by
    simpa [h] using congrFun₂ hM 0 1
  have h := sl2Std_isSymm_iff_even_and_isAlt_iff_odd hB Sl2Std.lieInvariant_invariantForm
  exact ⟨hM, h.2.mpr (by decide), fun hs ↦ absurd (h.1.mp hs) (by decide)⟩

/-- The exponent for the highest root `ε₀ - ε₂` of `sl₃` is `4`, twice its height. -/
example :
    ((specialLinearRootIndex 2 K 0 2 (by decide) : (specialLinearDiagonalCartan 2 K).root) :
      Weight K (specialLinearDiagonalCartan 2 K) (SpecialLinear.sl (Fin 3) K))
        (twoWeylVector (IsKilling.rootSystem (specialLinearDiagonalCartan 2 K)).flip
          (specialLinearPositiveBase 2 K).flip) = 4 := by
  rw [root_apply_twoWeylVector_flip_eq_two_mul_height, height_specialLinearRootIndex]
  norm_num

end SpecialLinear

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base}

/-- If the highest weight is a root, an invariant form is symmetric. -/
example {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {i : H.root} {v : M}
    (hv : IsHighestWeightVector b ((IsKilling.rootSystem H).root i) v)
    (hgen : LieSubmodule.lieSpan K L {v} = ⊤) {B : LinearMap.BilinForm K M}
    (hBL : B.lieInvariant L) : B.IsSymm := by
  obtain ⟨n, hn⟩ := hv.isDominantIntegral.exists_nat_apply_twoWeylVector_flip
  refine LinearMap.BilinForm.isSymm_of_even_of_flip_eq_neg_one_pow_smul ?_
    (hv.flip_eq_neg_one_pow_smul_of_lieInvariant hgen hn hBL)
  rw [IsKilling.rootSystem_root_apply, Weight.toLinear_apply,
    root_apply_twoWeylVector_flip_eq_two_mul_height] at hn
  have h : (n : ℤ) = 2 * b.height i := by exact_mod_cast hn.symm
  exact (Int.even_natCast n).mp (h ▸ even_two_mul _)

/-- An invariant form on the trivial module `L(0)` is symmetric. -/
example {B : LinearMap.BilinForm K (irreducibleQuotient b (0 : Dual K H))}
    (hBL : B.lieInvariant L) : B.IsSymm := by
  rcases eq_or_ne B 0 with rfl | hB
  · exact LinearMap.BilinForm.isSymm_zero
  · exact (b.invariantForm_isSymm_iff_tits_sign isDominantIntegral_zero hB hBL).1.mpr (by simp)

end TauCeti.Examples
