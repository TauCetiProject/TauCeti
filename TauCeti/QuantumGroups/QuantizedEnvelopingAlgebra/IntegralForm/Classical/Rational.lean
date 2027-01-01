/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne.Basic
public import TauCeti.RingTheory.DividedPowers.Associative

import TauCeti.Algebra.Module.Rat
import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Relations
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators

/-!
# The integral form at `v = 1` over a ring containing `ℚ`

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of the quantized enveloping algebra of a
Cartan datum with lattices `X` and `Y`, and let `R` be a commutative `A`-algebra. The quotient
`IntegralFormAtOne D R` of `U_R = R ⊗_A U_A` by the relations `K_y = 1`, for `y ∈ Y`, is generated
by the images of the divided powers `Eᵢ^(n)`, `Fᵢ^(n)` and of the toral binomials
`[K_y; c choose n]`. Write `Eᵢ`, `Fᵢ` for the divided powers with `n = 1`, and
`H_y = [K_y; 0 choose 1]`. If `R` contains `ℚ` and `v = 1` in `R`, then the `Eᵢ`, `Fᵢ` and `H_y`
suffice, and this file gives the formulas for the other generators.

## Main results

* `IntegralFormAtOne.dividedE_eq_dividedPower`, `IntegralFormAtOne.dividedF_eq_dividedPower`:
  `Eᵢ^(n) = Eᵢⁿ / n!` and `Fᵢ^(n) = Fᵢⁿ / n!`, if `R` contains `ℚ` and `v^dᵢ = 1` in `R`.
* `IntegralFormAtOne.mk_specializedToralBinomial_eq_ringChoose`:
  `[K_y; c choose n] = binom(H_y + c, n)`, if `v = 1` in `R` and the quotient is a binomial ring.
* `IntegralFormAtOne.adjoin_eq_top`: the `Eᵢ`, `Fᵢ` and `H_y` generate the quotient, if `R` contains
  `ℚ` and `v = 1` in `R`.

## References

* G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*, J. Amer. Math. Soc. 3 (1990), 257--296, §6.7, for the simply laced, simply connected
  case.
-/

public section

open LaurentPolynomial TauCeti.Associative

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- `Eᵢ^(n) = Eᵢⁿ / n!`, when `R` contains `ℚ` and `v^dᵢ = 1` in `R`, in particular when
`v = 1`. -/
theorem dividedE_eq_dividedPower [Algebra ℚ R] (i : ι)
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1) (n : ℕ) :
    dividedE D R i n = dividedPower n (dividedE D R i 1) := by
  rw [dividedPower_def, ← factorial_smul_dividedE i hR,
    inv_natCast_smul_nsmul n.factorial_ne_zero]

/-- `Fᵢ^(n) = Fᵢⁿ / n!`, when `R` contains `ℚ` and `v^dᵢ = 1` in `R`, in particular when
`v = 1`. -/
theorem dividedF_eq_dividedPower [Algebra ℚ R] (i : ι)
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1) (n : ℕ) :
    dividedF D R i n = dividedPower n (dividedF D R i 1) := by
  rw [dividedPower_def, ← factorial_smul_dividedF i hR,
    inv_natCast_smul_nsmul n.factorial_ne_zero]

/-- `[K_y; c choose n] = binom(H_y + c, n)`, when `v = 1` in `R` and the quotient is a binomial
ring, in particular when `v = 1` in `R` and `R` contains `ℚ`. -/
theorem mk_specializedToralBinomial_eq_ringChoose [BinomialRing (IntegralFormAtOne D R)]
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y) (c : ℤ) (n : ℕ) :
    mk D R (specializedToralBinomial D R y c n) = Ring.choose (toralH D R y + c) n := by
  let := BinomialRing.toHasUniqueDiv (R := IntegralFormAtOne D R)
  refine nsmul_right_injective n.factorial_ne_zero ?_
  calc n.factorial • mk D R (specializedToralBinomial D R y c n)
    _ = Polynomial.aeval (toralH D R y + c) (descPochhammer ℤ n) :=
      factorial_smul_mk_specializedToralBinomial hR y c n
    _ = (descPochhammer ℤ n).smeval (toralH D R y + c) := by rw [Polynomial.aeval_eq_smeval]
    _ = n.factorial • Ring.choose (toralH D R y + c) n :=
      Ring.descPochhammer_eq_factorial_smul_choose (toralH D R y + c) n

variable (D) in
/-- **Generators at `v = 1`.** If `v = 1` in `R` and `R` contains `ℚ`, then the `Eᵢ`, the `Fᵢ` and
the `H_y`, `y ∈ Y`, generate the quotient of `U_R` by the relations `K_y = 1`. -/
theorem adjoin_eq_top [Algebra ℚ R] (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) :
    Algebra.adjoin R (Set.range (fun i => dividedE D R i 1) ∪
      Set.range (fun i => dividedF D R i 1) ∪ Set.range (toralH D R)) = ⊤ := by
  set S := Algebra.adjoin R (Set.range (fun i => dividedE D R i 1) ∪
    Set.range (fun i => dividedF D R i 1) ∪ Set.range (toralH D R))
  -- `S` is closed under division by nonzero integers.
  have hS {n : ℕ} (hn : n ≠ 0) {x : IntegralFormAtOne D R} (hx : n • x ∈ S) : x ∈ S := by
    simpa only [algebraMap_smul, inv_natCast_smul_nsmul hn] using
      S.smul_mem hx (algebraMap ℚ R (n : ℚ)⁻¹)
  have hE (i : ι) : dividedE D R i 1 ∈ S := Algebra.subset_adjoin (.inl (.inl ⟨i, rfl⟩))
  have hF (i : ι) : dividedF D R i 1 ∈ S := Algebra.subset_adjoin (.inl (.inr ⟨i, rfl⟩))
  have hH (y : Y) : toralH D R y ∈ S := Algebra.subset_adjoin (.inr ⟨y, rfl⟩)
  have h : specializedGenerators D R ⊆ S.comap (mk D R) := by
    refine (specializedGenerators_subset_iff D R).2 ⟨fun i n => ?_, fun i n => ?_, fun y c n => ?_⟩
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, ← dividedE_def]
      refine hS n.factorial_ne_zero ?_
      rw [factorial_smul_dividedE i (algebraMap_T_eq_one hR _)]
      exact S.pow_mem (hE i) n
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, ← dividedF_def]
      refine hS n.factorial_ne_zero ?_
      rw [factorial_smul_dividedF i (algebraMap_T_eq_one hR _)]
      exact S.pow_mem (hF i) n
    · rw [SetLike.mem_coe, Subalgebra.mem_comap]
      refine hS n.factorial_ne_zero ?_
      rw [factorial_smul_mk_specializedToralBinomial hR]
      have hy : toralH D R y + c ∈ S.restrictScalars ℤ :=
        S.add_mem (hH y) (by simpa using S.algebraMap_mem (c : R))
      rw [← Polynomial.aeval_subalgebra_coe (descPochhammer ℤ n) _ ⟨_, hy⟩]
      exact Subtype.property _
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨x, rfl⟩ := mk_surjective D R x
  have hx := adjoin_specializedGenerators_eq_top D R ▸ Algebra.mem_top (R := R) (x := x)
  exact Algebra.adjoin_le h hx

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne
