/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.FieldTheory.MilnorK.RestrictionKernel

import TauCeti.RingTheory.MilnorK.Sign

/-!
# Checks for the kernel of restriction on Milnor K-groups

These checks run the results of `TauCeti.FieldTheory.MilnorK.RestrictionKernel` on `ℂ / ℝ`.

* Every intermediate field of `ℂ / ℝ` has degree dividing `[ℂ : ℝ] = 2`, so for an odd prime `p`
  the extension `ℂ / ℝ` satisfies the hypothesis of prime-to-`p` detection.
* The kernel need not vanish: the symbol `{-1, -1} ∈ K_2ᴹ(ℝ)` is nonzero, as its sign shows, and
  it vanishes in `K_2ᴹ(ℂ)` because `-1 = i²` there. It is killed by `2`, which is the degree
  `[ℂ : ℝ]` and is prime to `p`.
* For an odd prime `p`, restriction to `ℂ` is injective on the `p`-primary torsion of `K_nᴹ(ℝ)`.
  For `p = 2` it is not: `{-1, -1}` is `2`-torsion and lies in the kernel, so the hypothesis on
  the degrees cannot be dropped. Nor can primality: for `p = 6` the hypothesis on the degrees
  holds, and `{-1, -1}` is killed by `6`.
-/

public section

open Module

namespace TauCeti.MilnorK.RestrictionKernelChecks

/-- If `p` does not divide `2`, for instance if `p` is an odd prime, every intermediate field of
`ℂ / ℝ` has degree prime to `p`: its degree divides `[ℂ : ℝ] = 2`. -/
theorem not_dvd_finrank_complex {p : ℕ} (hp : ¬p ∣ 2) (E : IntermediateField ℝ ℂ) :
    ¬p ∣ finrank ℝ E := fun h ↦
  hp <| h.trans <| Dvd.intro _ ((finrank_mul_finrank ℝ E ℂ).trans Complex.finrank_real_complex)

/-- An odd prime does not divide `2`. -/
theorem not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬p ∣ 2 := fun h ↦
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)

/-- The symbol `{-1, -1} ∈ K_2ᴹ(ℝ)`. -/
noncomputable abbrev negOneSymbol : degree ℝ 2 :=
  ⟨ofUnit (-1 : ℝˣ) ^ 2, ofUnit_pow_mem_degree _ 2⟩

/-- `{-1, -1}` vanishes in `K_2ᴹ(ℂ)`: there `-1 = i²`, so `{-1, -1} = 2 {i, -1} = {i, 1} = 0`. -/
theorem degreeMap_negOneSymbol : degreeMap (algebraMap ℝ ℂ) 2 negOneSymbol = 0 := by
  have hneg : Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) (-1) = -1 := Units.ext (by simp)
  have hI : (-1 : ℂˣ) = Units.mk0 Complex.I Complex.I_ne_zero ^ 2 := Units.ext (by simp)
  apply Subtype.ext
  rw [coe_degreeMap, map_pow, map_ofUnit, hneg, ZeroMemClass.coe_zero, sq]
  nth_rw 1 [hI]
  rw [ofUnit_pow, smul_mul_assoc, ← mul_smul_comm, ← ofUnit_pow, neg_one_sq, ofUnit_one,
    mul_zero]

/-- `{-1, -1}` is nonzero in `K_2ᴹ(ℝ)`, so the kernel of `K_2ᴹ(ℝ) → K_2ᴹ(ℂ)` is not zero. -/
theorem negOneSymbol_ne_zero : negOneSymbol ≠ 0 := fun h ↦
  ofUnit_neg_one_pow_ne_zero (R := ℝ) 2 (congrArg Subtype.val h)

/-- `{-1, -1}` is killed by `2`. -/
theorem two_nsmul_negOneSymbol : 2 • negOneSymbol = 0 :=
  Subtype.ext (two_nsmul_ofUnit_neg_one_pow (R := ℝ) two_ne_zero)

/-- The theorem for finite extensions, applied to `{-1, -1}` and `ℂ / ℝ`, gives back
`2 • {-1, -1} = 0`, since `[ℂ : ℝ] = 2`. -/
example : 2 • negOneSymbol = 0 := by
  simpa [Complex.finrank_real_complex] using
    finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero degreeMap_negOneSymbol

/-- For an odd prime `p`, prime-to-`p` detection applies to `ℂ / ℝ`, and `{-1, -1}` is a nonzero
element of the kernel, killed by `2`, which is prime to `p`. -/
example {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ m : ℕ, ¬p ∣ m ∧ m • negOneSymbol = 0) ∧ negOneSymbol ≠ 0 ∧ ¬p ∣ 2 :=
  ⟨exists_not_dvd_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero
      (fun E _ ↦ not_dvd_finrank_complex (not_dvd_two hp hp2) E) degreeMap_negOneSymbol,
    negOneSymbol_ne_zero, not_dvd_two hp hp2⟩

/-- For an odd prime `p`, restriction to `ℂ` is injective on the `p`-primary torsion of
`K_nᴹ(ℝ)`. -/
example {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n k : ℕ} {x : degree ℝ n} (hpx : p ^ k • x = 0)
    (hx : degreeMap (algebraMap ℝ ℂ) n x = 0) : x = 0 :=
  eq_zero_of_pow_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hp
    (fun E _ ↦ not_dvd_finrank_complex (not_dvd_two hp hp2) E) hpx hx

/-- For `p = 2` restriction to `ℂ` is not injective on `2`-primary torsion: the hypothesis on the
degrees of the intermediate fields cannot be dropped. -/
example : ¬∀ x : degree ℝ 2, 2 ^ 1 • x = 0 → degreeMap (algebraMap ℝ ℂ) 2 x = 0 → x = 0 :=
  fun h ↦ negOneSymbol_ne_zero (h _ two_nsmul_negOneSymbol degreeMap_negOneSymbol)

/-- For `p = 6` every intermediate field of `ℂ / ℝ` has degree prime to `p`, but `{-1, -1}` is
killed by `6` and lies in the kernel: the primality of `p` cannot be dropped. -/
example : (∀ E : IntermediateField ℝ ℂ, ¬6 ∣ finrank ℝ E) ∧
    6 ^ 1 • negOneSymbol = 0 ∧ degreeMap (algebraMap ℝ ℂ) 2 negOneSymbol = 0 ∧
      negOneSymbol ≠ 0 := by
  refine ⟨not_dvd_finrank_complex (by decide), ?_, degreeMap_negOneSymbol, negOneSymbol_ne_zero⟩
  rw [pow_one, show (6 : ℕ) = 3 * 2 from rfl, mul_nsmul', two_nsmul_negOneSymbol, smul_zero]

end TauCeti.MilnorK.RestrictionKernelChecks
