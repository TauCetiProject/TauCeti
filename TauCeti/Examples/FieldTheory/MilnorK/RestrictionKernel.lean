/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.FieldTheory.MilnorK.RestrictionKernel

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.PrimeToClosure
import TauCeti.RingTheory.MilnorK.Sign

/-!
# Checks for the kernel of restriction on Milnor K-groups

These checks run the results of `TauCeti.FieldTheory.MilnorK.RestrictionKernel` on `ℂ / ℝ`, and
assemble the prime-to-`p` detection of Weibel's K-book (III.7.6.1–7.6.2) from them.

* `ℂ / ℝ` is a `P`-extension exactly when `2 ∈ P`, since `[ℂ : ℝ] = 2`. So for `p ≠ 2`, `ℂ` is a
  maximal `{p}ᶜ`-extension of `ℝ`; for an odd prime `p`, this says that `ℂ` is the prime-to-`p`
  closure of `ℝ`.
* The kernel need not vanish: the symbol `{-1, -1} ∈ K_2ᴹ(ℝ)` is nonzero, as its sign shows, and
  it vanishes in `K_2ᴹ(ℂ)` because `-1 = i²` there. It is killed by `2`, which is the degree
  `[ℂ : ℝ]` and is coprime to every odd prime `p`.
* For an odd prime `p`, restriction to `ℂ` is injective on the `p`-primary torsion of `K_nᴹ(ℝ)`.
  The hypotheses of `TauCeti.MilnorK.eq_zero_of_pow_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero`
  cannot be dropped. `{-1, -1}` is a nonzero `2`-torsion element of the kernel, and `ℂ / ℝ` is a
  `{3}ᶜ`-extension, although `2 ∈ {3}ᶜ`. It is also a `{6}ᶜ`-extension, with `6 ∉ {6}ᶜ`, but
  `6` is not prime and kills `{-1, -1}`.
* For every field `F` and prime `p`, a prime-to-`p` closure `K` of `F` exists (Zorn's lemma,
  `TauCeti.exists_maximal_isPExtension`), every finite extension of `K` has `p`-power degree (a
  Sylow argument, `TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure`), every
  element of the kernel of restriction to `K` is killed by a positive integer prime to `p`, and
  restriction to `K` is injective on `p`-primary torsion.
-/

public section

open Module

namespace TauCeti.MilnorK.RestrictionKernelChecks

/-- `ℂ / ℝ` is a `P`-extension exactly when `2 ∈ P`: its degree is the prime `2`. -/
theorem isPExtension_real_complex_iff {P : Set ℕ} : IsPExtension P ℝ ℂ ↔ 2 ∈ P := by
  rw [isPExtension_iff_isPNumber_finrank, Complex.finrank_real_complex,
    isPNumber_prime_iff Nat.prime_two]

/-- For `p ≠ 2`, `ℂ / ℝ` is a `{p}ᶜ`-extension. -/
theorem isPExtension_real_complex {p : ℕ} (hp2 : p ≠ 2) : IsPExtension {p}ᶜ ℝ ℂ :=
  isPExtension_real_complex_iff.2 (Set.mem_compl_singleton_iff.2 hp2.symm)

/-- For `p ≠ 2`, the whole of `ℂ` is a maximal `{p}ᶜ`-extension of `ℝ` inside its algebraic
closure `ℂ`. For an odd prime `p`, this says that `ℂ` is the prime-to-`p` closure of `ℝ`. -/
theorem maximal_isPExtension_top {p : ℕ} (hp2 : p ≠ 2) :
    Maximal (fun M : IntermediateField ℝ ℂ ↦ IsPExtension {p}ᶜ ℝ M) ⊤ :=
  ⟨(isPExtension_congr IntermediateField.topEquiv).2 (isPExtension_real_complex hp2),
    fun _ _ _ ↦ le_top⟩

/-- The symbol `{-1, -1} ∈ K_2ᴹ(ℝ)`. -/
noncomputable abbrev negOneSymbol : degree ℝ 2 :=
  ⟨ofUnit (-1 : ℝˣ) ^ 2, ofUnit_pow_mem_degree _ 2⟩

/-- `{-1, -1}` vanishes in `K_2ᴹ(ℂ)`: there `-1 = i²`, so `{-1, -1} = 2 {i, -1} = {i, 1} = 0`. -/
theorem degreeMap_negOneSymbol : degreeMap (algebraMap ℝ ℂ) 2 negOneSymbol = 0 := by
  have hneg : Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) (-1) = -1 := Units.ext (by simp)
  have hI : (-1 : ℂˣ) = Units.mk0 Complex.I Complex.I_ne_zero ^ 2 := Units.ext (by simp)
  apply Subtype.ext
  rw [coe_degreeMap, map_pow, map_ofUnit, hneg, ZeroMemClass.coe_zero, sq]
  conv_lhs => enter [1]; rw [hI, ofUnit_pow]
  rw [smul_mul_assoc, ← mul_smul_comm, two_nsmul_ofUnit_neg_one, mul_zero]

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

/-- For an odd prime `p`, detection along the prime-to-`p` closure `ℂ` of `ℝ` applies, and
`{-1, -1}` is a nonzero element of the kernel. It is killed by `2`, which is coprime to `p`. -/
example {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ m : ℕ, IsPNumber {p}ᶜ m ∧ m • negOneSymbol = 0) ∧ negOneSymbol ≠ 0 ∧
      2 • negOneSymbol = 0 ∧ Nat.Coprime 2 p :=
  ⟨exists_isPNumber_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero (isPExtension_real_complex hp2)
      degreeMap_negOneSymbol, negOneSymbol_ne_zero, two_nsmul_negOneSymbol,
    (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm⟩

/-- For an odd prime `p`, restriction to `ℂ` is injective on the `p`-primary torsion of
`K_nᴹ(ℝ)`. -/
example {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n k : ℕ} {x : degree ℝ n} (hpx : p ^ k • x = 0)
    (hx : degreeMap (algebraMap ℝ ℂ) n x = 0) : x = 0 :=
  eq_zero_of_pow_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hp
    (Set.notMem_compl_iff.2 (Set.mem_singleton p)) (isPExtension_real_complex hp2) hpx hx

/-- The hypothesis `q ∉ P` cannot be dropped: `ℂ / ℝ` is a `{3}ᶜ`-extension, and `{-1, -1}` is a
nonzero `2`-torsion element of the kernel, where `2 ∈ {3}ᶜ`. -/
example : IsPExtension {3}ᶜ ℝ ℂ ∧ 2 ^ 1 • negOneSymbol = 0 ∧
    degreeMap (algebraMap ℝ ℂ) 2 negOneSymbol = 0 ∧ negOneSymbol ≠ 0 :=
  ⟨isPExtension_real_complex (by decide), by rw [pow_one]; exact two_nsmul_negOneSymbol,
    degreeMap_negOneSymbol, negOneSymbol_ne_zero⟩

/-- The primality of `q` cannot be dropped: `ℂ / ℝ` is a `{6}ᶜ`-extension and `6 ∉ {6}ᶜ`, but
`{-1, -1}` is killed by `6`, lies in the kernel and is nonzero. -/
example : IsPExtension {6}ᶜ ℝ ℂ ∧ 6 ∉ ({6}ᶜ : Set ℕ) ∧ 6 ^ 1 • negOneSymbol = 0 ∧
    degreeMap (algebraMap ℝ ℂ) 2 negOneSymbol = 0 ∧ negOneSymbol ≠ 0 := by
  refine ⟨isPExtension_real_complex (by decide), Set.notMem_compl_iff.2 (Set.mem_singleton 6), ?_,
    degreeMap_negOneSymbol, negOneSymbol_ne_zero⟩
  rw [pow_one, show (6 : ℕ) = 3 * 2 from rfl, mul_nsmul', two_nsmul_negOneSymbol, smul_zero]

/-- **Prime-to-`p` detection.** For a field `F` and a prime `p`, `F` has a prime-to-`p` closure
`K` in an algebraic closure: a maximal `{p}ᶜ`-extension of `F` there. Every finite extension of
`K` has `p`-power degree, every element of the kernel of `K_nᴹ(F) → K_nᴹ(K)` is killed by a
positive integer prime to `p`, and restriction is injective on `p`-primary torsion. -/
example (F : Type*) [Field F] {p : ℕ} (hp : p.Prime) :
    ∃ K : IntermediateField F (AlgebraicClosure F),
      Maximal (fun M : IntermediateField F (AlgebraicClosure F) ↦ IsPExtension {p}ᶜ F M) K ∧
      (∀ (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E], ∃ k, finrank K E = p ^ k) ∧
      (∀ {n : ℕ} {x : degree F n}, degreeMap (algebraMap F K) n x = 0 →
        ∃ m : ℕ, 0 < m ∧ ¬p ∣ m ∧ m • x = 0) ∧
      ∀ {n k : ℕ} {x : degree F n}, p ^ k • x = 0 → degreeMap (algebraMap F K) n x = 0 →
        x = 0 := by
  obtain ⟨K, hK⟩ := exists_maximal_isPExtension {p}ᶜ F (AlgebraicClosure F)
  refine ⟨K, hK, fun E _ _ _ ↦ exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure hK E,
    fun hx ↦ ?_, fun hpx hx ↦ eq_zero_of_pow_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hp
      (Set.notMem_compl_iff.2 (Set.mem_singleton p)) hK.prop hpx hx⟩
  obtain ⟨m, hm, hmx⟩ := exists_isPNumber_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hK.prop hx
  obtain ⟨hm0, hpm⟩ := (isPNumber_compl_singleton_iff hp).1 hm
  exact ⟨m, hm0, hpm, hmx⟩

end TauCeti.MilnorK.RestrictionKernelChecks
