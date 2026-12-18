/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import TauCeti.NumberTheory.NumberField.Ideal.SpecialInert
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Ramification
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Special inert primes of `ℚ(√2)` in the quartic CM field `ℚ(√(√2 - 3))`

Let `K = ℚ(√2)`, presented by `θ : 𝓞 K` with `minpoly ℤ θ = X² - 2`, and let `F` be a quadratic
extension of `K` containing an algebraic integer `α` with `α² = θ - 3`. Since `θ - 3` is negative
at both real places of `K`, `F` is a CM field with maximal totally real subfield `K`. The element
`α` generates `F` over `ℚ`, with minimal polynomial `X⁴ + 6X² + 7` of discriminant `2¹⁰ · 7`, so
`F = ℚ(α)` is unramified outside `2` and `7`, and `7` ramifies in it.

This file decides which primes of `K` of degree one are special inert in `F`
(`Ideal.IsSpecialInert`). For a rational prime `p` and an integer `c` with `c² ≡ 2 mod p`, the
ideal `v = (p, θ - c)` is a prime of `K` of absolute norm `p`, and modulo `v` the generator
satisfies `α² ≡ c - 3`. The prime `v` is special inert in `F` exactly when `c - 3` is not a square
modulo `p` (`TauCeti.NumberField.Sqrt2.isSpecialInert_span_sub_intCast_iff`). For `p ≠ 2, 7`,
both directions come from the Kummer–Dedekind factorization
`X⁴ + 6X² + 7 ≡ (X² - (c - 3)) (X² + (c + 3)) mod p`: an irreducible factor `X² - (c - 3)` gives a
prime of `F` above `v` of residue degree two, and a root `d` of `X² - (c - 3)` gives a prime
`(p, α - d)` above `v` of residue degree one, so that `v` does not stay prime. At `p = 2` and
`p = 7` the residue `c - 3` is a square, and `v` is excluded by its norm or by the ramification
of `7`.

In particular `(17, θ - 6)` and `(103, θ - 38)` are special inert in `F`, because `3` is not a
square modulo `17` and `35` is not a square modulo `103`, while the other prime `(17, θ + 6)` above
`17` is not, because `-9 ≡ 5² mod 17`.

## Main results

* `TauCeti.NumberField.Sqrt2.minpoly_eq_of_sq_eq_sub_three` gives the minimal polynomial
  `X⁴ + 6X² + 7` from the two square equations in any characteristic-zero algebra.
* `TauCeti.NumberField.Sqrt2.adjoin_eq_top_of_sq_eq_sub_three` shows that `α` generates `F`
  over `ℚ` when `θ` generates `K` and `[F : K] = 2`.
* `TauCeti.NumberField.Sqrt2.isUnramifiedIn_of_sq_eq_sub_three`: every prime `p ≠ 2, 7` is
  unramified in `F`, and `TauCeti.NumberField.Sqrt2.not_isUnramifiedIn_seven_of_sq_eq_sub_three`:
  `7` is not.
* `TauCeti.NumberField.Sqrt2.isSpecialInert_span_sub_intCast_iff`: the special inertness
  criterion.
* `TauCeti.NumberField.Sqrt2.isSpecialInert_span_seventeen_sub_six`,
  `TauCeti.NumberField.Sqrt2.isSpecialInert_span_one_hundred_three_sub_thirty_eight`,
  `TauCeti.NumberField.Sqrt2.not_isSpecialInert_span_seventeen_add_six`: the primes `(17, θ - 6)`
  and `(103, θ - 38)` are special inert in `F`, and `(17, θ + 6)` is not.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definition 3.3.4.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §8, Proposition (8.3).
-/

public section

open Polynomial NumberField Ideal Module
open scoped NumberField

namespace TauCeti.NumberField.Sqrt2

/-! ### Primes of degree one of `ℚ(√2)` -/

section

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- No prime divides the conductor exponent of `θ`, since `𝓞 K = ℤ[θ]`. -/
private theorem not_dvd_exponent (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (p : ℕ) [hp : Fact p.Prime] : ¬p ∣ θ.exponent := by
  rw [NumberField.RingOfIntegers.exponent_eq_one_iff.mpr (adjoin_eq_top hmin hgen), Nat.dvd_one]
  exact hp.out.ne_one

omit [NumberField K] in
private theorem isRoot_map_minpoly (hmin : minpoly ℤ θ = X ^ 2 - 2) {p : ℕ} {c : ℤ}
    (hc : (c : ZMod p) ^ 2 = 2) :
    ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot c := by
  simp [hmin, hc]

/-- For `c² ≡ 2 mod p`, the ideal `(p, θ - c)` is a prime of `ℚ(√2)` above `p`. -/
private theorem span_sub_intCast_mem_primesOver (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {p : ℕ} [Fact p.Prime] {c : ℤ}
    (hc : (c : ZMod p) ^ 2 = 2) :
    span {(p : 𝓞 K), θ - c} ∈ primesOver (span {(p : ℤ)}) (𝓞 K) :=
  NumberField.Ideal.span_sub_intCast_mem_primesOver (not_dvd_exponent hmin hgen p)
    (isRoot_map_minpoly hmin hc)

end

/-! ### The quartic field `ℚ(√(√2 - 3))` -/

/-- The quartic `X⁴ + 6X² + 7` is irreducible over `ℤ`. -/
private theorem irreducible_quartic : Irreducible (X ^ 4 + 6 * X ^ 2 + 7 : ℤ[X]) := by
  -- Modulo 5, the quartic has neither a root nor a monic quadratic factor.
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) _ (by monicity!) ?_
  have hform : (X ^ 4 + 6 * X ^ 2 + 7 : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
      X ^ 4 + C 6 * X ^ 2 + C 0 * X + C 7 := by simp [C_ofNat]
  rw [hform]
  have hdeg : (X ^ 4 + C 6 * X ^ 2 + C 0 * X + C 7 : (ZMod 5)[X]).natDegree = 4 := by
    compute_degree!
  refine Monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    (by monicity!) (by rw [hdeg]; decide) ?_ ?_
  · simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    decide
  · simp only [X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff]
    decide

/-- A square root of `θ - 3`, with `θ² = 2`, has minimal polynomial `X⁴ + 6X² + 7` over `ℤ`
in any characteristic-zero algebra. -/
theorem minpoly_eq_of_sq_eq_sub_three {A B : Type*} [CommSemiring A] [Ring B] [Algebra A B]
    [CharZero B] {θ : A} {α : B} (hθ : θ ^ 2 = 2) (hα : α ^ 2 = algebraMap A B θ - 3) :
    minpoly ℤ α = X ^ 4 + 6 * X ^ 2 + 7 := by
  have heval : aeval α (X ^ 4 + 6 * X ^ 2 + 7 : ℤ[X]) = 0 := by
    have h2 : (α ^ 2 + 3) ^ 2 = 2 := by rw [hα, sub_add_cancel, ← map_pow, hθ, map_ofNat]
    simp only [map_add, map_pow, map_mul, aeval_X, map_ofNat]
    calc
      _ = (α ^ 2 + 3) ^ 2 - 2 := by
        noncomm_ring
        norm_num
      _ = 0 := by rw [h2, sub_self]
  have hm : (X ^ 4 + 6 * X ^ 2 + 7 : ℤ[X]).Monic := by monicity!
  refine (minpoly.unique' ℤ α hm heval ?_).symm
  intro q hq
  by_cases hn : q = 0
  · exact Or.inl hn
  refine Or.inr fun hroot => hq.not_ge (degree_le_of_dvd ?_ hn)
  -- Evaluating the Bézout identity at α kills the resultant even in a ring with zero
  -- divisors. Characteristic zero then gives its vanishing in ℤ.
  apply (hm.resultant_eq_zero_iff_dvd irreducible_quartic).mp
  obtain ⟨p, r, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant
    (X ^ 4 + 6 * X ^ 2 + 7 : ℤ[X]) q le_rfl le_rfl
      (Or.inl (hm.natDegree_pos_of_not_isUnit irreducible_quartic.not_isUnit).ne')
  apply_fun aeval α at h
  simpa only [map_add, map_mul, heval, hroot, zero_mul, zero_add, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_eq_zero] using h.symm

/-- If `F` is a quadratic extension of `ℚ(√2)` containing `α` with `α² = θ - 3`, then `α`
generates `F` over `ℚ`. -/
theorem adjoin_eq_top_of_sq_eq_sub_three {K F : Type*} [Field K] [Field F]
    [CharZero K] [CharZero F] [Algebra K F] {θ : 𝓞 K} {α : 𝓞 F}
    (hmin : minpoly ℤ θ = X ^ 2 - 2) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3) (hKF : finrank K F = 2) :
    Algebra.adjoin ℚ {(α : F)} = ⊤ := by
  have hdeg : finrank ℚ F = 4 := by
    rw [← Module.finrank_mul_finrank ℚ K F, finrank_eq_two hmin hgen, hKF]
  have : Module.Finite ℚ F := Module.finite_of_finrank_pos (by rw [hdeg]; decide)
  have : NumberField F := ⟨⟩
  -- The minimal polynomial has the full degree of the tower.
  rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (fun x _ => IsAlgebraic.of_finite ℚ x),
    Field.primitive_element_iff_minpoly_natDegree_eq, RingOfIntegers.minpoly_rat_coe,
    (minpoly.monic α.isIntegral).natDegree_map, minpoly_eq_of_sq_eq_sub_three (sq_eq_two hmin) hα,
    hdeg]
  compute_degree!

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
variable {F : Type*} [Field F] [NumberField F] [Algebra K F] {α : 𝓞 F}

/-- The generator `α` of the quartic field, as an integral primitive element of `F`. -/
private noncomputable def primitiveElement (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) : IntegralPrimitiveElement F :=
  ⟨α, adjoin_eq_top_of_sq_eq_sub_three hmin hgen hα hKF⟩

/-- The underlying element of `primitiveElement` is `α`. -/
private theorem primitiveElement_val (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) : (primitiveElement hmin hgen hα hKF).val = α :=
  rfl

/-- The discriminant of `X⁴ + 6X² + 7` is `2¹⁰ · 7`. -/
private theorem discr_quartic : (X ^ 4 + 6 * X ^ 2 + 7 : ℤ[X]).discr = 2 ^ 10 * 7 := by
  have h : (X ^ 4 + 6 * X ^ 2 + 7 : ℤ[X]) = X ^ 4 + C 6 * X ^ 2 + C 0 * X + C 7 := by
    simp only [map_ofNat, map_zero, zero_mul, add_zero]
  rw [h, TauCeti.discr_depressedQuartic]
  norm_num

/-- A prime dividing `2¹⁰ · 7` is `2` or `7`. -/
private theorem not_dvd_discr_quartic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    ¬(p : ℤ) ∣ 2 ^ 10 * 7 := by
  intro h
  have h' : p ∣ 2 ^ 10 * 7 := by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h2 | h7
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7)

/-- **Ramification in the quartic field.** Every prime `p ≠ 2, 7` is unramified in `F`, since it
does not divide the discriminant `2¹⁰ · 7` of the minimal polynomial of `α`. -/
theorem isUnramifiedIn_of_sq_eq_sub_three (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    Algebra.IsUnramifiedIn (𝓞 F) (span {(p : ℤ)}) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [← not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hpZ]
  intro h
  apply not_dvd_discr_quartic hp hp2 hp7
  rw [← discr_quartic, ← minpoly_eq_of_sq_eq_sub_three (sq_eq_two hmin) hα]
  have := (primitiveElement hmin hgen hα hKF).discr_minpoly_eq_index_sq_mul_discr
  rw [primitiveElement_val] at this
  rw [this]
  exact h.mul_left _

/-- **The prime `7` ramifies in the quartic field.** The discriminant `2¹⁰ · 7` of `X⁴ + 6X² + 7`
is the square of the index of `ℤ[α]` times the discriminant of `F`, so `7` does not divide the
index and divides the discriminant of `F`. -/
theorem not_isUnramifiedIn_seven_of_sq_eq_sub_three (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) : ¬Algebra.IsUnramifiedIn (𝓞 F) (span {((7 : ℕ) : ℤ)}) := by
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  rw [← not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) (by exact_mod_cast h7), not_not]
  have h := (primitiveElement hmin hgen hα hKF).discr_minpoly_eq_index_sq_mul_discr
  rw [primitiveElement_val] at h
  rw [minpoly_eq_of_sq_eq_sub_three (sq_eq_two hmin) hα, discr_quartic] at h
  rcases h7.dvd_or_dvd (h ▸ dvd_mul_left 7 (2 ^ 10) : (7 : ℤ) ∣ _) with hi | hd
  · obtain ⟨k, hk⟩ := h7.dvd_of_dvd_pow hi
    rw [hk] at h
    have h' : (7 : ℤ) * 1024 = 7 * (7 * (k ^ 2 * discr F)) := by linear_combination h
    have := mul_left_cancel₀ (by norm_num) h'
    omega
  · exact_mod_cast hd

/-- Primes `p ≠ 2, 7` do not divide the conductor exponent of the quartic generator. -/
private theorem not_dvd_exponent_of_sq_eq_sub_three (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    ¬p ∣ α.exponent := by
  have := (primitiveElement hmin hgen hα hKF).not_dvd_exponent_of_not_dvd_discr_minpoly
    (p := p) (by
      rw [primitiveElement_val, minpoly_eq_of_sq_eq_sub_three (sq_eq_two hmin) hα, discr_quartic]
      exact not_dvd_discr_quartic hp hp2 hp7)
  rwa [primitiveElement_val] at this

/-! ### Special inert primes -/

omit [NumberField F] in
/-- A proper ideal of `𝓞 F` containing `p` and the image of `θ - c` lies over the prime
`(p, θ - c)` of `ℚ(√2)`, which is maximal. -/
private theorem liesOver_span_sub_intCast (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {p : ℕ} [Fact p.Prime] {c : ℤ}
    (hc : (c : ZMod p) ^ 2 = 2) (P : Ideal (𝓞 F)) (hPtop : P ≠ ⊤) (hp : (p : 𝓞 F) ∈ P)
    (hθ : algebraMap (𝓞 K) (𝓞 F) (θ - c) ∈ P) :
    P.LiesOver (span {(p : 𝓞 K), θ - c}) := by
  have hv := span_sub_intCast_mem_primesOver hmin hgen hc
  have : (span {(p : 𝓞 K), θ - c}).IsPrime := hv.1
  have hmax : (span {(p : 𝓞 K), θ - c}).IsMaximal := primesOver.isMaximal ⟨_, hv⟩
  refine ⟨hmax.eq_of_le (comap_ne_top _ hPtop) ?_⟩
  rw [span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨by simpa [mem_comap] using hp, hθ⟩

/-- If `c - 3` is a square `d²` modulo `p`, the prime `(p, θ - c)` is not special inert: the prime
`(p, α - d)` of `F` above it has residue degree one, while `v 𝓞 F` would have residue degree two. -/
private theorem not_isSpecialInert_of_isSquare (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) {p : ℕ} [Fact p.Prime] (hexp : ¬p ∣ α.exponent) {c : ℤ}
    (hc : (c : ZMod p) ^ 2 = 2) (hsq : IsSquare ((c : ZMod p) - 3)) :
    ¬(span {(p : 𝓞 K), θ - c}).IsSpecialInert F := by
  intro h
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨d, rfl⟩ := ZMod.intCast_surjective r
  have hroot : ((minpoly ℤ α).map (Int.castRingHom (ZMod p))).IsRoot d := by
    simp only [minpoly_eq_of_sq_eq_sub_three (sq_eq_two hmin) hα, IsRoot, eval_map, eval₂_add,
      eval₂_pow, eval₂_mul, eval₂_X, eval₂_ofNat]
    linear_combination (↑d * ↑d + (c : ZMod p) + 3) * hr.symm + hc
  set P := span {(p : 𝓞 F), α - d}
  have hP := NumberField.Ideal.span_sub_intCast_mem_primesOver hexp hroot
  have : P.IsPrime := hP.1
  have : P.LiesOver (span {(p : ℤ)}) := hP.2
  -- The integer `d² - (c - 3)` is a multiple of `p`, so `θ - c ≡ (α + d)(α - d) mod p`.
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ d * d - (c - 3) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hr]
    ring
  have hθ : algebraMap (𝓞 K) (𝓞 F) (θ - c) = (α + d) * (α - d) + p * m := by
    have hm' : ((d * d - (c - 3) : ℤ) : 𝓞 F) = ((p * m : ℤ) : 𝓞 F) := by rw [hm]
    push_cast at hm'
    rw [map_sub, eq_add_of_sub_eq hα.symm, map_intCast]
    linear_combination hm'
  have hlo := liesOver_span_sub_intCast hmin hgen hc P hP.1.ne_top (subset_span (by simp))
    (hθ ▸ add_mem (mul_mem_left _ _ (subset_span (by simp)))
      (mul_mem_right _ _ (subset_span (by simp))))
  have hle : (span {(p : 𝓞 K), θ - c}).map (algebraMap (𝓞 K) (𝓞 F)) ≤ P := by
    rw [map_le_iff_le_comap, ← under_def, ← hlo.over]
  have hne : (span {(p : 𝓞 K), θ - c}).map (algebraMap (𝓞 K) (𝓞 F)) ≠ ⊥ := by
    rw [Ne, map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 F))]
    exact h.ne_bot
  have := h.inertiaDeg_int_map
  rw [(h.isPrime_map.isMaximal hne).eq_of_le hP.1.ne_top hle,
    NumberField.Ideal.inertiaDeg_span_sub_intCast hexp hroot, hKF] at this
  omega

/-- If `c - 3` is not a square modulo `p ≠ 2, 7`, the prime `(p, θ - c)` is special inert: the
irreducible factor `X² - (c - 3)` of `X⁴ + 6X² + 7` modulo `p` gives a prime of `F` above it of
residue degree two. -/
private theorem isSpecialInert_of_not_isSquare (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) {c : ℤ}
    (hc : (c : ZMod p) ^ 2 = 2) (hsq : ¬IsSquare ((c : ZMod p) - 3)) :
    (span {(p : 𝓞 K), θ - c}).IsSpecialInert F := by
  have hexp := not_dvd_exponent_of_sq_eq_sub_three hmin hgen hα hKF hp.out hp2 hp7
  set Q : ℤ[X] := X ^ 2 - C (c - 3) with hQdef
  have hQmap : Q.map (Int.castRingHom (ZMod p)) = X ^ 2 - C ((c : ZMod p) - 3) := by
    simp [hQdef, C_ofNat]
  have hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod α p := by
    rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff, hQmap]
    refine ⟨irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ hsq ⟨x, ?_⟩,
      by monicity!, ⟨X ^ 2 + C ((c : ZMod p) + 3), ?_⟩⟩
    · rw [natDegree_X_pow_sub_C]
      decide
    · simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hx
      linear_combination -hx
    · have hC : (C (c : ZMod p)) ^ 2 = 2 := by rw [← map_pow, hc, map_ofNat]
      simp only [minpoly_eq_of_sq_eq_sub_three (sq_eq_two hmin) hα, Polynomial.map_add,
        Polynomial.map_pow, Polynomial.map_mul, map_X, Polynomial.map_ofNat, map_sub, map_add,
        map_ofNat]
      linear_combination hC
  set P := ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm
    ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ : Ideal (𝓞 F))
  have hPeq : P = span {(p : 𝓞 F), aeval α Q} :=
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hexp hQ
  have : P.IsPrime := ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm
    ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩).property.1
  have : P.LiesOver (span {(p : 𝓞 K), θ - c}) := by
    refine liesOver_span_sub_intCast hmin hgen hc P IsPrime.ne_top' ?_ ?_ <;> rw [hPeq]
    · exact subset_span (by simp)
    · refine subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
      rw [map_sub, eq_add_of_sub_eq hα.symm]
      simp only [map_intCast, hQdef, eq_intCast, Int.cast_sub, Int.cast_ofNat, aeval_sub, map_pow,
        aeval_X, map_ofNat]
      ring
  have hv := span_sub_intCast_mem_primesOver hmin hgen hc
  have : (span {(p : 𝓞 K), θ - c}).LiesOver (span {(p : ℤ)}) := hv.2
  have hN := NumberField.Ideal.absNorm_span_sub_intCast (not_dvd_exponent hmin hgen p)
    (isRoot_map_minpoly hmin hc)
  refine IsSpecialInert.of_inertiaDeg_eq_finrank (by rw [hN]; exact hp.out) (by rwa [hN]) ?_ P ?_
  · rw [hN]
    exact isUnramifiedIn_of_sq_eq_sub_three hmin hgen hα hKF hp.out hp2 hp7
  · have htower := inertiaDeg_tower (span {(p : 𝓞 K), θ - c}) P (R := ℤ)
    rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hQ,
      hQmap, natDegree_X_pow_sub_C, NumberField.Ideal.inertiaDeg_span_sub_intCast
        (not_dvd_exponent hmin hgen p) (isRoot_map_minpoly hmin hc), one_mul] at htower
    rw [hKF, ← htower]

/-- Every element of `ZMod 2` is a square. -/
private theorem isSquare_sub_three_two (x : ZMod 2) : IsSquare (x - 3) := by
  revert x
  unfold IsSquare
  decide

/-- Modulo `7` the square roots of `2` are `±3`, and `3 - 3 = 0²`, `-3 - 3 = 1²`. -/
private theorem isSquare_sub_three_seven (x : ZMod 7) (hx : x ^ 2 = 2) : IsSquare (x - 3) := by
  revert x
  unfold IsSquare
  decide

/-- **Special inert primes of `ℚ(√2)` in the quartic field.** Let `F` be a quadratic extension of
`ℚ(√2)` containing `α` with `α² = θ - 3`, let `p` be a prime and `c` an integer with
`c² ≡ 2 mod p`. Then the prime `(p, θ - c)` of `ℚ(√2)` is special inert in `F` if and only if
`c - 3` is not a square modulo `p`. -/
theorem isSpecialInert_span_sub_intCast_iff (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) {p : ℕ} [hp : Fact p.Prime] {c : ℤ} (hc : (c : ZMod p) ^ 2 = 2) :
    (span {(p : 𝓞 K), θ - c}).IsSpecialInert F ↔ ¬IsSquare ((c : ZMod p) - 3) := by
  have hN := NumberField.Ideal.absNorm_span_sub_intCast (not_dvd_exponent hmin hgen p)
    (isRoot_map_minpoly hmin hc)
  -- At `p = 2` and `p = 7` every residue is a square `c - 3`, and the prime is excluded from
  -- special inertness by its norm or by the ramification of `7` in `F`.
  by_cases hp2 : p = 2
  · subst hp2
    exact iff_of_false (fun h ↦ h.absNorm_ne_two hN) (not_not.mpr (isSquare_sub_three_two _))
  by_cases hp7 : p = 7
  · subst hp7
    refine iff_of_false (fun h ↦ not_isUnramifiedIn_seven_of_sq_eq_sub_three hmin hgen hα hKF
      (hN ▸ h.isUnramifiedIn)) (not_not.mpr (isSquare_sub_three_seven _ hc))
  exact ⟨fun h hsq ↦ not_isSpecialInert_of_isSquare hmin hgen hα hKF
    (not_dvd_exponent_of_sq_eq_sub_three hmin hgen hα hKF hp.out hp2 hp7) hc hsq h,
    isSpecialInert_of_not_isSquare hmin hgen hα hKF hp2 hp7 hc⟩

/-- The prime `(17, θ - 6)` of `ℚ(√2)` is special inert in the quartic field: `α² ≡ 3` modulo it,
and `3` is not a square modulo `17`. -/
theorem isSpecialInert_span_seventeen_sub_six (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) : (span {(17 : 𝓞 K), θ - 6}).IsSpecialInert F := by
  have hc : ((6 : ℤ) : ZMod 17) ^ 2 = 2 := by decide
  have hsq : ¬IsSquare (((6 : ℤ) : ZMod 17) - 3) := by unfold IsSquare; decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := (isSpecialInert_span_sub_intCast_iff hmin hgen hα hKF hc).mpr hsq
  simpa using h

/-- The prime `(103, θ - 38)` of `ℚ(√2)` is special inert in the quartic field: `α² ≡ 35` modulo
it, and `35` is not a square modulo `103`. -/
theorem isSpecialInert_span_one_hundred_three_sub_thirty_eight (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) : (span {(103 : 𝓞 K), θ - 38}).IsSpecialInert F := by
  have hc : ((38 : ℤ) : ZMod 103) ^ 2 = 2 := by decide
  have hsq : ¬IsSquare (((38 : ℤ) : ZMod 103) - 3) := by unfold IsSquare; decide
  have : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  have h := (isSpecialInert_span_sub_intCast_iff hmin hgen hα hKF hc).mpr hsq
  simpa using h

/-- The conjugate prime `(17, θ + 6)` of `ℚ(√2)` is not special inert in the quartic field: modulo
it `α² ≡ -9 ≡ 5²`, so it splits. -/
theorem not_isSpecialInert_span_seventeen_add_six (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hα : α ^ 2 = algebraMap (𝓞 K) (𝓞 F) θ - 3)
    (hKF : finrank K F = 2) : ¬(span {(17 : 𝓞 K), θ + 6}).IsSpecialInert F := by
  have hc : ((-6 : ℤ) : ZMod 17) ^ 2 = 2 := by decide
  have hsq : IsSquare (((-6 : ℤ) : ZMod 17) - 3) := ⟨5, by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := (isSpecialInert_span_sub_intCast_iff hmin hgen hα hKF hc).not.mpr (not_not.mpr hsq)
  simpa [sub_neg_eq_add] using h

end TauCeti.NumberField.Sqrt2
