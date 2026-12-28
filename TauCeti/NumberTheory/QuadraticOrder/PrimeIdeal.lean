/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.NumberTheory.QuadraticOrder.CyclicQuotient
public import TauCeti.NumberTheory.QuadraticOrder.Reduction

/-!
# Primes above a rational prime in an integral quadratic algebra

Let `ℤ[ω] = QuadraticAlgebra ℤ a b`, so `ω² = a + b ω`: the quadratic orders `ℤ[√d]` and
`ℤ[(1 + √d)/2]` are of this shape. Here `f = X² - b X - a` denotes the minimal polynomial of `ω`
and `p` a rational prime. This file specializes the general Dedekind–Kummer description of ideals
in `TauCeti.Algebra.QuadraticAlgebra.Ideal` to `ℤ[ω]` above `p`:

* the ideal `𝔭_r = (p, ω - r)` is maximal exactly when `r` is a root of `f` modulo `p`
  (`isMaximal_span_natCast_omega_sub_iff`), in which case it is the kernel of the evaluation
  `ℤ[ω] → ℤ/p` sending `ω ↦ r`, with residue field of size `p`
  (`card_quotient_span_natCast_omega_sub`) and `x ∈ 𝔭_r ↔ p ∣ x.re + x.im r`;
* the second root is `b - r`, and the product formula
  `(p, ω - r) (p, ω - (b - r)) = (p)` holds exactly when `p` does not divide both `f'(r) = 2r - b`
  and `f(r) / p` (`span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff`). This is the
  quadratic case of Dedekind's criterion, stated as an identity of ideals of the order `ℤ[ω]`
  itself, maximal or not. In the maximal order of a quadratic field it holds at every prime; in
  `ℤ[√d]`, `(2, √d - 1)² = (2)` holds exactly when `d ≡ 3 (mod 4)`, failing in particular at the
  conductor `2` when `d ≡ 1 (mod 4)` (`span_two_omega_sub_one_sq_eq_span_two_iff`);
* every prime of `ℤ[ω]` containing `p` is `𝔭_r` or `𝔭_(b - r)` (`eq_or_eq_of_natCast_mem`),
  whether or not the criterion holds; the two coincide exactly when `p ∣ 2r - b`, that is, when
  `p` divides the discriminant `b² + 4a` of `f`
  (`span_natCast_omega_sub_eq_span_natCast_omega_sub_iff`);
* if `f` has no root modulo `p`, then `(p)` itself is maximal, so `p` is inert
  (`isMaximal_span_natCast_iff`), and conversely; in `ℤ[√r]` this says that `r` is not a square
  modulo `p` (`isMaximal_span_natCast_iff_not_isSquare`);
* together, the primes of `ℤ[ω]` above `p` are exactly `(p)` when `f` has no root modulo `p`, and
  the ideals `𝔭_r` otherwise (`isPrime_and_natCast_mem_iff`).

For a monogenic order inside a number field, Mathlib's Kummer–Dedekind theorem
(`KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`) describes the primes of
the ring of integers above a prime not dividing the conductor, and
`TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_index_iff` decides when that hypothesis
holds. The statements here need neither a Dedekind domain nor an ambient field. The facts about
`(p, ω - r)` that hold for every modulus, such as its membership criterion and its residue ring
`ℤ/p`, are in `TauCeti.NumberTheory.QuadraticOrder.CyclicQuotient`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §5.B and §7.D.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, Proposition 8.3.
-/

public section

namespace QuadraticAlgebra

variable {a b : ℤ} {p : ℕ} {r : ℤ}

private theorem map_span_natCast_eq :
    (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (QuadraticAlgebra ℤ a b)) =
      Ideal.span {(p : QuadraticAlgebra ℤ a b)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem map_span_natCast_sup_span_omega_sub :
    (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (QuadraticAlgebra ℤ a b)) ⊔
        Ideal.span {ω - algebraMap ℤ (QuadraticAlgebra ℤ a b) r} =
      Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  rw [map_span_natCast_eq, ← Ideal.span_union, Set.singleton_union]
  simp

variable [Fact p.Prime]

private theorem isMaximal_span_intCast_prime : (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp Fact.out).irreducible

/-- **The prime `(p, ω - r)`.** For a rational prime `p`, the ideal `(p, ω - r)` of `ℤ[ω]` is
maximal if and only if `r` is a root of `X² - b X - a` modulo `p`. -/
theorem isMaximal_span_natCast_omega_sub_iff :
    (Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)}).IsMaximal ↔
      (p : ℤ) ∣ r ^ 2 - b * r - a := by
  have := isMaximal_span_intCast_prime (p := p)
  rw [← map_span_natCast_sup_span_omega_sub, isMaximal_map_sup_span_omega_sub_iff_mem,
    Ideal.mem_span_singleton]

/-- **Dedekind's criterion for a quadratic order.** Let `r` be a root of `X² - b X - a` modulo
`p`, so that `b - r` is the second root. Then `p` factors as `(p) = (p, ω - r) (p, ω - (b - r))`
in `ℤ[ω]` if and only if `p` does not divide both the derivative `2r - b` and the quotient
`(r² - b r - a)/p`, that is, unless `p ∣ 2r - b` and `p² ∣ r² - b r - a`. -/
theorem span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff
    (hr : (p : ℤ) ∣ r ^ 2 - b * r - a) :
    Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} *
        Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - ((b - r : ℤ) : QuadraticAlgebra ℤ a b)} =
        Ideal.span {(p : QuadraticAlgebra ℤ a b)} ↔
      ¬ ((p : ℤ) ∣ 2 * r - b ∧ (p : ℤ) ^ 2 ∣ r ^ 2 - b * r - a) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm⟩ := hr
  have hsq : (p : ℤ) ^ 2 ∣ r ^ 2 - b * r - a ↔ (p : ℤ) ∣ m := by
    rw [hm, sq, mul_dvd_mul_iff_left hp0]
  have hmax := isMaximal_span_intCast_prime (p := p)
  have hgen := span_pair_omega_sub_mul_span_pair_omega_sub_eq_iff
    (a := a) (b := b) (isRegular_iff_ne_zero.mpr hp0) hm
  simp only [eq_intCast, Int.cast_natCast] at hgen
  rw [hgen, hsq]
  refine ⟨fun htop ⟨hd, hm'⟩ ↦ hmax.ne_top ?_, fun hnot ↦ by_contra fun hne ↦ hnot ?_⟩
  · have hle : Ideal.span {(p : ℤ), 2 * r - b, m} ≤ Ideal.span {(p : ℤ)} := by
      simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
        Ideal.mem_span_singleton]
      exact ⟨dvd_rfl, hd, hm'⟩
    exact top_le_iff.mp (htop ▸ hle)
  · have heq := hmax.eq_of_le hne (Ideal.span_mono (by simp))
    refine ⟨Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span (by simp)),
      Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span (by simp))⟩

/-- **The ramified case of Dedekind's criterion.** If `r` is a double root of `X² - b X - a`
modulo `p` (that is, `p ∣ 2r - b`), then `(p) = (p, ω - r)²` exactly when
`p² ∤ r² - b r - a`. -/
theorem span_natCast_omega_sub_sq_eq_iff (hr : (p : ℤ) ∣ r ^ 2 - b * r - a)
    (hs : (p : ℤ) ∣ 2 * r - b) :
    Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ^ 2 =
        Ideal.span {(p : QuadraticAlgebra ℤ a b)} ↔
      ¬ (p : ℤ) ^ 2 ∣ r ^ 2 - b * r - a := by
  have h𝔮 : Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - ((b - r : ℤ) : QuadraticAlgebra ℤ a b)} =
      Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} :=
    (span_natCast_omega_sub_eq_iff hr).mpr (by convert hs using 1; ring)
  have h := span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff hr
  rw [h𝔮] at h
  rw [sq, h]
  simp [hs]

/-- **Dedekind's criterion at `2` in `ℤ[√d]`.** In `ℤ[√d]`, the ideal `(2, √d - 1)` satisfies
`(2, √d - 1)² = (2)` if and only if `d ≡ 3 (mod 4)`. In particular, for `d ≡ 1 (mod 4)` (where
`ℤ[√d]` has conductor `2` in `ℤ[(1 + √d)/2]`), Dedekind's criterion fails at `2`. -/
theorem span_two_omega_sub_one_sq_eq_span_two_iff {d : ℤ} :
    Ideal.span {(2 : QuadraticAlgebra ℤ d 0), ω - 1} ^ 2 = Ideal.span {2} ↔ d % 4 = 3 := by
  by_cases hd : (2 : ℤ) ∣ 1 ^ 2 - 0 * 1 - d
  · have h := span_natCast_omega_sub_sq_eq_iff (p := 2) (a := d) (b := 0) (r := 1) hd
      (by norm_num)
    simp only [Nat.cast_ofNat, Int.cast_one] at h
    rw [h]
    norm_num at hd ⊢
    omega
  · constructor
    · intro hsq
      have htop : Ideal.span {(2 : QuadraticAlgebra ℤ d 0), ω - 1} = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have h1d : (1 - d : QuadraticAlgebra ℤ d 0) ∈
            Ideal.span {(2 : QuadraticAlgebra ℤ d 0), ω - 1} := by
          have hprod : (1 - d : QuadraticAlgebra ℤ d 0) = -((ω - 1) * (ω + 1)) := by
            ext <;> simp; ring
          rw [hprod]
          exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        have hd2 : (2 : ℤ) ∣ d := by norm_num at hd; omega
        obtain ⟨k, hk⟩ := hd2
        have hdmem : (d : QuadraticAlgebra ℤ d 0) ∈
            Ideal.span {(2 : QuadraticAlgebra ℤ d 0), ω - 1} := by
          rw [hk, Int.cast_mul, Int.cast_ofNat]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        simpa using add_mem h1d hdmem
      rw [htop, sq, Ideal.mul_top] at hsq
      have h1 : (1 : QuadraticAlgebra ℤ d 0) ∈ Ideal.span {((2 : ℕ) : QuadraticAlgebra ℤ d 0)} := by
        rw [Nat.cast_ofNat, ← hsq]
        exact Submodule.mem_top
      have := (mem_span_natCast_iff.mp h1).1
      norm_num at this
    · intro hd4
      norm_num at hd
      omega

/-- **The primes above a split or ramified `p`.** If `r` is a root of `X² - b X - a` modulo `p`,
every prime ideal of `ℤ[ω]` containing `p` is `(p, ω - r)` or `(p, ω - (b - r))`. This needs no
Dedekind criterion, so it also holds at primes dividing the conductor of a nonmaximal order. -/
theorem eq_or_eq_of_natCast_mem (hr : (p : ℤ) ∣ r ^ 2 - b * r - a)
    {P : Ideal (QuadraticAlgebra ℤ a b)} [P.IsPrime] (hP : (p : QuadraticAlgebra ℤ a b) ∈ P) :
    P = Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ∨
      P = Ideal.span {(p : QuadraticAlgebra ℤ a b),
        ω - ((b - r : ℤ) : QuadraticAlgebra ℤ a b)} := by
  have := isMaximal_span_intCast_prime (p := p)
  have h := eq_or_eq_of_map_le (a := a) (b := b) (Ideal.mem_span_singleton.mpr hr)
    (by rw [map_span_natCast_eq, Ideal.span_singleton_le_iff_mem]; exact hP)
  simpa only [map_span_natCast_sup_span_omega_sub] using h

/-- **The inert case.** The ideal `(p)` of `ℤ[ω]` is maximal, that is, `p` is inert, exactly when
`X² - b X - a` has no root modulo `p`. -/
theorem isMaximal_span_natCast_iff :
    (Ideal.span {(p : QuadraticAlgebra ℤ a b)}).IsMaximal ↔
      ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - b * r - a := by
  rw [← map_span_natCast_eq, isMaximal_map_algebraMap_iff,
    and_iff_right isMaximal_span_intCast_prime]
  simp only [Ideal.mem_span_singleton]

/-- **The inert case in `ℤ[√r]`.** The ideal `(p)` of `ℤ[√r] = QuadraticAlgebra ℤ r 0` is maximal
exactly when `r` is not a square modulo `p`. This is `isMaximal_span_natCast_iff` at `X² - r`. -/
theorem isMaximal_span_natCast_iff_not_isSquare :
    (Ideal.span {(p : QuadraticAlgebra ℤ r 0)}).IsMaximal ↔ ¬IsSquare (r : ZMod p) := by
  rw [isMaximal_span_natCast_iff, ← not_exists]
  refine not_congr ⟨fun ⟨s, hs⟩ ↦ ⟨s, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hs
    push_cast at h
    grind
  · obtain ⟨s, rfl⟩ := ZMod.intCast_surjective t
    refine ⟨s, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
    push_cast
    grind

/-- **When the two primes above `p` coincide.** For a root `r` of `X² - b X - a` modulo `p`, the
ideals `(p, ω - r)` and `(p, ω - (b - r))` coincide exactly when `p` divides the discriminant
`b² + 4a` of `X² - b X - a`. -/
theorem span_natCast_omega_sub_eq_span_natCast_omega_sub_iff
    (hr : (p : ℤ) ∣ r ^ 2 - b * r - a) :
    Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} =
        Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - ((b - r : ℤ) : QuadraticAlgebra ℤ a b)} ↔
      (p : ℤ) ∣ b ^ 2 + 4 * a := by
  rw [← map_span_natCast_sup_span_omega_sub, ← map_span_natCast_sup_span_omega_sub,
    map_sup_span_omega_sub_eq_map_sup_span_omega_sub_iff
      isMaximal_span_intCast_prime.isPrime.isRadical (Ideal.mem_span_singleton.mpr hr),
    Ideal.mem_span_singleton]

/-- **The primes above `p`.** A prime ideal `P` of `ℤ[ω]` contains the rational prime `p` exactly
when either `X² - b X - a` has no root modulo `p` and `P = (p)`, or `P = (p, ω - r)` for a root
`r` of `X² - b X - a` modulo `p`. This lists every prime of `ℤ[ω]` above `p`, including at primes
dividing the conductor of a nonmaximal order. -/
theorem isPrime_and_natCast_mem_iff {P : Ideal (QuadraticAlgebra ℤ a b)} :
    P.IsPrime ∧ (p : QuadraticAlgebra ℤ a b) ∈ P ↔
      (P = Ideal.span {(p : QuadraticAlgebra ℤ a b)} ∧
          ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - b * r - a) ∨
        ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - b * r - a ∧
          P = Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  have := isMaximal_span_intCast_prime (p := p)
  have h := isPrime_and_map_le_iff (a := a) (b := b) (M := Ideal.span {(p : ℤ)}) (P := P)
  simp only [map_span_natCast_sup_span_omega_sub] at h
  simpa only [map_span_natCast_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    using h

end QuadraticAlgebra
