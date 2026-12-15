/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import TauCeti.NumberTheory.BinaryQuartic.DiscriminantLocus
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.NumberTheory.GeometricSieve.PointsModPrime
import TauCeti.NumberTheory.MvPolynomial.ZModZeroCount
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Local density of values divisible by `p²`

Let `f ∈ ℤ[x₁, …, xₙ]` be coprime over `ℚ` to its partial derivative `∂f/∂xᵢ` in one variable.
Then there is a constant `C`, depending only on `f`, such that for every prime `p` the residues
`v ∈ (ℤ ⧸ p²)ⁿ` with `f(v) ≡ 0 (mod p²)` number at most `C · p ^ (2n - 2)`, a proportion at most
`C / p²` of all residues; in terms of the Haar probability measure on `ℤ_pⁿ`, the set where
`p² ∣ f` has measure `O(p⁻²)`, uniformly in `p`. This is the uniformity
estimate that makes the Euler products `∏_p (1 - μ_p(p² ∣ f))` of squarefree sieves converge; it
applies to the discriminants of binary quartic and binary cubic forms, whose coprimality to their
derivative in the last coefficient is `TauCeti.BinaryQuartic.isRelPrime_discPoly_pderiv` and
`TauCeti.Cubic.isRelPrime_discrPoly_pderiv`.

Sort the zeros of `f` modulo `p²` by their reductions `a` modulo `p`: those above `a` are the zero
lifts `MvPolynomial.zeroLifts f p 1 a`, and there are none unless `f(a) ≡ 0 (mod p)`. The zeros
`a` modulo `p` split into two kinds:

* `a` is singular, so in particular a common zero of `f` and `∂ᵢf` modulo `p`. Over `ℚ`, the
  coprime `f` and `∂ᵢf` cut out a locus of dimension at most `n - 2`
  (`Ideal.ringKrullDim_quotient_span_pair_add_two_le_of_isRelPrime`), so by the uniform bound for
  points modulo large primes there are `O(p ^ (n - 2))` such `a`, each with at most `pⁿ` zero
  lifts (`MvPolynomial.natCard_zeroLifts_of_isSingularMod`).
* `a` is smooth. There are `O(p ^ (n - 1))` zeros of `f` modulo `p`, and each smooth one has
  exactly `pⁿ⁻¹` zero lifts (`MvPolynomial.natCard_zeroLifts_of_not_isSingularMod`): this is
  Hensel's lemma modulo `p²`.

The finitely many primes below the thresholds of the point counts contribute at most
`p ^ (2n)` residues each and are absorbed into `C`. Primitivity of `f` is not needed for this
reason: a prime dividing every coefficient of `f` is one of those finitely many primes.

## Main results

* `TauCeti.GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le`: the bound
  `p² · #{v ∈ (ℤ ⧸ p²)ⁿ : f(v) = 0} ≤ C · p ^ (2n)` for every prime `p`.
* `TauCeti.BinaryQuartic.exists_sq_mul_ncard_disc_eq_zero_le`: the case of the discriminant of
  binary quartic forms, `n = 5`.
* `TauCeti.Cubic.exists_sq_mul_ncard_discr_eq_zero_le`: the case of the discriminant of binary
  cubic forms, `n = 4`.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), 191–242, proof of
  Theorem 2.21, display (43).
* B. Poonen, *Squarefree values of multivariable polynomials*, Duke Math. J. 118 (2003), 353–373.
* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, Lemma 3.6.
-/

public section

open MvPolynomial
open scoped Finset

namespace TauCeti.GeometricSieve

variable {σ : Type*}

section ZModSq

variable {p : ℕ} [Fact p.Prime]

/-- **Zeros modulo `p²` from zeros modulo `p`.** For every prime `p` and every variable `i`, the
zeros of `f` in `(ℤ ⧸ p²)ⁿ` number at most `pⁿ` times the common zeros of `f` and `∂ᵢf` in
`(ℤ ⧸ p)ⁿ`, plus `pⁿ⁻¹` times the zeros of `f` in `(ℤ ⧸ p)ⁿ`: sorted by their reductions modulo
`p`, they are the zero lifts `MvPolynomial.zeroLifts f p 1` of the zeros modulo `p`, of which a
smooth zero has `pⁿ⁻¹` (`MvPolynomial.natCard_zeroLifts_of_not_isSingularMod`) and a singular
zero, a common zero of `f` and `∂ᵢf`, at most `pⁿ`
(`MvPolynomial.natCard_zeroLifts_of_isSingularMod`). -/
private theorem ncard_zmod_sq_points_le [Finite σ] (f : MvPolynomial σ ℤ) (i : σ) :
    {v : σ → ZMod (p ^ 2) | aeval v f = 0}.ncard ≤
      {a : σ → ZMod p | aeval a f = 0 ∧ aeval a (pderiv i f) = 0}.ncard * p ^ Nat.card σ +
        {a : σ → ZMod p | aeval a f = 0}.ncard * p ^ (Nat.card σ - 1) := by
  classical
  let := Fintype.ofFinite σ
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- Count modulo `p ^ (1 + 1)` and `p ^ 1`, the moduli of `MvPolynomial.zeroLifts f p 1`.
  have key : {v : σ → ZMod (p ^ (1 + 1)) | aeval v f = 0}.ncard ≤
      {a : σ → ZMod (p ^ 1) | aeval a f = 0 ∧
        aeval (fun j ↦ ((a j).cast : ZMod p)) (pderiv i f) = 0}.ncard * p ^ Fintype.card σ +
        {a : σ → ZMod (p ^ 1) | aeval a f = 0}.ncard * p ^ (Fintype.card σ - 1) := by
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (NeZero.ne p)⟩
    have : NeZero (p ^ (1 + 1)) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
      Finset.sum_mul, ite_mul, one_mul, zero_mul, ← Finset.sum_add_distrib]
    rw [← Finset.card_filter, Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
      (f := (ZMod.castHom (Dvd.intro_left p (pow_succ' p 1).symm) (ZMod (p ^ 1)) ∘ ·))
      fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hfib : #{v ∈ {v : σ → ZMod (p ^ (1 + 1)) | aeval v f = 0} |
        ZMod.castHom (Dvd.intro_left p (pow_succ' p 1).symm) (ZMod (p ^ 1)) ∘ v = x} =
        Nat.card (f.zeroLifts p 1 x) := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
      congr 1
      ext y
      simp [and_comm]
    rw [hfib]
    rcases (f.zeroLifts p 1 x).eq_empty_or_nonempty with h | h
    · simp [h]
    have hx := f.aeval_eq_zero_of_mem_zeroLifts h.some_mem
    by_cases hs : f.IsSingularMod p x
    · rw [f.natCard_zeroLifts_of_isSingularMod one_ne_zero hs h,
        ite_eq_left ⟨hx, (f.isSingularMod_iff.mp hs) i⟩]
      exact Nat.le_add_right _ _
    · rw [f.natCard_zeroLifts_of_not_isSingularMod one_ne_zero hx hs, ite_eq_left hx]
      exact Nat.le_add_left _ _
  rw [pow_one] at key
  simp only [ZMod.cast_id] at key
  rwa [Nat.card_eq_fintype_card]

end ZModSq

/-- The point counts modulo `p` behind the local density: if `f` is coprime over `ℚ` to `∂ᵢf`,
the common zeros of `f` and `∂ᵢf` in `(ℤ ⧸ p)ⁿ` number `O(p ^ (n - 2))` and the zeros of `f`
number `O(p ^ (n - 1))`, for all large primes `p`. -/
private theorem exists_ncard_zmod_points_mul_le [Finite σ] {f : MvPolynomial σ ℤ} {i : σ}
    (hf : IsRelPrime (map (Int.castRingHom ℚ) f) (pderiv i (map (Int.castRingHom ℚ) f))) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : σ → ZMod p | aeval a f = 0 ∧ aeval a (pderiv i f) = 0}.ncard * p ^ 2 ≤
        K * p ^ Nat.card σ ∧
      {a : σ → ZMod p | aeval a f = 0}.ncard * p ^ 1 ≤ K * p ^ Nat.card σ := by
  have hdim : ringKrullDim (MvPolynomial σ ℚ) = Nat.card σ := by
    simp [ringKrullDim_eq_zero_of_field]
  -- `V(f, ∂ᵢf)` has codimension two over `ℚ`.
  obtain ⟨K₂, M₂, hK₂⟩ := exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le
    (Ideal.span {f, pderiv i f}) (k := 2) (n := Nat.card σ) (by
      rw [Ideal.map_span, Set.image_pair, ← pderiv_map, ← hdim]
      exact Ideal.ringKrullDim_quotient_span_pair_add_two_le_of_isRelPrime hf)
  -- `V(f)` has codimension one over `ℚ`, as `f ≠ 0`.
  have hf0 : map (Int.castRingHom ℚ) f ≠ 0 := fun h ↦
    not_isRelPrime_zero_zero (by rwa [h, map_zero] at hf)
  obtain ⟨K₁, M₁, hK₁⟩ := exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le
    (Ideal.span {f}) (k := 1) (n := Nat.card σ) (by
      rw [Ideal.map_span, Set.image_singleton, ← hdim]
      exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf0))
  refine ⟨max K₁ K₂, max M₁ M₂, fun p hp hpM ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard
      (t := {a : σ → ZMod p | ∀ g ∈ Ideal.span {f, pderiv i f}, aeval a g = 0})
      (fun a ha g hg ↦ ?_) (Set.toFinite _))) ((hK₂ p hp ((le_max_right _ _).trans_lt hpM)).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _)))
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hg
    simp [ha.1, ha.2]
  · refine le_trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard
      (t := {a : σ → ZMod p | ∀ g ∈ Ideal.span {f}, aeval a g = 0})
      (fun a ha g hg ↦ ?_) (Set.toFinite _))) ((hK₁ p hp ((le_max_left _ _).trans_lt hpM)).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _)))
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hg
    simp [show aeval a f = 0 from ha]

/-- **Local density of values divisible by `p²`.** Let `f ∈ ℤ[σ]`, with `σ` finite of cardinality
`n`, be coprime over `ℚ` to its partial derivative `∂ᵢf` in some variable `i`. Then there is a
constant `C` such that for every prime `p`, the residues `v ∈ (ℤ ⧸ p²)ⁿ` with `f(v) = 0` satisfy
`p² · #{v} ≤ C · p ^ (2n)`: they make up a proportion at most `C / p²` of all residues. -/
theorem exists_sq_mul_ncard_zmod_sq_points_le [Finite σ] (f : MvPolynomial σ ℤ) (i : σ)
    (hf : IsRelPrime (map (Int.castRingHom ℚ) f) (pderiv i (map (Int.castRingHom ℚ) f))) :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime →
      p ^ 2 * {v : σ → ZMod (p ^ 2) | aeval v f = 0}.ncard ≤ C * p ^ (2 * Nat.card σ) := by
  have : Nonempty σ := ⟨i⟩
  have hn : 1 ≤ Nat.card σ := Nat.card_pos
  obtain ⟨K, M₀, hK⟩ := exists_ncard_zmod_points_mul_le hf
  refine ⟨2 * K + M₀ ^ 2, fun p hp ↦ ?_⟩
  have := Fact.mk hp
  set N := {v : σ → ZMod (p ^ 2) | aeval v f = 0}.ncard
  by_cases hpM : M₀ < p
  · -- A large prime: lift the point counts modulo `p`.
    obtain ⟨hY, hZ⟩ := hK p hp hpM
    have hpn : p ^ Nat.card σ = p ^ 1 * p ^ (Nat.card σ - 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hn]
    calc p ^ 2 * N
        ≤ p ^ 2 * ({a : σ → ZMod p | aeval a f = 0 ∧ aeval a (pderiv i f) = 0}.ncard *
            p ^ Nat.card σ + {a : σ → ZMod p | aeval a f = 0}.ncard * p ^ (Nat.card σ - 1)) :=
          Nat.mul_le_mul_left _ (ncard_zmod_sq_points_le f i)
      _ = {a : σ → ZMod p | aeval a f = 0 ∧ aeval a (pderiv i f) = 0}.ncard * p ^ 2 *
            p ^ Nat.card σ + {a : σ → ZMod p | aeval a f = 0}.ncard * p ^ 1 * p ^ Nat.card σ := by
          rw [hpn]
          ring
      _ ≤ K * p ^ Nat.card σ * p ^ Nat.card σ + K * p ^ Nat.card σ * p ^ Nat.card σ := by
          gcongr
      _ ≤ (2 * K + M₀ ^ 2) * p ^ (2 * Nat.card σ) := by
          rw [two_mul (Nat.card σ), pow_add]
          nlinarith [Nat.zero_le (M₀ ^ 2 * (p ^ Nat.card σ * p ^ Nat.card σ))]
  · -- A small prime: there are only `p ^ (2n)` residues.
    have hall : N ≤ p ^ (2 * Nat.card σ) := by
      refine (Set.ncard_le_card _).trans_eq ?_
      rw [Nat.card_fun, Nat.card_zmod, ← pow_mul]
    calc p ^ 2 * N ≤ M₀ ^ 2 * p ^ (2 * Nat.card σ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (not_lt.mp hpM) 2) hall
      _ ≤ (2 * K + M₀ ^ 2) * p ^ (2 * Nat.card σ) :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end TauCeti.GeometricSieve

namespace TauCeti.BinaryQuartic

/-- **Binary quartic forms with discriminant divisible by `p²`.** There is a constant `C` such
that for every prime `p`, the binary quartic forms over `ℤ ⧸ p²` with vanishing discriminant
satisfy `p² · #{f} ≤ C · p ^ 10`: they make up a proportion at most `C / p²` of all forms. -/
theorem exists_sq_mul_ncard_disc_eq_zero_le :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime →
      p ^ 2 * {f : BinaryQuartic (ZMod (p ^ 2)) | disc f = 0}.ncard ≤ C * p ^ 10 := by
  obtain ⟨C, hC⟩ := GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le (discPoly ℤ)
    (Fin.last 4) (by
      rw [map_discPoly]
      exact isRelPrime_discPoly_pderiv (by norm_num) (by norm_num))
  refine ⟨C, fun p hp ↦ ?_⟩
  have h := hC p hp
  simp only [aeval_def, ← eval_map, map_discPoly, eval_discPoly, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact h

end TauCeti.BinaryQuartic

namespace TauCeti.Cubic

/-- **Binary cubic forms with discriminant divisible by `p²`.** There is a constant `C` such
that for every prime `p`, the binary cubic forms `a x³ + b x² y + c x y² + d y³` over `ℤ ⧸ p²`
with vanishing discriminant satisfy `p² · #{(a, b, c, d)} ≤ C · p ^ 8`: they make up a proportion
at most `C / p²` of all forms. -/
theorem exists_sq_mul_ncard_discr_eq_zero_le :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime →
      p ^ 2 * {v : Fin 4 → ZMod (p ^ 2) | Cubic.discr ⟨v 0, v 1, v 2, v 3⟩ = 0}.ncard ≤
        C * p ^ 8 := by
  obtain ⟨C, hC⟩ := GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le (discrPoly ℤ)
    (Fin.last 3) (by
      rw [map_discrPoly]
      exact isRelPrime_discrPoly_pderiv (by norm_num) (by norm_num))
  refine ⟨C, fun p hp ↦ ?_⟩
  have h := hC p hp
  simp only [aeval_def, ← eval_map, map_discrPoly, eval_discrPoly, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact h

end TauCeti.Cubic
