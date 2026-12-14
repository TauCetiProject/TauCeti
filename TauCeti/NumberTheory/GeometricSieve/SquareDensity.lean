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
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.ZMod.AddMulEquiv
import TauCeti.NumberTheory.GeometricSieve.PointsModPrime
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

Write a residue modulo `p²` as `a + p b` with `a, b ∈ (ℤ ⧸ p)ⁿ`. Since `p² = 0` in `ℤ ⧸ p²`, the
first-order Taylor expansion `f(a + p b) = f(a) + p ∑ⱼ bⱼ ∂ⱼf(a)` is exact there
(`MvPolynomial.aeval_add_smul_of_sq_eq_zero`). So `f(a + p b) = 0` forces `f(a) ≡ 0 (mod p)`, and
the pairs `(a, b)` split into two kinds:

* `a` is a common zero of `f` and `∂ᵢf` modulo `p`. Over `ℚ`, the coprime `f` and `∂ᵢf` cut out a
  locus of dimension at most `n - 2`
  (`Ideal.ringKrullDim_quotient_span_pair_add_two_le_of_isRelPrime`), so by the uniform bound for
  points modulo large primes there are `O(p ^ (n - 2))` such `a`, each with `pⁿ` choices of `b`.
* `a` is a zero of `f` but not of `∂ᵢf` modulo `p`. There are `O(p ^ (n - 1))` such `a`, and for
  each the coordinates `bⱼ`, `j ≠ i`, determine `bᵢ`, since `∂ᵢf(a)` is invertible.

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

namespace TauCeti.GeometricSieve

variable {σ : Type*}

section ZModSq

variable {p : ℕ}

/-- Reduction from `ℤ ⧸ p²` to `ℤ ⧸ p`. -/
private abbrev reduce (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

/-- The number of elements of `κ → ℤ ⧸ p` for a finite type `κ`. -/
private theorem ncard_univ_fun_zmod (κ : Type*) [Finite κ] :
    (Set.univ : Set (κ → ZMod p)).ncard = p ^ Nat.card κ := by
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_zmod]

variable [Fact p.Prime]

/-- The lift `a ↦ a.val` of `ℤ ⧸ p` to `ℤ ⧸ p²` is a section of the reduction. -/
private theorem reduce_natCast_val (x : ZMod p) : reduce p (x.val : ZMod (p ^ 2)) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- In `ℤ ⧸ p²`, `p y = 0` forces `y ≡ 0 (mod p)`. -/
private theorem reduce_eq_zero_of_natCast_mul_eq_zero {y : ZMod (p ^ 2)}
    (h : (p : ZMod (p ^ 2)) * y = 0) : reduce p y = 0 := by
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos (by rw [← pow_two p]; exact h)

/-- The lift `a ↦ (a.val)ⱼ` of points of `(ℤ ⧸ p)^σ` to `(ℤ ⧸ p²)^σ`. -/
private def liftVal (a : σ → ZMod p) : σ → ZMod (p ^ 2) :=
  fun j ↦ ((a j).val : ZMod (p ^ 2))

/-- The parametrization `(a, b) ↦ a + p b` of `(ℤ ⧸ p²)^σ` by pairs of points of `(ℤ ⧸ p)^σ`. -/
private def liftPair (ab : (σ → ZMod p) × (σ → ZMod p)) : σ → ZMod (p ^ 2) :=
  liftVal ab.1 + (p : ZMod (p ^ 2)) • liftVal ab.2

private theorem reduce_comp_liftVal (a : σ → ZMod p) : reduce p ∘ liftVal a = a :=
  funext fun j ↦ reduce_natCast_val (a j)

private theorem reduce_comp_liftPair (ab : (σ → ZMod p) × (σ → ZMod p)) :
    reduce p ∘ liftPair ab = ab.1 :=
  funext fun j ↦ by
    simp only [liftPair, liftVal, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]

/-- Every point of `(ℤ ⧸ p²)^σ` is `a + p b`: coordinatewise, this is the digit expansion
`TauCeti.zmodAddMulEquiv p p` of residues modulo `p * p`. -/
private theorem surjective_liftPair : Function.Surjective (liftPair (σ := σ) (p := p)) := by
  intro v
  choose x hx using fun j ↦ (zmodAddMulEquiv p p).surjective (ZMod.ringEquivCongr (sq p) (v j))
  refine ⟨(fun j ↦ (x j).1, fun j ↦ (x j).2),
    funext fun j ↦ (ZMod.ringEquivCongr (sq p)).injective ?_⟩
  rw [← hx j, zmodAddMulEquiv_apply]
  simp only [liftPair, liftVal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    map_natCast, Nat.cast_add, Nat.cast_mul]

/-- **Hensel uniqueness modulo `p²`.** If `∂ᵢf(a) ≠ 0` modulo `p`, two zeros `a + p b` and
`a + p b'` of `f` modulo `p²` with `bⱼ = b'ⱼ` for `j ≠ i` coincide: by the first-order Taylor
expansion, exact as `p² = 0`, their difference is `p ∂ᵢf(a) (bᵢ - b'ᵢ) = 0`. -/
private theorem eq_of_aeval_liftPair_eq_zero [Finite σ] {f : MvPolynomial σ ℤ} {i : σ}
    {a b b' : σ → ZMod p} (ha : aeval a (pderiv i f) ≠ 0) (hb : aeval (liftPair (a, b)) f = 0)
    (hb' : aeval (liftPair (a, b')) f = 0) (hoff : ∀ j ≠ i, b j = b' j) : b = b' := by
  classical
  let := Fintype.ofFinite σ
  have htaylor (c : σ → ZMod p) : aeval (liftPair (a, c)) f =
      aeval (liftVal a) f + p * ∑ j, aeval (liftVal a) (pderiv j f) * liftVal c j :=
    aeval_add_smul_of_sq_eq_zero f (ZMod.natCast_pow_eq_zero_of_le p le_rfl) _ _
  have h0 : (p : ZMod (p ^ 2)) *
      ∑ j, aeval (liftVal a) (pderiv j f) * (liftVal b j - liftVal b' j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination hb - hb' - htaylor b + htaylor b'
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [liftVal, hoff j hj]) (by simp)] at h0
  have hred := reduce_eq_zero_of_natCast_mul_eq_zero h0
  rw [map_mul, map_sub, comp_aeval_apply_int, reduce_comp_liftVal] at hred
  have hbi : b i = b' i := by
    simpa [liftVal, reduce_natCast_val, sub_eq_zero] using (mul_eq_zero.mp hred).resolve_left ha
  exact funext fun j ↦ if hj : j = i then hj ▸ hbi else hoff j hj

/-- **Zeros modulo `p²` from zeros modulo `p`.** For every prime `p` and every variable `i`, the
zeros of `f` in `(ℤ ⧸ p²)ⁿ` number at most `pⁿ` times the common zeros of `f` and `∂ᵢf` in
`(ℤ ⧸ p)ⁿ`, plus `pⁿ⁻¹` times the zeros of `f` in `(ℤ ⧸ p)ⁿ`. -/
private theorem ncard_zmod_sq_points_le [Finite σ] (f : MvPolynomial σ ℤ) (i : σ) :
    {v : σ → ZMod (p ^ 2) | aeval v f = 0}.ncard ≤
      {a : σ → ZMod p | aeval a f = 0 ∧ aeval a (pderiv i f) = 0}.ncard * p ^ Nat.card σ +
        {a : σ → ZMod p | aeval a f = 0}.ncard * p ^ (Nat.card σ - 1) := by
  classical
  let T := {ab : (σ → ZMod p) × (σ → ZMod p) | aeval (liftPair ab) f = 0}
  let Y := {a : σ → ZMod p | aeval a f = 0 ∧ aeval a (pderiv i f) = 0}
  let Z := {a : σ → ZMod p | aeval a f = 0}
  let S := {ab : (σ → ZMod p) × (σ → ZMod p) | ab.1 ∈ Z ∧ aeval ab.1 (pderiv i f) ≠ 0 ∧ ab ∈ T}
  -- Every zero modulo `p²` is `a + p b` for a pair `(a, b) ∈ T`; then `a ∈ Y`, or `(a, b) ∈ S`.
  have hsurj : {v : σ → ZMod (p ^ 2) | aeval v f = 0} ⊆ liftPair '' T := fun v hv ↦ by
    obtain ⟨ab, rfl⟩ := surjective_liftPair v
    exact ⟨ab, hv, rfl⟩
  have hsplit : T ⊆ Y ×ˢ Set.univ ∪ S := fun ab hab ↦ by
    have hZ : aeval ab.1 f = 0 := by
      have h := congrArg (reduce p) (show aeval (liftPair ab) f = 0 from hab)
      rwa [comp_aeval_apply_int, reduce_comp_liftPair, map_zero] at h
    by_cases hi : aeval ab.1 (pderiv i f) = 0
    · exact Or.inl ⟨⟨hZ, hi⟩, Set.mem_univ _⟩
    · exact Or.inr ⟨hZ, hi, hab⟩
  -- On `S`, a pair is determined by `a` and the coordinates `bⱼ`, `j ≠ i`.
  have hS : S.ncard ≤ Z.ncard * p ^ (Nat.card σ - 1) := by
    refine (Set.ncard_le_ncard_of_injOn (fun ab ↦ (ab.1, fun j : {j // j ≠ i} ↦ ab.2 j)) (s := S)
      (t := Z ×ˢ Set.univ) (fun ab hab ↦ ⟨hab.1, trivial⟩) ?_).trans_eq ?_
    · rintro ⟨a, b⟩ ⟨-, ha, hb⟩ ⟨a', b'⟩ ⟨-, -, hb'⟩ hg
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl, hbb'⟩ := hg
      exact Prod.ext rfl (eq_of_aeval_liftPair_eq_zero ha hb hb' fun j hj ↦ congrFun hbb' ⟨j, hj⟩)
    · let := Fintype.ofFinite σ
      rw [Set.ncard_prod, ncard_univ_fun_zmod, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  calc {v : σ → ZMod (p ^ 2) | aeval v f = 0}.ncard ≤ (liftPair '' T).ncard :=
        Set.ncard_le_ncard hsurj (Set.toFinite _)
    _ ≤ T.ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ (Y ×ˢ Set.univ ∪ S).ncard := Set.ncard_le_ncard hsplit (Set.toFinite _)
    _ ≤ (Y ×ˢ Set.univ).ncard + S.ncard := Set.ncard_union_le _ _
    _ ≤ Y.ncard * p ^ Nat.card σ + Z.ncard * p ^ (Nat.card σ - 1) := by
        rw [Set.ncard_prod, ncard_univ_fun_zmod]
        exact Nat.add_le_add_left hS _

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
