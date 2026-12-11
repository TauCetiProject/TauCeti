/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.NumberTheory.MulChar.LSeries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecificLimits.PowerSum
import TauCeti.FieldTheory.Finite.Stepanov.Kummer
import TauCeti.NumberTheory.MulChar.LiftNorm
import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.NumberTheory.MulChar.PolynomialPower
import TauCeti.NumberTheory.MulChar.Real
import TauCeti.RingTheory.Polynomial.Radical

/-!
# Weil's bound for multiplicative character sums

Let `F` be a finite field with `q` elements, `χ` a complex multiplicative character of `F` and
`f ∈ F[X]` a polynomial that is not a constant times an `orderOf χ`-th power. Let `m` be the
number of distinct roots of `f` in an algebraic closure of `F`, which is the degree of the radical
of `f`. Weil's bound is

`‖∑_{x ∈ F} χ(f(x))‖ ≤ (m - 1) √q`.

It comes with the bound on the reciprocal roots of the `L`-polynomial: the `L`-series of the
resultant character `g ↦ χ(Res(g, f))` is `∏_{i < k} (1 - ω_i T)` with `k < m`, and every
`ω_i` has absolute value at most `√q`. Over a finite extension `E` of `F` the lifted sum
`∑_{x ∈ E} χ(N_{E/F}(f(x)))` is `-∑_i ω_i ^ [E : F]`, so it is at most `(m - 1) √#E` in norm.
These sums are what character-sum arguments over finite fields reduce to, for instance the count
of points `x` at which the quadratic character of `x - a` takes prescribed values for every `a`
in a given finite set.

## Main results

* `MulChar.card_filter_pow_eq_eval_map_eq_add_sum`: for `d ∣ q - 1`, the number of points of
  `y ^ d = f(x)` over a finite extension `E` is `#E` plus the lifted sums of the nontrivial
  characters `ψ` with `ψ ^ d = 1`, with values in a separably closed field of characteristic
  zero.
* `MulChar.exists_lSeries_normWeight_eq_prod_norm_le`: the `L`-series of the resultant character
  is `∏_{i < k} (1 - ω_i T)` with `k < deg(rad f)` and `‖ω_i‖ ≤ √q`.
* `MulChar.norm_sum_apply_norm_aeval_le`: the lifted sum over a finite extension `E` is at most
  `(deg(rad f) - 1) √#E` in norm.
* `MulChar.norm_sum_apply_eval_le`: Weil's bound `‖∑_x χ(f(x))‖ ≤ (m - 1) √q`.

## Implementation notes

The proof is the elementary one, through Stepanov's method. Suppose first that `f` is not a
constant times an `e`-th power for any `e > 1` dividing an exponent `d ∣ q - 1`. Over the
extension `E` of degree `n` the point count of `y ^ d = f(x)` is `q ^ n` minus the `n`-th power
sum of the reciprocal roots of the `L`-polynomials of all nontrivial `ψ` with `ψ ^ d = 1`
(`MulChar.card_filter_pow_eq_eval_map_eq_add_sum` and the root-power identity
`TauCeti.Polynomial.extensionSum_eq_neg_sum_pow`). Stepanov's bound
`Polynomial.abs_card_filter_pow_eq_eval_map_sub_le` makes these power sums `O(√q ^ n)`, and the
power-sum lemma `TauCeti.norm_le_of_norm_sum_pow_le` bounds every reciprocal root by `√q`. A
general `f` is `c · g ^ r` with `g` of that kind for `χ ^ r`
(`MulChar.exists_apply_eval_eq_mul_pow_apply_eval`); the lifted sums of `(χ, f)` and `(χ ^ r, g)`
differ by the factor `χ(c) ^ n` of norm one, and the power-sum lemma transfers the bound.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Chapter 5, §5.4.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter II.
-/

public section

open Finset Polynomial TauCeti.Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace MulChar

variable {F : Type*} [Field F] [Finite F]

open Classical in
/-- If `f` is not a constant times an `orderOf χ`-th power, the `L`-series of the resultant
character is a product `∏_{i < k} (1 - ω_i T)` of `k < deg(rad f)` linear factors. -/
private theorem exists_lSeries_normWeight_eq_prod (χ : MulChar F ℂ) {f : F[X]}
    (hn : ¬ ∃ a : F, ∃ q : F[X], f = C a * q ^ orderOf χ) :
    ∃ (k : ℕ) (ω : Fin k → ℂ), k < (radical f).natDegree ∧
      lSeries (χ.normWeight f) = ∏ i, (1 - PowerSeries.C (ω i) * PowerSeries.X) := by
  obtain ⟨p, hp, hpL⟩ := exists_degree_lt_coe_eq_lSeries_normWeight χ hn
  have h0 : p.coeff 0 = 1 := by
    have h := congrArg PowerSeries.constantCoeff hpL
    rwa [Polynomial.constantCoeff_coe,
      constantCoeff_lSeries_of_isMonicMultiplicative (isMonicMultiplicative_normWeight χ f)] at h
  have hp0 : p ≠ 0 := by rintro rfl; simp at h0
  let l := p.roots.toList
  refine ⟨l.length, fun i ↦ l[i.val]⁻¹, ?_, ?_⟩
  · rw [Multiset.length_toList]
    exact (card_roots' p).trans_lt ((natDegree_lt_iff_degree_lt hp0).2 hp)
  · dsimp only
    rw [← hpL, Fin.prod_univ_fun_getElem l fun α ↦ 1 - PowerSeries.C α⁻¹ * PowerSeries.X,
      Multiset.prod_map_toList]
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots_of_coeff_zero_eq_one h0]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp [Function.comp_def, Polynomial.coeToPowerSeries.ringHom_apply]

omit [Finite F] in
open Classical in
/-- **Counting the points of `y ^ d = f(x)` with characters.** Let `d ≠ 0` divide `q - 1`, and
let `K` be a separably closed field of characteristic zero, such as `ℂ`. Over every finite
extension `E` of `F`, the number of points of `y ^ d = f(x)` in `E²` is `#E` plus the sum, over
the nontrivial characters `ψ : MulChar F K` with `ψ ^ d = 1`, of the lifted sums
`∑_{x ∈ E} ψ(N_{E/F}(f(x)))`. -/
theorem card_filter_pow_eq_eval_map_eq_add_sum {K : Type*} [Field K] [IsSepClosed K]
    [CharZero K] [Fintype (MulChar F K)] {d : ℕ} (hd : d ≠ 0) (hdq : d ∣ Nat.card F - 1)
    (f : F[X]) (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra F E] :
    (#{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} : K) =
      Nat.card E + ∑ ψ : MulChar F K with ψ ^ d = 1 ∧ ψ ≠ 1,
        ∑ x : E, ψ (Algebra.norm F (aeval x f)) := by
  classical
  have : Module.Finite F E := .of_finite
  have : NeZero ((Monoid.exponent (Eˣ ⧸ (powMonoidHom d : Eˣ →* Eˣ).range) : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let _ : Fintype (MulChar E K) := Fintype.ofFinite _
  -- Count the points fiber by fiber over `x`, then expand each fiber in characters of `E`.
  have hfib : (#{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} : K) =
      ∑ x : E, (Nat.card {y : E // y ^ d = aeval x f} : K) := by
    rw [card_filter, Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, eval_map_algebraMap]
    -- The two sides differ only in the decidability instance of the condition.
    push_cast
    congr
  rw [hfib]
  simp_rw [TauCeti.card_pow_eq_eq_one_add_sum_filter_mulChar (F := E) (R := K) hd]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    sum_comm]
  congr 1
  -- The characters of `E` with `ψ ^ d = 1` are the norm lifts of those of `F`.
  rw [← filter_filter, ← filter_filter, sum_filter (p := fun ψ : MulChar E K ↦ ψ ≠ 1),
    sum_filter (p := fun ψ : MulChar F K ↦ ψ ≠ 1), ← sum_filter_liftNorm_of_dvd (E := E) hdq]
  refine sum_congr rfl fun ψ _ ↦ ?_
  simp only [ne_eq, liftNorm_eq_one_iff, liftNorm_apply]

open Classical in
/-- The bound `‖ω_i‖ ≤ √q` on the reciprocal roots of the `L`-polynomial, for every nontrivial
`χ` with `χ ^ d = 1`, when `d ∣ q - 1` and `f` is not a constant times an `e`-th power for any
`e > 1` dividing `d`. -/
private theorem exists_lSeries_normWeight_eq_prod_norm_le_of_forall_dvd {d : ℕ} (hd : d ≠ 0)
    (hdq : d ∣ Nat.card F - 1) {f : F[X]}
    (hf : ∀ e : ℕ, e ∣ d → 1 < e → ¬ ∃ b : F, ∃ h : F[X], f = C b * h ^ e)
    {χ : MulChar F ℂ} (hχd : χ ^ d = 1) (hχ : χ ≠ 1) :
    ∃ (k : ℕ) (ω : Fin k → ℂ), k < (radical f).natDegree ∧
      lSeries (χ.normWeight f) = ∏ i, (1 - PowerSeries.C (ω i) * PowerSeries.X) ∧
      ∀ i, ‖ω i‖ ≤ √(Nat.card F) := by
  classical
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  let S : Finset (MulChar F ℂ) := {ψ | ψ ^ d = 1 ∧ ψ ≠ 1}
  have hS (ψ : S) : ¬ ∃ a : F, ∃ q : F[X], f = C a * q ^ orderOf (ψ : MulChar F ℂ) := by
    obtain ⟨hψd, hψ⟩ := (mem_filter.1 ψ.property).2
    exact hf _ (orderOf_dvd_of_pow_eq_one hψd)
      (lt_of_le_of_ne (orderOf_pos _) (Ne.symm (mt orderOf_eq_one_iff.1 hψ)))
  choose k ω hk hL using fun ψ : S ↦ exists_lSeries_normWeight_eq_prod (ψ : MulChar F ℂ) (hS ψ)
  have hω (j : Σ ψ : S, Fin (k ψ)) : ‖ω j.1 j.2‖ ≤ √(Nat.card F) := by
    refine TauCeti.norm_le_of_norm_sum_pow_le (ω := fun j : (Σ ψ : S, Fin (k ψ)) ↦ ω j.1 j.2)
      (C := (5 * f.natDegree + 6) * d ^ 2) (Real.sqrt_nonneg _) (n₀ := 1) (fun n hn ↦ ?_) j
    -- Compare the point count over the degree-`n` extension with Stepanov's bound.
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
    have : NeZero n := ⟨by omega⟩
    let E := FiniteField.Extension F (ringChar F) n
    let _ : Fintype E := Fintype.ofFinite E
    have hcount := card_filter_pow_eq_eval_map_eq_add_sum (K := ℂ) hd hdq f E
    have hstep := Polynomial.abs_card_filter_pow_eq_eval_map_sub_le hd E
      fun b h ℓ hℓ hℓd hfb ↦ hf ℓ (hℓd.trans (Nat.gcd_dvd_right _ _)) hℓ ⟨b, h, hfb⟩
    have hroots : ∑ ψ ∈ S, ∑ x : E, ψ (Algebra.norm F (aeval x f)) =
        -∑ j : (Σ ψ : S, Fin (k ψ)), ω j.1 j.2 ^ n := by
      rw [Fintype.sum_sigma, ← sum_neg_distrib, ← sum_coe_sort S]
      refine sum_congr rfl fun ψ _ ↦ ?_
      rw [← extensionSum_normWeight, extensionSum_eq_neg_sum_pow E
        (isMonicMultiplicative_normWeight _ f) (ω ψ) (hL ψ), FiniteField.finrank_extension]
    have hE : Nat.card E = Nat.card F ^ n := FiniteField.natCard_extension F (ringChar F) n
    have key : ∑ j : (Σ ψ : S, Fin (k ψ)), ω j.1 j.2 ^ n =
        (((Nat.card E : ℝ) - #{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} : ℝ) :
          ℂ) := by
      push_cast
      rw [hcount]
      linear_combination hroots
    rw [key, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      ← Real.sqrt_pow (Nat.cast_nonneg _), ← Nat.cast_pow (Nat.card F) n, ← hE]
    exact hstep
  have hχS : χ ∈ S := mem_filter.2 ⟨mem_univ _, hχd, hχ⟩
  exact ⟨k ⟨χ, hχS⟩, ω ⟨χ, hχS⟩, hk _, hL ⟨χ, hχS⟩, fun i ↦ hω ⟨⟨χ, hχS⟩, i⟩⟩

open Classical in
/-- **Weil's bound for the reciprocal roots.** If `f` is not a constant times an `orderOf χ`-th
power, the `L`-series of the resultant character is `∏_{i < k} (1 - ω_i T)` with
`k < deg(rad f)`, and every reciprocal root satisfies `‖ω_i‖ ≤ √q`. -/
theorem exists_lSeries_normWeight_eq_prod_norm_le (χ : MulChar F ℂ) {f : F[X]}
    (hn : ¬ ∃ a : F, ∃ q : F[X], f = C a * q ^ orderOf χ) :
    ∃ (k : ℕ) (ω : Fin k → ℂ), k < (radical f).natDegree ∧
      lSeries (χ.normWeight f) = ∏ i, (1 - PowerSeries.C (ω i) * PowerSeries.X) ∧
      ∀ i, ‖ω i‖ ≤ √(Nat.card F) := by
  classical
  let _ := Fintype.ofFinite F
  -- Write `f = a · g ^ r` with `g` not a constant times an `e`-th power for any `e > 1`
  -- dividing the order of `χ ^ r`, and bound the reciprocal roots for `(χ ^ r, g)`.
  obtain ⟨r, a, g, hr, -, hord, -, ha, hfg, -, hprim, -⟩ :=
    χ.exists_apply_eval_eq_mul_pow_apply_eval (orderOf_pos χ) hn
  have hdq : orderOf (χ ^ r) ∣ Nat.card F - 1 := by
    rw [← Fintype.card_eq_nat_card]
    exact orderOf_dvd_of_pow_eq_one (pow_card_sub_one_eq_one _)
  obtain ⟨k', ω', -, hL', hω'⟩ := exists_lSeries_normWeight_eq_prod_norm_le_of_forall_dvd
    (by omega) hdq hprim (pow_orderOf_eq_one _) fun h ↦ by simp [h] at hord
  obtain ⟨k, ω, hk, hL⟩ := exists_lSeries_normWeight_eq_prod χ hn
  refine ⟨k, ω, hk, hL, TauCeti.norm_le_of_norm_sum_pow_le (C := k') (Real.sqrt_nonneg _)
    (n₀ := 1) fun n hn ↦ ?_⟩
  -- Over the degree-`n` extension the lifted sums of `f` and `g` differ by `χ(a) ^ n`.
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero n := ⟨by omega⟩
  let E := FiniteField.Extension F (ringChar F) n
  let _ : Fintype E := Fintype.ofFinite E
  have hfin := FiniteField.finrank_extension F (ringChar F) n
  have hsum : ∑ x : E, χ (Algebra.norm F (aeval x f)) =
      χ a ^ n * ∑ x : E, (χ ^ r) (Algebra.norm F (aeval x g)) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hfg, map_mul, aeval_C, map_pow, map_mul, Algebra.norm_algebraMap, hfin, map_pow, map_mul,
      map_pow, map_pow, pow_apply' _ hr.ne']
  have h := extensionSum_eq_neg_sum_pow E (isMonicMultiplicative_normWeight χ f) ω hL
  have h' := extensionSum_eq_neg_sum_pow E (isMonicMultiplicative_normWeight (χ ^ r) g) ω' hL'
  rw [extensionSum_normWeight, hfin, hsum] at h
  rw [extensionSum_normWeight, hfin] at h'
  have hχa : ‖χ a‖ = 1 := norm_apply_unit χ (Units.mk0 a ha)
  rw [← neg_neg (∑ i, ω i ^ n), ← h, h', norm_neg, norm_mul, norm_neg, norm_pow, hχa, one_pow,
    one_mul]
  exact (norm_sum_le_of_le univ (n := fun _ ↦ √(Nat.card F : ℝ) ^ n) fun i _ ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hω' i) n).trans_eq (by simp)

open Classical in
/-- **Weil's bound over finite extensions.** If `f` is not a constant times an `orderOf χ`-th
power, then for every finite extension `E` of `F` the lifted sum satisfies
`‖∑_{x ∈ E} χ(N_{E/F}(f(x)))‖ ≤ (deg(rad f) - 1) √#E`. -/
theorem norm_sum_apply_norm_aeval_le (χ : MulChar F ℂ) {f : F[X]}
    (hn : ¬ ∃ a : F, ∃ q : F[X], f = C a * q ^ orderOf χ) (E : Type*) [Field E] [Fintype E]
    [Algebra F E] :
    ‖∑ x : E, χ (Algebra.norm F (aeval x f))‖ ≤
      (((radical f).natDegree : ℝ) - 1) * √(Nat.card E) := by
  have : Module.Finite F E := .of_finite
  obtain ⟨k, ω, hk, hL, hω⟩ := exists_lSeries_normWeight_eq_prod_norm_le χ hn
  rw [← extensionSum_normWeight, extensionSum_eq_neg_sum_pow E
    (isMonicMultiplicative_normWeight χ f) ω hL, norm_neg, Module.natCard_eq_pow_finrank (K := F),
    Nat.cast_pow, Real.sqrt_pow (Nat.cast_nonneg _)]
  refine (norm_sum_le_of_le univ (n := fun _ ↦ √(Nat.card F : ℝ) ^ Module.finrank F E)
    fun i _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hω i) _).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [le_sub_iff_add_le]
  exact_mod_cast hk

omit [Finite F] in
open Classical in
/-- **Weil's bound for multiplicative character sums.** Let `χ` be a complex multiplicative
character of a finite field `F` with `q` elements, and let `f ∈ F[X]` not be a constant times an
`orderOf χ`-th power. If `f` has `m` distinct roots in an algebraic closure of `F`, then
`‖∑_{x ∈ F} χ(f(x))‖ ≤ (m - 1) √q`. The hypothesis forces `χ ≠ 1` (every polynomial is a
constant times a first power) and `f ≠ 0`. -/
theorem norm_sum_apply_eval_le [Fintype F] (χ : MulChar F ℂ) {f : F[X]}
    (hn : ¬ ∃ c : F, ∃ h : F[X], f = C c * h ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤
      (((f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card : ℝ) - 1) *
        √(Nat.card F) := by
  classical
  have h := norm_sum_apply_norm_aeval_le χ hn F
  rw [card_roots_toFinset_map_eq_natDegree_radical (IsAlgClosed.splits _)]
  simpa [Algebra.norm_self] using h

end MulChar
