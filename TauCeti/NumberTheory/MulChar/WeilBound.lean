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
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.GroupWithZero.Units.CardPowEq
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Algebra.Polynomial.Squarefree.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecificLimits.PowerSum
import TauCeti.FieldTheory.Finite.Stepanov.Kummer
import TauCeti.NumberTheory.MulChar.Cyclic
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

Let `d ≠ 0` and `d' = gcd(#E - 1, d)`. The curves `y ^ d = f(x)` and `y ^ d' = f(x)` have equally
many points over `E`. When `f` is not a constant times an `e`-th power for any `e > 1` dividing
`d'`, summing these bounds over the at most `d' - 1` nontrivial characters `ψ` of `E` with
`ψ ^ d' = 1` controls this number: it differs from `#E` by at most `(d' - 1)(m - 1) √#E`. The case
`d = 2` with `f` squarefree is the point count of a hyperelliptic curve.

## Main results

* `TauCeti.card_filter_pow_eq_eval_map_eq_add_sum_mulChar`: for `d ∣ q - 1`, the number of
  points of `y ^ d = f(x)` over a finite extension `E` is `#E` plus the lifted sums of the
  nontrivial characters `ψ` with `ψ ^ d = 1`, with values in a separably closed field of
  characteristic zero.
* `MulChar.exists_lSeries_normWeight_eq_prod_norm_le`: the `L`-series of the resultant character
  is `∏_{i < k} (1 - ω_i T)` with `k < deg(rad f)` and `‖ω_i‖ ≤ √q`.
* `MulChar.norm_sum_apply_norm_aeval_le`: the lifted sum over a finite extension `E` is at most
  `(deg(rad f) - 1) √#E` in norm.
* `MulChar.norm_sum_apply_eval_le`: Weil's bound `‖∑_x χ(f(x))‖ ≤ (m - 1) √q`.
* `TauCeti.abs_card_filter_pow_eq_eval_map_sub_le_mul_sqrt` and
  `TauCeti.abs_card_filter_pow_eq_eval_sub_le_mul_sqrt`: for `d ≠ 0`, `d' = gcd(#E - 1, d)` and
  `f` not a constant times an `e`-th power for any `e > 1` dividing `d'`, the number `N` of points
  of `y ^ d = f(x)` over a finite extension `E` of `F`, or over `F`, satisfies
  `|N - #E| ≤ (d' - 1)(m - 1) √#E`.
* `TauCeti.abs_card_filter_sq_eq_eval_sub_le_mul_sqrt`: for squarefree `f` of degree `m ≥ 1`, the
  number `N` of points of the hyperelliptic curve `y ^ 2 = f(x)` over `F` satisfies
  `|N - q| ≤ (m - 1) √q`.
* `MulChar.norm_sum_prod_apply_sub_le`: for nontrivial `χ` and nonempty `T`, the norm of
  `∑_x ∏_{a ∈ T} χ(x - a)` is at most `(#T - 1) √q`.
* `MulChar.norm_sum_prod_apply_sub_le_of_pow_card_eq_one`: if moreover `χ ^ #T = 1`, the norm is at
  most `(#T - 2) √q + 1`.

## Implementation notes

The proof is the elementary one, through Stepanov's method. Suppose first that `f` is not a
constant times an `e`-th power for any `e > 1` dividing an exponent `d ∣ q - 1`. Over the
extension `E` of degree `n` the point count of `y ^ d = f(x)` is `q ^ n` minus the `n`-th power
sum of the reciprocal roots of the `L`-polynomials of all nontrivial `ψ` with `ψ ^ d = 1`
(`TauCeti.card_filter_pow_eq_eval_map_eq_add_sum_mulChar` and the root-power identity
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

/-- If every `ω_i` has norm at most `B`, the `n`-th power sum of the `k` numbers `ω_i` has norm
at most `k B ^ n`. -/
private theorem norm_sum_pow_le {k n : ℕ} {ω : Fin k → ℂ} {B : ℝ} (hω : ∀ i, ‖ω i‖ ≤ B) :
    ‖∑ i, ω i ^ n‖ ≤ k * B ^ n :=
  (norm_sum_le_of_le univ (n := fun _ ↦ B ^ n) fun i _ ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hω i) n).trans_eq (by simp)

/-- If the `[E : F]`-th power sum of the `ω_i` is at most `C √q ^ [E : F]` in norm for every
finite extension `E : Type` of `F`, then every `ω_i` has norm at most `√q`. The extensions of degree
`n ≥ 1` supply the power sums required by `TauCeti.norm_le_of_norm_sum_pow_le`. -/
private theorem norm_le_sqrt_of_forall_extension {ι : Type*} [Fintype ι] {ω : ι → ℂ} {C : ℝ}
    (h : ∀ (E : Type) [Field E] [Fintype E] [Algebra F E],
      ‖∑ i, ω i ^ Module.finrank F E‖ ≤ C * √(Nat.card F) ^ Module.finrank F E) (i : ι) :
    ‖ω i‖ ≤ √(Nat.card F) := by
  refine TauCeti.norm_le_of_norm_sum_pow_le (C := C) (Real.sqrt_nonneg _) (n₀ := 1)
    (fun n hn ↦ ?_) i
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero n := ⟨by omega⟩
  let _ : Fintype (FiniteField.Extension F (ringChar F) n) := Fintype.ofFinite _
  simpa only [FiniteField.finrank_extension] using h (FiniteField.Extension F (ringChar F) n)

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
theorem _root_.TauCeti.card_filter_pow_eq_eval_map_eq_add_sum_mulChar {K : Type*} [Field K]
    [IsSepClosed K] [CharZero K] [Fintype (MulChar F K)] {d : ℕ} (hd : d ≠ 0)
    (hdq : d ∣ Nat.card F - 1) (f : F[X]) (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] :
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
  -- Compare the point count over each finite extension `E` with Stepanov's bound.
  have hbound (E : Type) [Field E] [Fintype E] [Algebra F E] :
      ‖∑ j : (Σ ψ : S, Fin (k ψ)), ω j.1 j.2 ^ Module.finrank F E‖ ≤
        (5 * f.natDegree + 6) * d ^ 2 * √(Nat.card F) ^ Module.finrank F E := by
    classical
    have : Module.Finite F E := .of_finite
    have hcount := TauCeti.card_filter_pow_eq_eval_map_eq_add_sum_mulChar (K := ℂ) hd hdq f E
    have hstep := Polynomial.abs_card_filter_pow_eq_eval_map_sub_le hd E
      fun b h ℓ hℓ hℓd hfb ↦ hf ℓ (hℓd.trans (Nat.gcd_dvd_right _ _)) hℓ ⟨b, h, hfb⟩
    have hroots : ∑ ψ ∈ S, ∑ x : E, ψ (Algebra.norm F (aeval x f)) =
        -∑ j : (Σ ψ : S, Fin (k ψ)), ω j.1 j.2 ^ Module.finrank F E := by
      rw [Fintype.sum_sigma, ← sum_neg_distrib, ← sum_coe_sort S]
      refine sum_congr rfl fun ψ _ ↦ ?_
      rw [← extensionSum_normWeight,
        extensionSum_eq_neg_sum_pow E (isMonicMultiplicative_normWeight _ f) (ω ψ) (hL ψ)]
    have key : ∑ j : (Σ ψ : S, Fin (k ψ)), ω j.1 j.2 ^ Module.finrank F E =
        (((Nat.card E : ℝ) - #{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} : ℝ) :
          ℂ) := by
      push_cast
      rw [hcount]
      linear_combination hroots
    have hE : √(Nat.card E : ℝ) = √(Nat.card F) ^ Module.finrank F E := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.cast_pow, Real.sqrt_pow (Nat.cast_nonneg _)]
    rw [key, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← hE]
    exact hstep
  have hω := norm_le_sqrt_of_forall_extension hbound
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
  refine ⟨k, ω, hk, hL, norm_le_sqrt_of_forall_extension (C := k') fun E ↦ ?_⟩
  intro _ _ _
  -- Over `E` the lifted sums of `f` and `g` differ by the factor `χ(a) ^ [E : F]`.
  have hsum : ∑ x : E, χ (Algebra.norm F (aeval x f)) =
      χ a ^ Module.finrank F E * ∑ x : E, (χ ^ r) (Algebra.norm F (aeval x g)) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hfg, pow_apply' _ hr.ne']
    simp [Algebra.norm_algebraMap]
  have h := extensionSum_eq_neg_sum_pow E (isMonicMultiplicative_normWeight χ f) ω hL
  have h' := extensionSum_eq_neg_sum_pow E (isMonicMultiplicative_normWeight (χ ^ r) g) ω' hL'
  rw [extensionSum_normWeight, hsum] at h
  rw [extensionSum_normWeight] at h'
  have heq : ∑ i, ω i ^ Module.finrank F E =
      χ a ^ Module.finrank F E * ∑ i, ω' i ^ Module.finrank F E := by
    linear_combination h - χ a ^ Module.finrank F E * h'
  have hχa : ‖χ a‖ = 1 := norm_apply_unit χ (Units.mk0 a ha)
  simpa [heq, hχa] using norm_sum_pow_le (n := Module.finrank F E) hω'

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
  refine (norm_sum_pow_le hω).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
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
  rw [card_roots_toFinset_map_eq_natDegree_radical f F (AlgebraicClosure F) (IsAlgClosed.splits _)]
  simpa [Algebra.norm_self] using h

/-- **Weil's bound for products of shifted characters.** Over a finite field of size `q`,
a nontrivial multiplicative character `χ` and a nonempty set `T` of distinct shifts give
`‖∑_x ∏_{a ∈ T} χ(x - a)‖ ≤ (#T - 1) √q`. -/
theorem norm_sum_prod_apply_sub_le [Fintype F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    {T : Finset F} (hT : T.Nonempty) :
    ‖∑ x : F, ∏ a ∈ T, χ (x - a)‖ ≤ ((#T : ℝ) - 1) * √(Nat.card F) := by
  classical
  have hord : 1 < orderOf χ :=
    lt_of_le_of_ne (orderOf_pos χ) (Ne.symm (mt orderOf_eq_one_iff.1 hχ))
  let f : F[X] := ∏ a ∈ T, (X - C a)
  have hdeg : f.natDegree = #T := natDegree_finsetProd_X_sub_C_eq_card T id
  have hsq : Squarefree f :=
    (separable_prod_X_sub_C_iff' (f := id).mpr fun _ _ _ _ h ↦ h).squarefree
  have hweil := χ.norm_sum_apply_eval_le (f := f) fun ⟨c, h, hEq⟩ ↦
    hsq.ne_C_mul_pow (by rw [hdeg]; exact hT.card_pos) c h hord hEq
  have hsum : ∑ x : F, χ (f.eval x) = ∑ x : F, ∏ a ∈ T, χ (x - a) :=
    sum_congr rfl fun x _ ↦ by simp [f, eval_prod, map_prod]
  rw [hsum] at hweil
  refine hweil.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ 1) (Real.sqrt_nonneg _))
  exact_mod_cast (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans hdeg.le))

omit [Finite F] in
/-- For `a ∈ T` and `χ ^ #T = 1`, the substitution `x = a + 1/u` turns `∑_x ∏_{b ∈ T} χ(x - b)`
into `∑_u ∏_{b ∈ T, b ≠ a} χ(1 + (a - b) u) - 1`, the last term being the one at `u = 0`. -/
private theorem sum_prod_apply_sub_eq_sum_prod_erase_sub_one [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) {T : Finset F} (hχT : χ ^ #T = 1) {a : F} (ha : a ∈ T) :
    ∑ x : F, ∏ b ∈ T, χ (x - b) = ∑ u : F, ∏ b ∈ T.erase a, χ (1 + (a - b) * u) - 1 := by
  rw [← sum_erase (s := univ) (a := a) (prod_eq_zero ha (by simp)),
    ← add_sum_erase _ _ (mem_univ 0)]
  simp only [mul_zero, add_zero, map_one, prod_const_one, add_sub_cancel_left]
  refine sum_nbij' (fun x ↦ (x - a)⁻¹) (fun u ↦ u⁻¹ + a) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa [sub_eq_zero] using hx
  · intro u hu
    simpa using hu
  · intro x _
    simp
  · intro u _
    simp
  · intro x hx
    have hx' : x - a ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hx).1
    -- every factor is `χ (x - a)` times its transform, and `χ (x - a) ^ #T = 1`
    have hfac (b : F) : χ (x - b) = χ (x - a) * χ (1 + (a - b) * (x - a)⁻¹) := by
      rw [← map_mul]
      congr 1
      field_simp
      ring
    rw [← mul_prod_erase T _ ha, prod_congr rfl fun b _ ↦ hfac b, prod_mul_distrib, prod_const,
      ← mul_assoc, ← pow_succ', card_erase_add_one ha, ← map_pow,
      apply_pow_eq_one_of_pow_eq_one hχT hx'.isUnit, one_mul]

omit [Finite F] in
/-- **Weil's bound for products of shifted characters, unramified at infinity.** Over a finite field
of size `q`, let `χ` be a nontrivial multiplicative character and `T` a nonempty set of distinct
shifts with `χ ^ #T = 1`, for instance `χ` quadratic and `#T` even. Then
`‖∑_x ∏_{a ∈ T} χ(x - a)‖ ≤ (#T - 2) √q + 1`, which improves the bound `(#T - 1) √q` of
`MulChar.norm_sum_prod_apply_sub_le`. -/
theorem norm_sum_prod_apply_sub_le_of_pow_card_eq_one [Fintype F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    {T : Finset F} (hT : T.Nonempty) (hχT : χ ^ #T = 1) :
    ‖∑ x : F, ∏ a ∈ T, χ (x - a)‖ ≤ ((#T : ℝ) - 2) * √(Nat.card F) + 1 := by
  classical
  obtain ⟨a, ha⟩ := hT
  have hcard := card_erase_add_one ha
  have hT' : (T.erase a).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    rw [h, card_empty] at hcard
    exact hχ (by simpa [← hcard] using hχT)
  have hinj : Set.InjOn (fun b ↦ (b - a)⁻¹) (T.erase a) := fun b _ c _ h ↦ by simpa using h
  -- the transformed product is a constant times a product over the `#T - 1` shifts `1 / (b - a)`
  have hprod (u : F) : ∏ b ∈ T.erase a, χ (1 + (a - b) * u) =
      χ (∏ b ∈ T.erase a, (a - b)) * ∏ t ∈ (T.erase a).image fun b ↦ (b - a)⁻¹, χ (u - t) := by
    rw [prod_image hinj, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun b hb ↦ ?_
    have hb' : b - a ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hb).1
    rw [← map_mul]
    congr 1
    field_simp
    ring
  have hweil := χ.norm_sum_prod_apply_sub_le hχ (hT'.image fun b ↦ (b - a)⁻¹)
  rw [card_image_of_injOn hinj] at hweil
  rw [sum_prod_apply_sub_eq_sum_prod_erase_sub_one χ hχT ha]
  simp_rw [hprod, ← mul_sum]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_one, ← hcard]
  refine add_le_add ?_ le_rfl
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_apply_le_one _)).trans (hweil.trans_eq ?_)
  push_cast
  ring

omit [Finite F] in
open Classical in
/-- The point count of `y ^ d = f(x)` over a finite extension `E` of `F` when `d ∣ q - 1`: the
characters of `F` of order dividing `d` give `|N - #E| ≤ (d - 1)(deg(rad f) - 1) √#E`. -/
private theorem abs_card_filter_pow_eq_eval_map_sub_le_mul_sqrt_of_dvd {d : ℕ}
    (hdq : d ∣ Nat.card F - 1) {f : F[X]}
    (hf : ∀ e : ℕ, e ∣ d → 1 < e → ¬ ∃ b : F, ∃ h : F[X], f = C b * h ^ e)
    (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra F E] :
    |(#{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} : ℝ) - Nat.card E| ≤
      ((d : ℝ) - 1) * (((radical f).natDegree : ℝ) - 1) * √(Nat.card E) := by
  classical
  have : Finite F := .of_injective _ (algebraMap F E).injective
  have hd : d ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := F)
    rw [zero_dvd_iff] at hdq
    omega
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  let S : Finset (MulChar F ℂ) := {ψ | ψ ^ d = 1 ∧ ψ ≠ 1}
  -- The deviation `N - #E` is the sum of the lifted sums of the characters in `S`.
  have key : (((#{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} : ℝ) -
      Nat.card E : ℝ) : ℂ) = ∑ ψ ∈ S, ∑ x : E, ψ (Algebra.norm F (aeval x f)) := by
    push_cast
    rw [TauCeti.card_filter_pow_eq_eval_map_eq_add_sum_mulChar (K := ℂ) hd hdq f E]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
  obtain rfl | hd1 := eq_or_ne d 1
  · -- For `d = 1` no nontrivial character satisfies `ψ ^ d = 1`.
    have hS : S = ∅ := by
      ext ψ
      simp [S, pow_one, and_not_self]
    simp [hS]
  -- For `d > 1`, `f` is not constant, so the bound `(m - 1) √#E` of each lifted sum is
  -- nonnegative and there are at most `d - 1` of them.
  have hm : 1 ≤ (radical f).natDegree := by
    by_contra! hm
    have hf0 := natDegree_radical_eq_zero_iff.1 (Nat.lt_one_iff.1 hm)
    exact hf d dvd_rfl (by omega)
      ⟨f.coeff 0, 1, by rw [one_pow, mul_one, ← eq_C_of_natDegree_eq_zero hf0]⟩
  have hS (ψ : MulChar F ℂ) (hψ : ψ ∈ S) :
      ‖∑ x : E, ψ (Algebra.norm F (aeval x f))‖ ≤
        (((radical f).natDegree : ℝ) - 1) * √(Nat.card E) := by
    obtain ⟨hψd, hψ⟩ := (mem_filter.1 hψ).2
    exact norm_sum_apply_norm_aeval_le ψ (hf _ (orderOf_dvd_of_pow_eq_one hψd)
      (lt_of_le_of_ne (orderOf_pos _) (Ne.symm (mt orderOf_eq_one_iff.1 hψ)))) E
  have hcard : (#S : ℝ) ≤ d - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd)]
    exact_mod_cast card_filter_pow_eq_one_and_ne_one_le (M := F) (R := ℂ) hd
  have hnonneg : 0 ≤ (((radical f).natDegree : ℝ) - 1) * √(Nat.card E) :=
    mul_nonneg (by rw [sub_nonneg]; exact_mod_cast hm) (Real.sqrt_nonneg _)
  calc ‖∑ ψ ∈ S, ∑ x : E, ψ (Algebra.norm F (aeval x f))‖
      ≤ ∑ ψ ∈ S, (((radical f).natDegree : ℝ) - 1) * √(Nat.card E) :=
        norm_sum_le_of_le S hS
    _ = #S * ((((radical f).natDegree : ℝ) - 1) * √(Nat.card E)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) - 1) * ((((radical f).natDegree : ℝ) - 1) * √(Nat.card E)) :=
        mul_le_mul_of_nonneg_right hcard hnonneg
    _ = ((d : ℝ) - 1) * (((radical f).natDegree : ℝ) - 1) * √(Nat.card E) := by ring

omit [Finite F] in
open Classical in
/-- **The point count of `y ^ d = f(x)` over finite extensions.** Let `d ≠ 0`, let `E` be a finite
extension of `F`, and write `d' = gcd(#E - 1, d)`. Let `f ∈ F[X]` not be a constant times an
`e`-th power for any `e > 1` dividing `d'`. The number `N` of points of `y ^ d = f(x)` in `E²`
satisfies `|N - #E| ≤ (d' - 1)(m - 1) √#E`, where `m = deg(rad f)` is the number of distinct roots
of `f` in an algebraic closure. If `d ∣ q - 1` then `d' = d`; if `d' = 1` the count is exactly
`#E`. -/
theorem _root_.TauCeti.abs_card_filter_pow_eq_eval_map_sub_le_mul_sqrt {d : ℕ} (hd : d ≠ 0)
    {f : F[X]} (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hf : ∀ e : ℕ, e ∣ (Nat.card E - 1).gcd d → 1 < e → ¬ ∃ b : F, ∃ h : F[X], f = C b * h ^ e) :
    |(#{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} : ℝ) - Nat.card E| ≤
      (((Nat.card E - 1).gcd d : ℝ) - 1) * (((radical f).natDegree : ℝ) - 1) *
        √(Nat.card E) := by
  have : Finite F := .of_injective _ (algebraMap F E).injective
  -- `y ^ d = a` and `y ^ d' = a` have equally many solutions in `E`.
  have hcount : #{z : E × E | z.2 ^ d = (f.map (algebraMap F E)).eval z.1} =
      #{z : E × E | z.2 ^ (Nat.card E - 1).gcd d = (f.map (algebraMap F E)).eval z.1} := by
    have h₁ := TauCeti.card_filter_pow_eq_eq_card_filter_zero_add_mul hd
      fun x ↦ (f.map (algebraMap F E)).eval x
    have h₂ := TauCeti.card_filter_pow_eq_eq_card_filter_zero_add_mul
      (Nat.gcd_pos_of_pos_right (Nat.card E - 1) (Nat.pos_of_ne_zero hd)).ne'
      fun x ↦ (f.map (algebraMap F E)).eval x
    rw [Nat.gcd_gcd_self_right_left] at h₂
    exact h₁.trans h₂.symm
  -- Both radicals have degree the number of distinct roots of `f` in an algebraic closure of `E`.
  have hrad : (radical (f.map (algebraMap F E))).natDegree = (radical f).natDegree := by
    rw [← card_roots_toFinset_map_eq_natDegree_radical _ E (AlgebraicClosure E)
        (IsAlgClosed.splits _),
      ← card_roots_toFinset_map_eq_natDegree_radical f F (AlgebraicClosure E)
        (IsAlgClosed.splits _), Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  -- Over `E` itself, `d' ∣ #E - 1`, and power decompositions descend from `E` to `F`.
  have h := abs_card_filter_pow_eq_eval_map_sub_le_mul_sqrt_of_dvd (Nat.gcd_dvd_left _ _)
    (f := f.map (algebraMap F E)) (fun e he he1 hfe ↦
      hf e he he1 ((TauCeti.Polynomial.exists_map_eq_C_mul_pow_iff E).1 hfe)) E
  rw [Algebra.algebraMap_self, Polynomial.map_id] at h
  rw [hcount, ← hrad]
  -- The two sides differ only in the decidability instance inside `radical`.
  convert h

omit [Finite F] in
open Classical in
/-- **The point count of `y ^ d = f(x)`.** Let `F` be a finite field with `q` elements, let
`d ≠ 0`, write `d' = gcd(q - 1, d)`, and let `f ∈ F[X]` not be a constant times an `e`-th power
for any `e > 1` dividing `d'`. If `f` has `m` distinct roots in an algebraic closure of `F`, the
number `N` of points of `y ^ d = f(x)` in `F²` satisfies `|N - q| ≤ (d' - 1)(m - 1) √q`. If
`d ∣ q - 1` then `d' = d`. -/
theorem _root_.TauCeti.abs_card_filter_pow_eq_eval_sub_le_mul_sqrt [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : d ≠ 0) {f : F[X]}
    (hf : ∀ e : ℕ, e ∣ (Nat.card F - 1).gcd d → 1 < e → ¬ ∃ b : F, ∃ h : F[X], f = C b * h ^ e) :
    |(#{z : F × F | z.2 ^ d = f.eval z.1} : ℝ) - Nat.card F| ≤
      (((Nat.card F - 1).gcd d : ℝ) - 1) *
        (((f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card : ℝ) - 1) *
        √(Nat.card F) := by
  have h := TauCeti.abs_card_filter_pow_eq_eval_map_sub_le_mul_sqrt hd F hf
  rw [card_roots_toFinset_map_eq_natDegree_radical f F (AlgebraicClosure F) (IsAlgClosed.splits _)]
  rw [Algebra.algebraMap_self, Polynomial.map_id] at h
  -- The two sides differ only in the decidability instance inside `radical`.
  convert h

omit [Finite F] in
/-- **The point count of a hyperelliptic curve.** Let `F` be a finite field with `q` elements and
let `f ∈ F[X]` be squarefree of degree `m ≥ 1`. The number `N` of points of `y ^ 2 = f(x)` in `F²`
satisfies `|N - q| ≤ (m - 1) √q`. No hypothesis on the characteristic is needed. In characteristic
two, `gcd(q - 1, 2) = 1`, so the general bound
`TauCeti.abs_card_filter_pow_eq_eval_sub_le_mul_sqrt` gives the exact count `N = q`. -/
theorem _root_.TauCeti.abs_card_filter_sq_eq_eval_sub_le_mul_sqrt [Fintype F] [DecidableEq F]
    {f : F[X]} (hf : Squarefree f) (hdeg : 0 < f.natDegree) :
    |(#{z : F × F | z.2 ^ 2 = f.eval z.1} : ℝ) - Nat.card F| ≤
      ((f.natDegree : ℝ) - 1) * √(Nat.card F) := by
  have h := TauCeti.abs_card_filter_pow_eq_eval_map_sub_le_mul_sqrt two_ne_zero F (f := f)
    fun _ _ he ⟨b, g, hfb⟩ ↦ hf.ne_C_mul_pow hdeg b g he hfb
  rw [Algebra.algebraMap_self, Polynomial.map_id] at h
  refine h.trans ?_
  have hm : (0 : ℝ) ≤ f.natDegree - 1 := by rw [sub_nonneg]; exact_mod_cast hdeg
  -- `gcd(q - 1, 2)` is `1` or `2`, and `deg(rad f) ≤ deg f`.
  rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right (Nat.card F - 1) 2) with hg | hg
  · rw [hg, Nat.cast_one, sub_self, zero_mul, zero_mul]
    exact mul_nonneg hm (Real.sqrt_nonneg _)
  · rw [hg, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
    gcongr
    -- `h` carries the classical decidability instance inside `radical`.
    convert natDegree_radical_le (a := f)

end MulChar
