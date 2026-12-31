/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.NumberTheory.AddCharacter.LSeries
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecificLimits.PowerSum
import TauCeti.FieldTheory.Finite.ArtinSchreier
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.Stepanov.ArtinSchreier
import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.NumberTheory.AddCharacter.LiftTrace

/-!
# Weil's bound for additive character sums

Let `F` be a finite field with `q` elements, `ψ` a nontrivial complex additive character of `F`
and `f ∈ F[X]` a polynomial whose degree `n` is nonzero in `F`, that is, positive and prime to the
characteristic. Weil's bound is

`‖∑_{x ∈ F} ψ(f(x))‖ ≤ (n - 1) √q`.

It comes with the bound on the reciprocal roots of the `L`-polynomial: the `L`-series of the
weight `g ↦ ψ(Tr_{F[X]/(g)}(f))` is `∏_{i < k} (1 - ω_i T)` with `k < n`, and every `ω_i` has
absolute value at most `√q`. Over a finite extension `E` of `F` the lifted sum
`∑_{x ∈ E} ψ(Tr_{E/F}(f(x)))` is `-∑_i ω_i ^ [E : F]`, so it is at most `(n - 1) √#E` in norm.

As a consequence, the Artin–Schreier curve `y ^ q - y = f(x)` over a finite extension `E` of `F`,
for `f ∈ E[X]` of degree `n` nonzero in `E`, has `N` points with
`|N - #E| ≤ (q - 1)(n - 1) √#E`. For `F` the prime field this is the curve `y ^ p - y = f(x)`.

## Main results

* `AddChar.exists_lSeries_traceWeight_eq_prod_norm_le`: the `L`-series of `ψ.traceWeight f` is
  `∏_{i < k} (1 - ω_i T)` with `k < n` and `‖ω_i‖ ≤ √q`.
* `AddChar.norm_sum_apply_trace_aeval_le`: the lifted sum over a finite extension `E` is at most
  `(n - 1) √#E` in norm.
* `AddChar.norm_sum_apply_eval_le`: Weil's bound `‖∑_x ψ(f(x))‖ ≤ (n - 1) √q`.
* `Polynomial.abs_card_filter_pow_card_sub_eq_eval_sub_le`: the point count of the Artin–Schreier
  curve `y ^ q - y = f(x)` over `E` differs from `#E` by at most `(q - 1)(n - 1) √#E`.

## Implementation notes

The proof is the elementary one, through Stepanov's method, parallel to the multiplicative case
in `TauCeti.NumberTheory.MulChar.WeilBound`. The `L`-series of `ψ.traceWeight f` is a polynomial
of degree less than `n` with constant coefficient `1`
(`AddChar.exists_degree_lt_coe_eq_lSeries_traceWeight_of_ne_one`), so it factors as
`∏_{i < k} (1 - ω_i T)`. Over an extension `E` of degree `m + 1`, the lifted sum is
`∑_{b ∈ F} ψ(b) (#{x : Tr_{E/F}(f(x)) = b} - q ^ m)` because `∑_b ψ(b) = 0`, and Stepanov's bound
for the trace fibers (`Polynomial.abs_card_filter_trace_eval_eq_sub_le`) makes it `O(√q ^ [E : F])`.
By the root-power identity `TauCeti.Polynomial.extensionSum_eq_neg_sum_pow` it is
`-∑_i ω_i ^ [E : F]`, and the power-sum lemma bounds every `ω_i` by `√q`
(`TauCeti.norm_le_sqrt_of_forall_extension`).

For the point count, the number of `y` with `y ^ q - y = c` is `∑_{t ∈ F} ψ(t Tr_{E/F}(c))`; the
term `t = 0` contributes `#E`, and each `t ≠ 0` contributes a sum of the nontrivial character
`x ↦ ψ(t Tr_{E/F}(x))` of `E`, bounded by Weil's bound over `E`.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Chapter 5, §5.4 and Chapter 6, §6.4.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter II.
-/

public section

open Finset Polynomial TauCeti.Polynomial
open scoped Polynomial

namespace AddChar

variable {F : Type*} [Field F] [Finite F]

/-- Over an extension `E` of degree `m + 1`, the lifted sum is at most a constant independent of
`E` times `√q ^ [E : F]`: the fibers of `x ↦ Tr_{E/F}(f(x))` have `q ^ m + O(√(q ^ m))` points. -/
private theorem norm_sum_apply_trace_aeval_le_mul (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {f : F[X]}
    (hcop : (Nat.card F).Coprime f.natDegree) (E : Type) [Field E] [Fintype E] [Algebra F E] :
    ‖∑ x : E, ψ (Algebra.trace F E (aeval x f))‖ ≤
      Nat.card F * (2 * (Nat.card F - 1) * (2 * Nat.card F * f.natDegree + f.natDegree + 1)) *
        √(Nat.card F) ^ Module.finrank F E := by
  classical
  let _ := Fintype.ofFinite F
  have : Module.Finite F E := .of_finite
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := F) (M := E)).ne'
  have hdeg : (f.map (algebraMap F E)).natDegree = f.natDegree := natDegree_map _
  have hq : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast Finite.one_lt_card.le
  -- Split the sum along the fibers of a function `g : E → F`.
  have hfib (g : E → F) : ∑ x, ψ (g x) = ∑ b, (#{x | g x = b} : ℂ) * ψ b := by
    rw [← sum_fiberwise univ g fun x ↦ ψ (g x)]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx ↦ congrArg ψ (mem_filter.1 hx).2
  -- Since `∑_b ψ(b) = 0`, each fiber may be replaced by its deviation from `q ^ m`.
  have hdev : ∑ x : E, ψ (Algebra.trace F E (aeval x f)) = ∑ b : F,
      (((#{x | Algebra.trace F E ((f.map (algebraMap F E)).eval x) = b} : ℝ) -
        (Nat.card F : ℝ) ^ m : ℝ) : ℂ) * ψ b := by
    simp_rw [← eval_map_algebraMap]
    rw [hfib fun x ↦ Algebra.trace F E ((f.map (algebraMap F E)).eval x)]
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_pow, sub_mul,
      sum_sub_distrib, ← mul_sum, sum_eq_zero_of_ne_one hψ, mul_zero, sub_zero]
  have h0 : 0 ≤ 2 * ((Nat.card F : ℝ) - 1) * (2 * Nat.card F * f.natDegree + f.natDegree + 1) :=
    mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hq)) (by positivity)
  rw [hdev]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun b _ ↦ ?_ : _ ≤ ∑ _b : F,
    2 * ((Nat.card F : ℝ) - 1) * (2 * Nat.card F * f.natDegree + f.natDegree + 1) *
      √((Nat.card F : ℝ) ^ m)).trans ?_)
  · rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, ← hdeg]
    exact Polynomial.abs_card_filter_trace_eval_eq_sub_le F _ b hm (by rwa [hdeg])
  · rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hm,
      Real.sqrt_pow (Nat.cast_nonneg _), pow_succ]
    have h1 : 1 ≤ √(Nat.card F : ℝ) := Real.one_le_sqrt.2 hq
    have hX : 0 ≤ (Nat.card F : ℝ) * (2 * ((Nat.card F : ℝ) - 1) *
        (2 * Nat.card F * f.natDegree + f.natDegree + 1)) * √(Nat.card F : ℝ) ^ m :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h0) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hX]

/-- **Weil's bound for the reciprocal roots.** For a nontrivial additive character `ψ` of a finite
field with `q` elements and `f` of degree `n` nonzero in `F`, the `L`-series of `ψ.traceWeight f`
is `∏_{i < k} (1 - ω_i T)` with `k < n`, and every reciprocal root satisfies `‖ω_i‖ ≤ √q`. -/
theorem exists_lSeries_traceWeight_eq_prod_norm_le (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {f : F[X]}
    (hf : (f.natDegree : F) ≠ 0) :
    ∃ (k : ℕ) (ω : Fin k → ℂ), k < f.natDegree ∧
      lSeries (ψ.traceWeight f) = ∏ i, (1 - PowerSeries.C (ω i) * PowerSeries.X) ∧
      ∀ i, ‖ω i‖ ≤ √(Nat.card F) := by
  obtain ⟨P, hP, hPL⟩ := exists_degree_lt_coe_eq_lSeries_traceWeight_of_ne_one hψ hf
  obtain ⟨k, ω, hk, hL⟩ :=
    exists_lSeries_eq_prod_of_degree_lt (isMonicMultiplicative_traceWeight ψ f) hP hPL
  refine ⟨k, ω, hk, hL, TauCeti.norm_le_sqrt_of_forall_extension
    (C := Nat.card F * (2 * (Nat.card F - 1) *
      (2 * Nat.card F * f.natDegree + f.natDegree + 1)))
    fun E _ _ _ ↦ ?_⟩
  rw [← norm_neg, ← extensionSum_eq_neg_sum_pow E (isMonicMultiplicative_traceWeight ψ f) ω hL,
    extensionSum_traceWeight]
  exact norm_sum_apply_trace_aeval_le_mul ψ hψ
    (TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero hf) E

/-- **Weil's bound over finite extensions.** For a nontrivial additive character `ψ` of a finite
field `F` and `f` of degree `n` nonzero in `F`, every finite extension `E` of `F` satisfies
`‖∑_{x ∈ E} ψ(Tr_{E/F}(f(x)))‖ ≤ (n - 1) √#E`. -/
theorem norm_sum_apply_trace_aeval_le (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {f : F[X]}
    (hf : (f.natDegree : F) ≠ 0) (E : Type*) [Field E] [Fintype E] [Algebra F E] :
    ‖∑ x : E, ψ (Algebra.trace F E (aeval x f))‖ ≤ ((f.natDegree : ℝ) - 1) * √(Nat.card E) := by
  obtain ⟨k, ω, hk, hL, hω⟩ := exists_lSeries_traceWeight_eq_prod_norm_le ψ hψ hf
  rw [← extensionSum_traceWeight]
  refine (norm_extensionSum_le E (isMonicMultiplicative_traceWeight ψ f) ω hL hω).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Fintype.card_fin, le_sub_iff_add_le]
  exact_mod_cast hk

omit [Finite F] in
/-- **Weil's bound for additive character sums.** Let `ψ` be a nontrivial complex additive
character of a finite field `F` with `q` elements and let `f ∈ F[X]` have degree `n` nonzero in
`F`, that is, positive and prime to the characteristic. Then `‖∑_{x ∈ F} ψ(f(x))‖ ≤ (n - 1) √q`. -/
theorem norm_sum_apply_eval_le [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {f : F[X]}
    (hf : (f.natDegree : F) ≠ 0) :
    ‖∑ x : F, ψ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * √(Nat.card F) := by
  simpa [Algebra.trace_self_apply] using norm_sum_apply_trace_aeval_le ψ hψ hf F

end AddChar

namespace Polynomial

open AddChar

/-- **Point count of an Artin–Schreier curve.** Let `E` be a finite extension of a finite field
`F` with `q` elements and let `f ∈ E[X]` have degree `n` nonzero in `E`. The number `N` of points
`(x, y) ∈ E²` with `y ^ q - y = f(x)` satisfies `|N - #E| ≤ (q - 1)(n - 1) √#E`. -/
theorem abs_card_filter_pow_card_sub_eq_eval_sub_le {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [DecidableEq E] [Algebra F E] {f : E[X]} (hf : (f.natDegree : E) ≠ 0) :
    |(#{z : E × E | z.2 ^ Fintype.card F - z.2 = f.eval z.1} : ℝ) - Nat.card E| ≤
      ((Fintype.card F : ℝ) - 1) * ((f.natDegree : ℝ) - 1) * √(Nat.card E) := by
  classical
  have : Module.Finite F E := .of_finite
  have hψ := TauCeti.FiniteField.stdAddChar_ne_one F
  set ψ := TauCeti.FiniteField.stdAddChar F
  -- Count the points fiber by fiber over `x`, and each fiber with the characters `ψ(t ·)`.
  have hN : (#{z : E × E | z.2 ^ Fintype.card F - z.2 = f.eval z.1} : ℂ) =
      ∑ x : E, ∑ t : F, ψ (t * Algebra.trace F E (f.eval x)) := by
    rw [card_filter, Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← TauCeti.FiniteField.natCard_pow_card_sub_eq_sum_addChar hψ, Nat.card_eq_fintype_card,
      Fintype.card_subtype, card_filter]
    -- The two sides differ only in the decidability instance of the condition.
    push_cast
    congr
  have key : (((#{z : E × E | z.2 ^ Fintype.card F - z.2 = f.eval z.1} : ℝ) - Nat.card E : ℝ) : ℂ) =
      ∑ t ∈ univ.erase (0 : F), ∑ x : E, (ψ.mulShift t).liftTrace E (f.eval x) := by
    push_cast
    rw [hN, sum_comm, ← add_sum_erase _ _ (mem_univ (0 : F))]
    simp [Nat.card_eq_fintype_card, ← Algebra.smul_def]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun t ht ↦ norm_sum_apply_eval_le _
    (by rw [Ne, liftTrace_eq_one_iff]; exact IsPrimitive.of_ne_one hψ (ne_of_mem_erase ht))
    hf).trans_eq ?_)
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
    Nat.cast_pred Fintype.card_pos, mul_assoc]

end Polynomial
