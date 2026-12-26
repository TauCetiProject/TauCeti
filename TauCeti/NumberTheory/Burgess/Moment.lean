/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.NumberTheory.Burgess.DegenerateTuples
import TauCeti.NumberTheory.DirichletCharacter.IntervalSum
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.MulChar.Real
import TauCeti.NumberTheory.MulChar.WeilBound
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Burgess's moment bound for character sums

Let `F` be a finite field with `q` elements, `χ ≠ 1` a complex multiplicative character on `F`
of order `d`, `S` a finite set of elements of `F` and `r ≥ 1`. Burgess's moment bound is

`∑_x ‖∑_{s ∈ S} χ (x + s)‖ ^ (2r) ≤ (2r - 1)‼ |S|^r q + (2r - 1) |S|^(2r) √q`.

Since `conj (χ y) = χ y ^ (d - 1)`, expanding the `2r`-th power gives, for each pair `(b, c)` of
`r`-tuples in `S`, the complete sum `∑_x χ (f (x))` with
`f = ∏_i (X + b_i) (∏_i (X + c_i))^(d - 1)`.
The multiplicity of the root `-v` of `f` is `#{i | b_i = v} + (d - 1) #{i | c_i = v}`, so `f` is a
constant times a `d`-th power only if the pair is `d`-degenerate. Those pairs are bounded trivially
and number at most `(2r - 1)‼ |S|^r` (`TauCeti.card_burgessDegenerateTuples_le`); every other
pair is bounded by Weil's bound `MulChar.norm_sum_apply_eval_le`, as `f` has at most `2r` distinct
roots. For a Dirichlet character modulo a prime `p` and the shifts `1 ≤ b ≤ ⌊B⌋₊`, complete periods
of `χ` sum to zero, so only the `⌊B⌋₊ % p ≤ ⌊B⌋₊` distinct shifts `1 ≤ b ≤ ⌊B⌋₊ % p` remain.

## Main results

* `MulChar.norm_sum_apply_add_pow_eq`: the expansion of `‖∑_{s ∈ S} χ (x + s)‖ ^ (2r)`.
* `MulChar.sum_norm_sum_apply_add_pow_le_sum_norm`: the expanded moment bounded by the norms of
  the complete sums.
* `MulChar.norm_sum_apply_prod_add_mul_prod_add_pow_le`: Weil's bound for the polynomials `f`
  attached to non-degenerate pairs.
* `MulChar.sum_norm_sum_apply_add_pow_le`: Burgess's moment bound over a finite field for an
  arbitrary set `S` of shifts.
* `MulChar.sum_norm_sum_apply_add_sq`: the exact second moment
  `∑_x ‖∑_{s ∈ S} χ (x + s)‖² = |S| q - |S|²`.
* `DirichletCharacter.burgess_moment_bound`: the bound modulo a prime `p` for the shifts
  `1 ≤ b ≤ ⌊B⌋₊`, with `|S|` replaced by any real `B ≥ 0`.

## References

* D. A. Burgess, *On character sums and L-series*, Proc. London Math. Soc. (3) 12 (1962), 193–206.
* E. Treviño, *The least k-th power non-residue*, J. Number Theory 149 (2015), 201–224,
  Theorem 1.2 (the proof of the moment bound followed here).
* E. Treviño, *The Burgess inequality and the least k-th power non-residue*, Int. J. Number Theory
  11 (2015), 1653–1678, Theorem A (stated there under the additional hypothesis `r ≤ 9 B`).
* A. R. Booker, *Quadratic class numbers and character sums*, Math. Comp. 75 (2006), 1481–1492,
  displays (28)–(30), for quadratic characters.
-/

public section

open Finset Function Polynomial
open scoped Nat

universe u

namespace MulChar

section CommRing

variable {R : Type*} [CommRing R] [Finite Rˣ] {χ : MulChar R ℂ}

/-- Expanding `‖∑_{s ∈ S} χ (x + s)‖ ^ (2r)` over the pairs `(b, c)` of `r`-tuples in `S` gives
`∑_{(b, c)} χ (∏_i (x + b_i) (∏_i (x + c_i)) ^ (d - 1))`, where `d` is the order of the
nontrivial complex character `χ` on a commutative ring with finitely many units. -/
theorem norm_sum_apply_add_pow_eq (hχ : χ ≠ 1) (S : Finset R) (r : ℕ) (x : R) :
    ((‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ bc : (Fin r → S) × (Fin r → S),
        χ ((∏ i, (x + bc.1 i)) * (∏ i, (x + bc.2 i)) ^ (orderOf χ - 1)) := by
  -- `‖z‖ ^ (2r) = (z * conj z) ^ r = z ^ r * (conj z) ^ r`
  rw [← sum_coe_sort S, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj',
    mul_pow]
  -- expand both `r`-th powers over `r`-tuples and multiply the two sums out
  rw [← Complex.star_def, star_sum, Fintype.sum_pow, Fintype.sum_pow, sum_mul_sum,
    ← Fintype.sum_prod_type']
  simp [map_prod, prod_pow, star_apply_eq_pow_orderOf_sub_one hχ]

end CommRing

section Field

variable {F : Type u} [Field F] [Fintype F] {χ : MulChar F ℂ}

/-- **Weil's bound for Burgess's polynomials.** Let `χ` be a complex character of order `d` on a
finite field `F` with `q` elements. If some value occurs in the `r`-tuples `b` and `c` with counts
that differ modulo `d`, then `‖∑_x χ (∏_i (x + b_i) (∏_i (x + c_i)) ^ (d - 1))‖ ≤ (2r - 1) √q`. -/
theorem norm_sum_apply_prod_add_mul_prod_add_pow_le {r : ℕ} {b c : Fin r → F}
    (h : ∃ v, (occCount b v : ZMod (orderOf χ)) ≠ occCount c v) :
    ‖∑ x : F, χ ((∏ i, (x + b i)) * (∏ i, (x + c i)) ^ (orderOf χ - 1))‖ ≤
      (2 * r - 1) * √(Nat.card F) := by
  classical
  obtain ⟨v, hv⟩ := h
  have hd : 2 ≤ orderOf χ := by
    have h1 : orderOf χ ≠ 1 := fun h1 ↦ hv (by rw [h1] at *; exact Subsingleton.elim _ _)
    have := χ.orderOf_pos; omega
  -- every polynomial of the shape of `f` is monic, hence nonzero
  have hmon (K : Type u) [Field K] (a e : Fin r → K) :
      ((∏ i, (X - C (a i))) * (∏ i, (X - C (e i))) ^ (orderOf χ - 1)).Monic :=
    (monic_prod_X_sub_C _ _).mul ((monic_prod_X_sub_C _ _).pow _)
  set f : F[X] :=
    (∏ i, (X - C (-b i))) * (∏ i, (X - C (-c i))) ^ (orderOf χ - 1) with hf
  have hroots : ∀ (K : Type u) [Field K] (e : F →+* K), (f.map e).roots =
      univ.val.map (fun i ↦ e (-b i)) + (orderOf χ - 1) • univ.val.map (fun i ↦ e (-c i)) := by
    intro K _ e
    simp only [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod,
      Polynomial.map_sub, map_X, map_C]
    rw [roots_mul (hmon K _ _).ne_zero, roots_pow, roots_prod_X_sub_C_map,
      roots_prod_X_sub_C_map]
  have hweil := norm_sum_apply_eval_le χ (f := f) ?_
  · rw [hroots, Multiset.toFinset_add, Multiset.toFinset_nsmul _ _ (by omega)] at hweil
    simp only [hf, eval_mul, eval_pow, eval_prod, eval_sub, eval_X, eval_C, sub_neg_eq_add]
      at hweil
    refine hweil.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [sub_le_sub_iff_right, two_mul]
    exact_mod_cast (card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans_eq (by simp))
      ((Multiset.toFinset_card_le _).trans_eq (by simp)))
  rintro ⟨a, g, hfg⟩
  have hf0 : f ≠ 0 := (hmon F _ _).ne_zero
  have ha : a ≠ 0 := by rintro rfl; exact hf0 (by simpa using hfg)
  have hcount (e : Fin r → F) : (univ.val.map fun i ↦ -e i).count (-v) = occCount e v := by
    rw [occCount_eq_count_map_univ, ← Multiset.count_map_eq_count' (-·) _ neg_injective v,
      Multiset.map_map, comp_def]
  have hr0 := hroots _ (RingHom.id _)
  rw [Polynomial.map_id] at hr0
  have hc := congrArg (fun q : F[X] ↦ q.roots.count (-v)) hfg
  simp only [hr0, roots_C_mul _ ha, roots_pow, Multiset.count_add, Multiset.count_nsmul,
    RingHom.id_apply, hcount] at hc
  apply hv
  have hc' := congrArg (Nat.cast : ℕ → ZMod (orderOf χ)) hc
  push_cast [Nat.cast_sub (by omega : 1 ≤ orderOf χ), ZMod.natCast_self] at hc'
  linear_combination hc'

/-- Expanding the `2r`-th moment and applying the triangle inequality: for a complex character `χ`
of order `d` on a finite field, `∑_x ‖∑_{s ∈ S} χ (x + s)‖ ^ (2r)` is at most the sum, over the
pairs `(b, c)` of `r`-tuples in `S`, of `‖∑_x χ (∏_i (x + b_i) (∏_i (x + c_i)) ^ (d - 1))‖`. -/
theorem sum_norm_sum_apply_add_pow_le_sum_norm (S : Finset F) (r : ℕ) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r) ≤
      ∑ bc : (Fin r → S) × (Fin r → S),
        ‖∑ x : F, χ ((∏ i, (x + bc.1 i)) * (∏ i, (x + bc.2 i)) ^ (orderOf χ - 1))‖ := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · -- the trivial character takes real values `g y ∈ [0, 1]`, and the right side is
    -- `|S|^r ∑_x (∑_{s ∈ S} g (x + s)) ^ r`
    obtain ⟨g, hg0, hg1, hg⟩ : ∃ g : F → ℝ, (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ 1) ∧
        ∀ y, (1 : MulChar F ℂ) y = g y := by
      refine ⟨fun y ↦ ‖(1 : MulChar F ℂ) y‖, fun y ↦ norm_nonneg _,
        fun y ↦ norm_apply_le_one _ _, fun y ↦ ?_⟩
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · simp [one_apply (Ne.isUnit hy)]
    simp only [orderOf_one, Nat.sub_self, pow_zero, mul_one, map_prod]
    simp only [hg, ← Complex.ofReal_sum, ← Complex.ofReal_prod, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ hg0 _),
      Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hg0 _),
      Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, sum_comm, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← Fintype.sum_pow (fun s : S ↦ g (x + s)), sum_coe_sort S fun s ↦ g (x + s), two_mul,
      pow_add, Nat.cast_pow]
    have hz0 : 0 ≤ ∑ s ∈ S, g (x + s) := sum_nonneg fun _ _ ↦ hg0 _
    gcongr
    exact (sum_le_card_nsmul _ _ 1 fun _ _ ↦ hg1 _).trans_eq (by simp)
  have hexp : ((∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ bc : (Fin r → S) × (Fin r → S),
        ∑ x : F, χ ((∏ i, (x + bc.1 i)) * (∏ i, (x + bc.2 i)) ^ (orderOf χ - 1)) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_sum_apply_add_pow_eq hχ]
    exact sum_comm
  calc ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r)
      = ‖((∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := hexp ▸ norm_sum_le _ _

/-- **Burgess's moment bound** for an arbitrary set of shifts. For a nontrivial complex character
`χ` on a finite field `F` with `q` elements, a finite set `S ⊆ F` and `r ≥ 1`,
`∑_x ‖∑_{s ∈ S} χ (x + s)‖ ^ (2r) ≤ (2r - 1)‼ |S|^r q + (2r - 1) |S|^(2r) √q`. -/
theorem sum_norm_sum_apply_add_pow_le (hχ : χ ≠ 1) (S : Finset F) {r : ℕ} (hr : 1 ≤ r) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r) ≤
      (2 * r - 1)‼ * #S ^ r * Nat.card F + (2 * r - 1) * #S ^ (2 * r) * √(Nat.card F) := by
  classical
  let T (bc : (Fin r → S) × (Fin r → S)) : ℂ :=
    ∑ x : F, χ ((∏ i, (x + bc.1 i)) * (∏ i, (x + bc.2 i)) ^ (orderOf χ - 1))
  let D := TauCeti.burgessDegenerateTuples S r (orderOf χ)
  have hD (bc) (_ : bc ∈ D) : ‖T bc‖ ≤ Nat.card F := (norm_sum_le _ _).trans <|
    (sum_le_card_nsmul _ _ 1 fun _ _ ↦ χ.norm_apply_le_one _).trans_eq
      (by simp [Nat.card_eq_fintype_card])
  have hND (bc) (hbc : bc ∈ univ \ D) : ‖T bc‖ ≤ (2 * r - 1) * √(Nat.card F) := by
    have hocc (e : Fin r → S) (v : S) : occCount (fun i ↦ (e i : F)) v = occCount e v := by
      simp only [occCount_def, Subtype.val_inj]
    obtain ⟨v, hv⟩ := not_forall.mp (mt TauCeti.mem_burgessDegenerateTuples.2 (mem_sdiff.1 hbc).2)
    exact norm_sum_apply_prod_add_mul_prod_add_pow_le ⟨v, by rwa [hocc, hocc]⟩
  have hcD : (#D : ℝ) ≤ (2 * r - 1)‼ * #S ^ r := by
    exact_mod_cast (TauCeti.card_burgessDegenerateTuples_le (mt orderOf_eq_one_iff.mp hχ)).trans_eq
      (by rw [Fintype.card_coe])
  have hcND : (#(univ \ D) : ℝ) ≤ #S ^ (2 * r) := by
    exact_mod_cast (card_le_univ _).trans_eq (by simp [pow_mul', sq])
  have hr' : (0 : ℝ) ≤ 2 * r - 1 := by linarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)]
  calc ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r) ≤ ∑ bc, ‖T bc‖ :=
        sum_norm_sum_apply_add_pow_le_sum_norm S r
    _ = ∑ bc ∈ D, ‖T bc‖ + ∑ bc ∈ univ \ D, ‖T bc‖ := by
        rw [add_comm, sum_sdiff (subset_univ D)]
    _ ≤ #D * Nat.card F + #(univ \ D) * ((2 * r - 1) * √(Nat.card F)) := by
        gcongr
        · exact (sum_le_card_nsmul _ _ _ hD).trans_eq (nsmul_eq_mul _ _)
        · exact (sum_le_card_nsmul _ _ _ hND).trans_eq (nsmul_eq_mul _ _)
    _ ≤ (2 * r - 1)‼ * #S ^ r * Nat.card F + #S ^ (2 * r) * ((2 * r - 1) * √(Nat.card F)) := by
        gcongr
    _ = _ := by ring

/-- **The second moment of shifted character sums.** For a nontrivial complex character `χ` on a
finite field with `q` elements and a finite set `S` of shifts,
`∑_x ‖∑_{s ∈ S} χ (x + s)‖² = |S| q - |S|²`. -/
theorem sum_norm_sum_apply_add_sq (hχ : χ ≠ 1) (S : Finset F) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 2 = #S * Nat.card F - (#S : ℝ) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  have hx (x : F) : ((‖∑ s ∈ S, χ (x + s)‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ S, ∑ t ∈ S, χ (x + s) * χ⁻¹ (x + t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul_sum]
    simp [star_apply']
  have hite (s t : F) : (if s = t then (Fintype.card F : ℂ) - 1 else -1) =
      (if s = t then (Nat.card F : ℂ) else 0) - 1 := by
    split_ifs <;> simp [Nat.card_eq_fintype_card]
  rw [Complex.ofReal_sum]
  simp_rw [hx]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ), sum_apply_add_mul_inv_apply_add hχ, hite, sum_sub_distrib,
    sum_ite_eq, sum_const]
  simp [sq]

end Field

end MulChar

namespace DirichletCharacter

variable {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}

/-- **Burgess's moment bound** (Treviño 2015, Theorem A, without its hypothesis `r ≤ 9 B`). For a
nonprincipal character `χ` modulo a prime `p`, every integer `r ≥ 1` and every real `B ≥ 0`,
`∑_x ‖∑_{1 ≤ b ≤ ⌊B⌋₊} χ (x + b)‖ ^ (2r) ≤ (2r - 1)‼ B^r p + (2r - 1) B^(2r) √p`. -/
theorem burgess_moment_bound (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {B : ℝ} (hB : 0 ≤ B) :
    ∑ x : ZMod p, ‖∑ b ∈ Icc 1 ⌊B⌋₊, χ (x + b)‖ ^ (2 * r) ≤
      (2 * r - 1)‼ * B ^ r * p + (2 * r - 1) * B ^ (2 * r) * √p := by
  -- complete periods of `χ` sum to zero, so only `⌊B⌋₊ % p` distinct shifts remain
  set S := (range (⌊B⌋₊ % p)).image fun k : ℕ ↦ (k : ZMod p)
  have hsum (x : ZMod p) : ∑ b ∈ Icc 1 ⌊B⌋₊, χ (x + b) = ∑ s ∈ S, χ (x + 1 + s) := by
    rw [← sum_range_apply_add_eq_sum_image hχ, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [add_assoc, add_comm (1 : ZMod p)]
  -- the shift `x ↦ x + 1` permutes the outer sum
  have hshift : ∑ x : ZMod p, ‖∑ s ∈ S, χ (x + 1 + s)‖ ^ (2 * r) =
      ∑ x : ZMod p, ‖∑ s ∈ S, χ (x + s)‖ ^ (2 * r) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun y ↦ ‖∑ s ∈ S, χ (y + s)‖ ^ (2 * r)
  simp_rw [hsum, hshift]
  refine (MulChar.sum_norm_sum_apply_add_pow_le hχ _ hr).trans ?_
  rw [Nat.card_zmod]
  have hS : (#S : ℝ) ≤ B := (Nat.cast_le.2 (card_image_le.trans
    ((card_range _).le.trans (Nat.mod_le _ _)))).trans (Nat.floor_le hB)
  have hr' : (0 : ℝ) ≤ 2 * r - 1 := by linarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)]
  gcongr

end DirichletCharacter
