/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Baker-Campbell-Hausdorff word coefficients

For `k s : ℕ`, the truncated exponential `TauCeti.truncExp s x` and truncated logarithm
`TauCeti.truncLog s u` define the universal Baker-Campbell-Hausdorff word coefficient
`TauCeti.bchWordCoeff k s w` of a word `w : List (Fin k)` in
`log (exp X_0 * ... * exp X_{k - 1})` inside `FreeAlgebra ℚ (Fin k)`.

In `MonoidAlgebra ℚ (FreeMonoid (Fin k))`, the exponential product minus one is supported on
nonempty nondecreasing words with coefficient `∏ a, (w.count a)!⁻¹` when every multiplicity is at
most `s`. From this we prove cutoff independence (`s ≥ w.length`), the denominator bound
`w.length ! * lcm(1, ..., w.length) * bchWordCoeff k s w ∈ ℤ`, the `ℓ¹` sum bound
`∑ w : Fin n → Fin k, |bchWordCoeff k s (List.ofFn w)| ≤ 20 * (3 * k / 2) ^ n` (using
`e ^ (2 / 3) ≤ 263 / 135` at `ρ = 2 / (3 * k)`), and explicit values through word length three.

## Main definitions

* `TauCeti.truncExp`, `TauCeti.truncLog`: truncated exponential and `log (1 + u)` series.
* `TauCeti.bchWordCoeff`: the universal BCH word coefficient `β_k(w)` at cutoff `s`.

## Main results

* `TauCeti.bchWordCoeff_eq_length`, `TauCeti.bchWordCoeff_eq_of_le`: cutoff independence.
* `TauCeti.bchWordCoeff_den`, `TauCeti.bchWordCoeff_den_of_le`: universal denominator bounds.
* `TauCeti.sum_abs_bchWordCoeff_le`, `TauCeti.abs_bchWordCoeff_le`: `ℓ¹` and pointwise bounds.

## References

* J.-P. Serre, *Lie Algebras and Lie Groups*, Lecture Notes in Math. 1500, Springer (1992),
  Part I, Chapter IV.
* C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993), Chapter 3.
-/

public section

namespace TauCeti

open Finset

/-! ### Truncated exponential and logarithm -/

section TruncSeries

/-- The exponential series `∑ m ≤ s, x ^ m / m!` truncated at degree `s`. -/
noncomputable def truncExp {A : Type*} [Semiring A] [Algebra ℚ A] (s : ℕ) (x : A) : A :=
  ∑ m ∈ Finset.range (s + 1), ((m.factorial : ℚ)⁻¹) • x ^ m

/-- The series `log (1 + u) = ∑ 1 ≤ j ≤ s, ((-1) ^ (j + 1) / j) • u ^ j` truncated at degree `s`. -/
noncomputable def truncLog {A : Type*} [Ring A] [Algebra ℚ A] (s : ℕ) (u : A) : A :=
  ∑ j ∈ Finset.Icc 1 s, ((-1 : ℚ) ^ (j + 1) / j) • u ^ j

/-- Truncating the exponential series at degree zero gives `1`. -/
@[simp]
theorem truncExp_zero {A : Type*} [Semiring A] [Algebra ℚ A] (x : A) :
    truncExp 0 x = 1 := by simp [truncExp]

/-- The truncated exponential of zero is `1`. -/
@[simp]
theorem truncExp_apply_zero {A : Type*} [Semiring A] [Algebra ℚ A] (s : ℕ) :
    truncExp s (0 : A) = 1 := by simp [truncExp, Finset.sum_range_succ']

/-- `ℚ`-algebra homomorphisms preserve `truncExp`. -/
theorem map_truncExp {F A B : Type*} [Semiring A] [Algebra ℚ A] [Semiring B] [Algebra ℚ B]
    [FunLike F A B] [AlgHomClass F ℚ A B] (f : F) (s : ℕ) (x : A) :
    f (truncExp s x) = truncExp s (f x) := by simp [truncExp, map_sum, map_smul, map_pow]

/-- Truncating the logarithm series at degree zero gives `0`. -/
@[simp]
theorem truncLog_zero {A : Type*} [Ring A] [Algebra ℚ A] (u : A) :
    truncLog 0 u = 0 := by simp [truncLog]

/-- The truncated logarithm of zero is `0`. -/
@[simp]
theorem truncLog_apply_zero {A : Type*} [Ring A] [Algebra ℚ A] (s : ℕ) :
    truncLog s (0 : A) = 0 :=
  Finset.sum_eq_zero fun j hj => by
    simp [zero_pow (by rw [Finset.mem_Icc] at hj; omega : j ≠ 0)]

/-- `ℚ`-algebra homomorphisms preserve `truncLog`. -/
theorem map_truncLog {F A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    [FunLike F A B] [AlgHomClass F ℚ A B] (f : F) (s : ℕ) (u : A) :
    f (truncLog s u) = truncLog s (f u) := by simp [truncLog, map_sum, map_smul, map_pow]

end TruncSeries

/-! ### Universal BCH word coefficients -/

/-- The coefficient `β_k(w)` of the word `w` in `log (exp X_0 * ... * exp X_{k - 1})`, computed
with exponential and logarithm series truncated at degree `s`. -/
noncomputable def bchWordCoeff (k s : ℕ) (w : List (Fin k)) : ℚ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (truncLog s (((List.finRange k).map fun a => truncExp s (FreeAlgebra.ι ℚ a)).prod - 1))).coeff
    (FreeMonoid.ofList w)

/-- At truncation cutoff zero, every BCH word coefficient vanishes. -/
@[simp]
theorem bchWordCoeff_zero_cutoff (k : ℕ) (w : List (Fin k)) :
    bchWordCoeff k 0 w = 0 := by simp [bchWordCoeff]

/-! ### Monoid-algebra word multiplication and exponential-product expansion -/

section MonoidAlgebraExpansion

private lemma coeff_mul_ofList_single {α : Type*} (u v : FreeMonoid α) (a b : ℚ) (w : List α) :
    (MonoidAlgebra.single u a * MonoidAlgebra.single v b).coeff (FreeMonoid.ofList w) =
      ∑ i ∈ Finset.range (w.length + 1),
        (MonoidAlgebra.single u a).coeff (FreeMonoid.ofList (w.take i)) *
          (MonoidAlgebra.single v b).coeff (FreeMonoid.ofList (w.drop i)) := by
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
  by_cases huv : u * v = FreeMonoid.ofList w
  · have hcat : u.toList ++ v.toList = w := by
      simpa [FreeMonoid.ext_iff, FreeMonoid.toList_mul] using huv
    rw [huv, Finsupp.single_eq_same, Finset.sum_eq_single u.toList.length]
    · simp [← hcat]
    · intro i hi hne
      have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [MonoidAlgebra.coeff_single u a, Finsupp.single_eq_of_ne fun h => by
        have h' := congrArg (fun x => x.toList.length) h
        simp only [List.length_take, Nat.min_eq_left hi'] at h'; exact hne h', zero_mul]
    · exact fun h => (h (Finset.mem_range.mpr (by rw [← hcat, List.length_append]; omega))).elim
  · rw [Finsupp.single_eq_of_ne (Ne.symm huv)]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hu : u = FreeMonoid.ofList (w.take i)
    · by_cases hv : v = FreeMonoid.ofList (w.drop i)
      · exact (huv (by rw [hu, hv, ← FreeMonoid.ofList_append, List.take_append_drop])).elim
      · rw [MonoidAlgebra.coeff_single v b, Finsupp.single_eq_of_ne (Ne.symm hv), mul_zero]
    · rw [MonoidAlgebra.coeff_single u a, Finsupp.single_eq_of_ne (Ne.symm hu), zero_mul]

private lemma coeff_mul_ofList {α : Type*} (f g : MonoidAlgebra ℚ (FreeMonoid α)) (w : List α) :
    (f * g).coeff (FreeMonoid.ofList w) =
      ∑ i ∈ Finset.range (w.length + 1),
        f.coeff (FreeMonoid.ofList (w.take i)) * g.coeff (FreeMonoid.ofList (w.drop i)) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hf₁ hf₂ => simp [add_mul, hf₁, hf₂, Finset.sum_add_distrib]
  | single u a =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hg₁ hg₂ => simp [mul_add, hg₁, hg₂, Finset.sum_add_distrib]
    | single v b => exact coeff_mul_ofList_single u v a b w

private lemma coeff_pow_ofList_eq_zero_of_length_lt {α : Type*}
    {f : MonoidAlgebra ℚ (FreeMonoid α)} (h0 : f.coeff 1 = 0) :
    ∀ {j : ℕ} {w : List α}, w.length < j → (f ^ j).coeff (FreeMonoid.ofList w) = 0
  | 0, _, hw => by omega
  | j + 1, w, hw => by
    rw [pow_succ', coeff_mul_ofList]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.eq_zero_or_pos i with rfl | _
    · simp [h0]
    · rw [coeff_pow_ofList_eq_zero_of_length_lt h0 (by simp only [List.length_drop]; omega),
        mul_zero]

private lemma coeff_pow_ofList_congr {α : Type*} {f g : MonoidAlgebra ℚ (FreeMonoid α)} {n : ℕ}
    (hfg : ∀ v : List α, v.length ≤ n →
      f.coeff (FreeMonoid.ofList v) = g.coeff (FreeMonoid.ofList v)) :
    ∀ (j : ℕ) (w : List α), w.length ≤ n →
      (f ^ j).coeff (FreeMonoid.ofList w) = (g ^ j).coeff (FreeMonoid.ofList w)
  | 0, _, _ => rfl
  | j + 1, w, hw => by
    rw [pow_succ', pow_succ', coeff_mul_ofList, coeff_mul_ofList]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [hfg _ (by simp only [List.length_take]; omega),
        coeff_pow_ofList_congr hfg j _ (by simp only [List.length_drop]; omega)]

private lemma coeff_pow_ofList_nonneg {α : Type*} {f : MonoidAlgebra ℚ (FreeMonoid α)}
    (hf : ∀ v : List α, 0 ≤ f.coeff (FreeMonoid.ofList v)) :
    ∀ (j : ℕ) (w : List α), 0 ≤ (f ^ j).coeff (FreeMonoid.ofList w)
  | 0, w => by
    change 0 ≤ (MonoidAlgebra.single (1 : FreeMonoid α) (1 : ℚ)).coeff (FreeMonoid.ofList w)
    rw [MonoidAlgebra.coeff_single]
    rcases eq_or_ne (FreeMonoid.ofList w) 1 with hw | hw
    · rw [hw, Finsupp.single_eq_same]; norm_num
    · rw [Finsupp.single_eq_of_ne hw]
  | j + 1, w => by
    rw [pow_succ', coeff_mul_ofList]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (coeff_pow_ofList_nonneg hf j _)

private lemma truncExp_single_eq_sum {α : Type*} (s : ℕ) (a : α) :
    truncExp s (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ)) =
      ∑ m : Fin (s + 1), MonoidAlgebra.single
        (FreeMonoid.ofList (List.replicate m.val a)) ((m.val.factorial : ℚ)⁻¹) := by
  have hpow (m : ℕ) : (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ)) ^ m =
      MonoidAlgebra.single (FreeMonoid.ofList (List.replicate m a)) 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul,
        List.replicate_succ', FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]
  rw [truncExp, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [hpow, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma listExpProdMA_ofFn_eq_sum {α : Type*} (s : ℕ) :
    ∀ {n : ℕ} (f : Fin n → α),
      ((List.ofFn f).map fun a =>
          truncExp s (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ))).prod =
        ∑ m : Fin n → Fin (s + 1), MonoidAlgebra.single
          (FreeMonoid.ofList ((List.ofFn fun i => List.replicate (m i).val (f i)).flatten))
          (∏ i : Fin n, (((m i).val).factorial : ℚ)⁻¹)
  | 0, _ => by simp [MonoidAlgebra.one_def]
  | n + 1, f => by
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, truncExp_single_eq_sum,
      listExpProdMA_ofFn_eq_sum s (fun i => f i.succ), Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Fin (s + 1)) _ _ fun _ => ?_
    rw [MonoidAlgebra.single_mul_single, ← FreeMonoid.ofList_append]
    simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_comm]

private def monoWord {k : ℕ} (m : Fin k → ℕ) : List (Fin k) :=
  (List.ofFn fun a : Fin k => List.replicate (m a) a).flatten

private lemma count_monoWord {k : ℕ} (m : Fin k → ℕ) (a : Fin k) : (monoWord m).count a = m a := by
  rw [monoWord, List.count_flatten, List.map_ofFn, List.sum_ofFn,
    Finset.sum_eq_single a (fun _ _ hba => by simp [List.count_replicate, hba])
      (fun h => (h (Finset.mem_univ a)).elim)]; simp

private lemma pairwise_flatten_replicate {α : Type*} [LinearOrder α] (m : α → ℕ) :
    ∀ (l : List α), l.Pairwise (· < ·) →
      (l.map fun a => List.replicate (m a) a).flatten.Pairwise (· ≤ ·)
  | [], _ => by simp
  | _ :: _, hl => by
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.flatten_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      pairwise_flatten_replicate m _ hl.right, fun _ ha _ hb => ?_⟩
    obtain ⟨_, hu, hbu⟩ := List.mem_flatten.mp hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    rw [(List.mem_replicate.mp ha).right, (List.mem_replicate.mp hbu).right]
    exact (hl.left y hy).le

private lemma eq_monoWord_iff_pairwise {k : ℕ} (w : List (Fin k)) :
    w = monoWord (fun a => w.count a) ↔ w.Pairwise (· ≤ ·) := by
  have hlt : (List.finRange k).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro _ _ _ _ hij; simpa [Fin.lt_def] using hij
  have hpw (m : Fin k → ℕ) : (monoWord m).Pairwise (· ≤ ·) := by
    rw [monoWord, show (List.ofFn fun a : Fin k => List.replicate (m a) a) =
      (List.finRange k).map fun a => List.replicate (m a) a by
        rw [← List.ofFn_id, List.map_ofFn]; rfl]
    exact pairwise_flatten_replicate m (List.finRange k) hlt
  exact ⟨fun h => h ▸ hpw _, fun hw => (List.perm_iff_count.mpr fun a =>
    (count_monoWord (fun b => w.count b) a).symm).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) hw (hpw _)⟩

private noncomputable def expProdSubOneMA (k s : ℕ) : MonoidAlgebra ℚ (FreeMonoid (Fin k)) :=
  ((List.finRange k).map fun a =>
    truncExp s (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ))).prod - 1

private lemma bchWordCoeff_eq_monoidAlgebra (k s : ℕ) (w : List (Fin k)) :
    bchWordCoeff k s w =
      ∑ j ∈ Finset.Icc 1 s,
        ((-1 : ℚ) ^ (j + 1) / j) * (expProdSubOneMA k s ^ j).coeff (FreeMonoid.ofList w) := by
  have hprod : FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (((List.finRange k).map fun a => truncExp s (FreeAlgebra.ι ℚ a)).prod - 1) =
      expProdSubOneMA k s := by
    simp only [expProdSubOneMA, map_sub, map_one, map_list_prod, List.map_map]
    congr 2; refine List.map_congr_left fun a _ => ?_
    rw [Function.comp_apply, map_truncExp]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [bchWordCoeff, map_truncLog, hprod, truncLog]; simp

private lemma expProdMA_coeff (k s : ℕ) (w : List (Fin k)) :
    (((List.finRange k).map fun a =>
      truncExp s (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ))).prod).coeff
      (FreeMonoid.ofList w) =
      if w.Pairwise (· ≤ ·) ∧ ∀ a : Fin k, w.count a ≤ s then
        ∏ a : Fin k, ((w.count a).factorial : ℚ)⁻¹
      else 0 := by
  have hsum : (((List.finRange k).map fun a =>
      truncExp s (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ))).prod).coeff
      (FreeMonoid.ofList w) = ∑ m : Fin k → Fin (s + 1),
      (Finsupp.single (FreeMonoid.ofList (monoWord fun a => (m a).val))
        (∏ a : Fin k, (((m a).val).factorial : ℚ)⁻¹)) (FreeMonoid.ofList w) := by
    rw [← List.ofFn_id, listExpProdMA_ofFn_eq_sum]; simp [monoWord]
  rw [hsum]; split_ifs with hw
  · let m₀ : Fin k → Fin (s + 1) := fun a => ⟨w.count a, Nat.lt_succ_of_le (hw.right a)⟩
    rw [Finset.sum_eq_single m₀
      (fun m _ hne => Finsupp.single_eq_of_ne fun h => hne (funext fun a => Fin.ext <| by
        have h' : w = monoWord (fun b => (m b).val) := by simpa [FreeMonoid.ext_iff] using h
        rw [← count_monoWord (fun b => (m b).val) a, ← h']))
      (fun h => (h (Finset.mem_univ m₀)).elim),
      ((eq_monoWord_iff_pairwise w).mpr hw.left).symm, Finsupp.single_eq_same]
  · refine Finset.sum_eq_zero fun m _ => Finsupp.single_eq_of_ne fun h => hw ?_
    have h' : w = monoWord (fun b => (m b).val) := by simpa [FreeMonoid.ext_iff] using h
    have hc (a : Fin k) : w.count a = (m a).val := by rw [h', count_monoWord]
    exact ⟨(eq_monoWord_iff_pairwise w).mp (by simpa [hc] using h'),
      fun a => by rw [hc]; exact Nat.lt_succ_iff.mp (m a).isLt⟩

private lemma expProdSubOneMA_coeff (k s : ℕ) (w : List (Fin k)) :
    (expProdSubOneMA k s).coeff (FreeMonoid.ofList w) =
      if w ≠ [] ∧ w.Pairwise (· ≤ ·) ∧ ∀ a : Fin k, w.count a ≤ s then
        ∏ a : Fin k, ((w.count a).factorial : ℚ)⁻¹
      else 0 := by
  rw [expProdSubOneMA, MonoidAlgebra.coeff_sub, sub_apply, expProdMA_coeff]
  cases w with
  | nil => simp
  | cons a w' =>
    change _ - (MonoidAlgebra.single (1 : FreeMonoid (Fin k)) (1 : ℚ)).coeff _ = _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne fun h => by
      have h' := congrArg FreeMonoid.toList h; simp at h', sub_zero]; simp

private lemma expProdSubOneMA_coeff_one (k s : ℕ) : (expProdSubOneMA k s).coeff 1 = 0 := by
  simpa using expProdSubOneMA_coeff k s []

private lemma expProdSubOneMA_coeff_nonneg (k s : ℕ) (w : List (Fin k)) :
    0 ≤ (expProdSubOneMA k s).coeff (FreeMonoid.ofList w) := by
  rw [expProdSubOneMA_coeff]
  split_ifs <;> first | exact Finset.prod_nonneg fun _ _ => by positivity | rfl

private lemma expProdSubOneMA_coeff_of_length_le (k s : ℕ) {w : List (Fin k)} (hs : w.length ≤ s) :
    (expProdSubOneMA k s).coeff (FreeMonoid.ofList w) =
      if w ≠ [] ∧ w.Pairwise (· ≤ ·) then ∏ a : Fin k, ((w.count a).factorial : ℚ)⁻¹ else 0 := by
  rw [expProdSubOneMA_coeff]
  simp [show ∀ a : Fin k, w.count a ≤ s from fun _ => List.count_le_length.trans hs]

end MonoidAlgebraExpansion

/-! ### Cutoff independence and empty-word vanishing -/

/-- The empty word always has BCH coefficient zero. -/
@[simp]
theorem bchWordCoeff_nil (k s : ℕ) : bchWordCoeff k s [] = 0 := by
  rw [bchWordCoeff_eq_monoidAlgebra]
  exact Finset.sum_eq_zero fun _ hj => by
    rw [coeff_pow_ofList_eq_zero_of_length_lt (expProdSubOneMA_coeff_one k s)
      (Finset.mem_Icc.mp hj).left, mul_zero]

/-- For `w.length ≤ s`, `bchWordCoeff k s w` equals `bchWordCoeff k w.length w`. -/
theorem bchWordCoeff_eq_length (k s : ℕ) (w : List (Fin k)) (hs : w.length ≤ s) :
    bchWordCoeff k s w = bchWordCoeff k w.length w := by
  rw [bchWordCoeff_eq_monoidAlgebra, bchWordCoeff_eq_monoidAlgebra,
    ← Finset.sum_subset (Finset.Icc_subset_Icc_right hs)]
  · exact Finset.sum_congr rfl fun j _ => congrArg _ <|
      coeff_pow_ofList_congr (n := w.length) (fun v hv => by
        rw [expProdSubOneMA_coeff_of_length_le k s (hv.trans hs),
          expProdSubOneMA_coeff_of_length_le k w.length hv]) j w le_rfl
  · intro j hj hnot
    have hlt : w.length < j := by rw [Finset.mem_Icc] at hj hnot; omega
    rw [coeff_pow_ofList_eq_zero_of_length_lt (expProdSubOneMA_coeff_one k s) hlt, mul_zero]

/-- `bchWordCoeff k s w` does not depend on the truncation cutoff `s` once `w.length ≤ s`. -/
theorem bchWordCoeff_eq_of_le (k s₁ s₂ : ℕ) (w : List (Fin k)) (h₁ : w.length ≤ s₁)
    (h₂ : w.length ≤ s₂) : bchWordCoeff k s₁ w = bchWordCoeff k s₂ w := by
  rw [bchWordCoeff_eq_length k s₁ w h₁, bchWordCoeff_eq_length k s₂ w h₂]

/-! ### Universal denominators -/

section Denominators

private lemma sum_mem_int {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  choose z hz using hf
  refine ⟨∑ i ∈ s.attach, z i.val i.property, ?_⟩
  rw [← Finset.sum_attach s]; push_cast
  exact Finset.sum_congr rfl fun i _ => hz i.val i.property

private lemma sum_count_eq_length {k : ℕ} : ∀ w : List (Fin k), ∑ a : Fin k, w.count a = w.length
  | [] => by simp
  | _ :: w => by simp [List.count_cons, Finset.sum_add_distrib, sum_count_eq_length w]

private lemma factorial_mul_expProdSubOneMA_mem_int (k s : ℕ) (w : List (Fin k)) :
    ∃ z : ℤ, ((w.length.factorial : ℕ) : ℚ) * (expProdSubOneMA k s).coeff (FreeMonoid.ofList w) =
      z := by
  rw [expProdSubOneMA_coeff]; split_ifs
  · refine ⟨(Nat.multinomial Finset.univ (fun a : Fin k => w.count a) : ℤ), ?_⟩
    have hspecQ : (∏ a : Fin k, ((w.count a).factorial : ℚ)) *
        (Nat.multinomial Finset.univ (fun a : Fin k => w.count a) : ℚ) =
        (w.length.factorial : ℚ) := by
      have h := Nat.multinomial_spec Finset.univ (fun a : Fin k => w.count a)
      rw [sum_count_eq_length w] at h; exact_mod_cast h
    have hne : (∏ a : Fin k, ((w.count a).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.prod_inv_distrib, ← hspecQ, mul_assoc, mul_comm (Nat.multinomial _ _ : ℚ),
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]; simp
  · exact ⟨0, by simp⟩

private lemma factorial_mul_coeff_pow_mem_int {α : Type*} {f : MonoidAlgebra ℚ (FreeMonoid α)}
    (hf : ∀ v : List α, ∃ z : ℤ,
      ((v.length.factorial : ℕ) : ℚ) * f.coeff (FreeMonoid.ofList v) = z) :
    ∀ (j : ℕ) (w : List α),
      ∃ z : ℤ, ((w.length.factorial : ℕ) : ℚ) * (f ^ j).coeff (FreeMonoid.ofList w) = z
  | 0, w => by
    change ∃ z : ℤ, ((w.length.factorial : ℕ) : ℚ) *
      (MonoidAlgebra.single (1 : FreeMonoid α) (1 : ℚ)).coeff (FreeMonoid.ofList w) = z
    rw [MonoidAlgebra.coeff_single]
    rcases eq_or_ne (FreeMonoid.ofList w) 1 with hw | hw
    · rw [hw, Finsupp.single_eq_same]; exact ⟨(w.length.factorial : ℤ), by simp⟩
    · rw [Finsupp.single_eq_of_ne hw]; exact ⟨0, by simp⟩
  | j + 1, w => by
    rw [pow_succ', coeff_mul_ofList, Finset.mul_sum]
    refine sum_mem_int _ _ fun i hi => ?_
    have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨z₁, hz₁⟩ := hf (w.take i)
    obtain ⟨z₂, hz₂⟩ := factorial_mul_coeff_pow_mem_int hf j (w.drop i)
    rw [List.length_take, Nat.min_eq_left hi_le] at hz₁; rw [List.length_drop] at hz₂
    have hch : (w.length.factorial : ℚ) =
        (w.length.choose i : ℚ) * (i.factorial : ℚ) * ((w.length - i).factorial : ℚ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi_le).symm
    exact ⟨(w.length.choose i : ℤ) * z₁ * z₂, by rw [hch]; push_cast; rw [← hz₁, ← hz₂]; ring⟩

/-- **Universal BCH denominators**: for every `k`, `s`, and word `w : List (Fin k)`, the product
`w.length ! * lcm(1, ..., w.length) * bchWordCoeff k s w` is an integer. -/
theorem bchWordCoeff_den (k s : ℕ) (w : List (Fin k)) :
    ∃ z : ℤ, (((w.length).factorial * (Finset.Icc 1 w.length).lcm id : ℕ) : ℚ) *
      bchWordCoeff k s w = z := by
  rw [bchWordCoeff_eq_monoidAlgebra, Finset.mul_sum]
  refine sum_mem_int _ _ fun j hj => ?_
  by_cases hle : j ≤ w.length
  · obtain ⟨q, hq⟩ := Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).left, hle⟩)
    obtain ⟨z₁, hz₁⟩ := factorial_mul_coeff_pow_mem_int
      (factorial_mul_expProdSubOneMA_mem_int k s) j w
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hj; omega)
    exact ⟨(-1 : ℤ) ^ (j + 1) * (q : ℤ) * z₁, by
      push_cast; rw [show (((Finset.Icc 1 w.length).lcm id : ℕ) : ℚ) = (j : ℚ) * (q : ℚ) by
        exact_mod_cast hq, ← hz₁]; field_simp [hj0]⟩
  · exact ⟨0, by rw [coeff_pow_ofList_eq_zero_of_length_lt (expProdSubOneMA_coeff_one k s)
      (Nat.lt_of_not_ge hle)]; simp⟩

/-- Uniform denominator bound for all words of length at most `n`:
`n! * lcm(1, ..., n) * bchWordCoeff k s w ∈ ℤ` whenever `w.length ≤ n`. -/
theorem bchWordCoeff_den_of_le (k s n : ℕ) (w : List (Fin k)) (hw : w.length ≤ n) :
    ∃ z : ℤ, ((n.factorial * (Finset.Icc 1 n).lcm id : ℕ) : ℚ) * bchWordCoeff k s w = z := by
  obtain ⟨z, hz⟩ := bchWordCoeff_den k s w
  obtain ⟨q, hq⟩ := mul_dvd_mul (Nat.factorial_dvd_factorial hw)
    (Finset.lcm_dvd fun _ hj => Finset.dvd_lcm (Finset.Icc_subset_Icc_right hw hj))
  exact ⟨(q : ℤ) * z, by
    rw [show ((n.factorial * (Finset.Icc 1 n).lcm id : ℕ) : ℚ) =
      (((w.length).factorial * (Finset.Icc 1 w.length).lcm id : ℕ) : ℚ) * (q : ℚ) by
        exact_mod_cast hq, mul_comm _ (q : ℚ), mul_assoc, hz]; push_cast; ring⟩

end Denominators

/-! ### `ℓ¹` sum bound -/

section SizeBound

private noncomputable def toPoly (k : ℕ) :
    MonoidAlgebra ℚ (FreeMonoid (Fin k)) →ₐ[ℚ] Polynomial ℚ :=
  MonoidAlgebra.lift ℚ (Polynomial ℚ) (FreeMonoid (Fin k))
    (FreeMonoid.lift fun _ : Fin k => (Polynomial.X : Polynomial ℚ))

private lemma toPoly_single (k : ℕ) (v : List (Fin k)) (r : ℚ) :
    toPoly k (MonoidAlgebra.single (FreeMonoid.ofList v) r) = r • Polynomial.X ^ v.length := by
  rw [toPoly, MonoidAlgebra.lift_single, show FreeMonoid.lift
      (fun _ : Fin k => (Polynomial.X : Polynomial ℚ)) (FreeMonoid.ofList v) =
      Polynomial.X ^ v.length by
    induction v with
    | nil => simp
    | cons _ _ ih => rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, ih,
        List.length_cons, pow_succ'], Algebra.smul_def]

private lemma coeff_toPoly_eq_sum (k n : ℕ) (f : MonoidAlgebra ℚ (FreeMonoid (Fin k))) :
    (toPoly k f).coeff n = ∑ w : Fin n → Fin k, f.coeff (FreeMonoid.ofList (List.ofFn w)) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hf₁ hf₂ => simp [map_add, hf₁, hf₂, Finset.sum_add_distrib]
  | single v r =>
    obtain ⟨l, rfl⟩ := FreeMonoid.toListEquiv.symm.surjective v
    have hto : toPoly k (MonoidAlgebra.single (FreeMonoid.ofList l) r) =
        r • Polynomial.X ^ l.length := toPoly_single k l r
    rw [show FreeMonoid.toListEquiv.symm l = FreeMonoid.ofList l from rfl, hto,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hlen : l.length = n
    · subst hlen
      rw [ite_eq_left rfl, Finset.sum_eq_single (fun i : Fin l.length => l[i])
        (fun w _ hne => by
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne fun h => by
            have hl : List.ofFn w = l := by simpa [FreeMonoid.ext_iff] using h
            exact hne (List.ofFn_injective (hl.trans (List.ofFn_getElem (xs := l)).symm))])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp [MonoidAlgebra.coeff_single, List.ofFn_getElem]
    · rw [ite_eq_right (Ne.symm hlen)]
      exact (Finset.sum_eq_zero fun _ _ => by
        rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne fun h => by
          have hl := congrArg (fun u => u.toList.length) h; simp at hl; exact hlen hl.symm]).symm

private lemma toPoly_expProdSubOneMA (k s : ℕ) :
    toPoly k (expProdSubOneMA k s) = (truncExp s (Polynomial.X : Polynomial ℚ)) ^ k - 1 := by
  have h1 (a : Fin k) :
      toPoly k (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ)) = Polynomial.X := by
    simpa using toPoly_single k [a] 1
  simp [expProdSubOneMA, map_list_prod, List.map_map, Function.comp_def, map_truncExp, h1,
    List.map_const']

private lemma coeff_truncExp_X (s m : ℕ) :
    (truncExp s (Polynomial.X : Polynomial ℚ)).coeff m =
      if m ≤ s then ((m.factorial : ℚ)⁻¹) else 0 := by
  simp [truncExp, Polynomial.coeff_X_pow, Finset.sum_ite_eq]

private lemma coeff_pow_nonneg_of_coeff_nonneg {P : Polynomial ℚ} (hP : ∀ m, 0 ≤ P.coeff m) :
    ∀ (j m : ℕ), 0 ≤ (P ^ j).coeff m
  | 0, m => by rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
  | j + 1, m => by
    rw [pow_succ, Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (coeff_pow_nonneg_of_coeff_nonneg hP j p.fst)
      (hP p.snd)

private lemma coeff_truncExp_X_pow_le (k s m : ℕ) :
    ((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k).coeff m ≤
      (k : ℚ) ^ m / (m.factorial : ℚ) := by
  induction k generalizing m with
  | zero => rw [pow_zero, Polynomial.coeff_one]; cases m <;> simp
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k).coeff i *
        (truncExp s (Polynomial.X : Polynomial ℚ)).coeff j) m]
    refine (Finset.sum_le_sum (g := fun i =>
      ((k : ℚ) ^ i / (i.factorial : ℚ)) * (((m - i).factorial : ℚ)⁻¹)) fun i _ =>
      mul_le_mul (ih i) (by rw [coeff_truncExp_X]; split_ifs <;> first | exact le_rfl | positivity)
        (by rw [coeff_truncExp_X]; split_ifs <;> positivity) (by positivity)).trans_eq ?_
    rw [show ((k + 1 : ℕ) : ℚ) ^ m / (m.factorial : ℚ) =
        ((m.factorial : ℚ)⁻¹) * ∑ i ∈ Finset.range (m + 1),
          (k : ℚ) ^ i * (1 : ℚ) ^ (m - i) * (m.choose i : ℚ) by
      rw [← add_pow (k : ℚ) (1 : ℚ) m]; push_cast; ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hch : (m.factorial : ℚ) =
        (m.choose i : ℚ) * (i.factorial : ℚ) * ((m - i).factorial : ℚ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
    rw [one_pow, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; rw [hch]; ring

private lemma six_mul_four_pow_le_factorial : ∀ t : ℕ, 6 * 4 ^ t ≤ (t + 3).factorial
  | 0 => by decide
  | t + 1 => by
    rw [pow_succ, ← mul_assoc, Nat.add_right_comm, Nat.factorial_succ, Nat.mul_comm (t + 3 + 1)]
    exact (Nat.mul_le_mul_right 4 (six_mul_four_pow_le_factorial t)).trans
      (Nat.mul_le_mul_left _ (by omega))

private lemma sum_two_thirds_pow_div_factorial_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (2 / 3 : ℚ) ^ m / (m.factorial : ℚ) ≤ 263 / 135 := by
  match N with
  | 0 => norm_num
  | 1 | 2 => norm_num [Finset.sum_range_succ, Nat.factorial]
  | M + 3 =>
    rw [Nat.add_comm M 3, Finset.sum_range_add]
    have hhead : ∑ m ∈ Finset.range 3, (2 / 3 : ℚ) ^ m / (m.factorial : ℚ) = 17 / 9 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have htail : ∑ t ∈ Finset.range M, (2 / 3 : ℚ) ^ (3 + t) / ((3 + t).factorial : ℚ) ≤
        8 / 135 := by
      refine (Finset.sum_le_sum (g := fun t => (4 / 81 : ℚ) * (1 / 6 : ℚ) ^ t) fun t _ => ?_).trans
        <| by
        rw [← Finset.mul_sum, ← Nat.Ico_zero_eq_range]
        exact (mul_le_mul_of_nonneg_left
          (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)
      exact (div_le_div_of_nonneg_left (c := (6 * 4 ^ t : ℚ)) (by positivity) (by positivity)
        (by rw [Nat.add_comm 3 t]; exact_mod_cast six_mul_four_pow_le_factorial t)).trans_eq
        (by rw [pow_add, div_mul_eq_div_div_swap, mul_div_assoc, ← div_pow]; norm_num; ring)
    linarith

private lemma coeff_mul_pow_le_eval {P : Polynomial ℚ} (hP : ∀ m, 0 ≤ P.coeff m)
    {ρ : ℚ} (hρ : 0 ≤ ρ) (n : ℕ) : P.coeff n * ρ ^ n ≤ P.eval ρ := by
  rw [Polynomial.eval_eq_sum_range]
  by_cases hn : n ≤ P.natDegree
  · exact Finset.single_le_sum (fun m _ => mul_nonneg (hP m) (pow_nonneg hρ m))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hn), zero_mul]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (hP m) (pow_nonneg hρ m)

private lemma coeff_truncExp_X_pow_sub_one_nonneg (k s m : ℕ) :
    0 ≤ ((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k - 1).coeff m := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_one]; split_ifs with hm
  · subst hm; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_truncExp_X]; simp
  · rw [sub_zero]; exact coeff_pow_nonneg_of_coeff_nonneg
      (fun _ => by rw [coeff_truncExp_X]; split_ifs <;> positivity) k m

private lemma eval_sum_pow_le (k s : ℕ) (hk : 1 ≤ k) :
    let p : Polynomial ℚ := (truncExp s (Polynomial.X : Polynomial ℚ)) ^ k - 1
    (∑ j ∈ Finset.Icc 1 s, p ^ j).eval (2 / (3 * k) : ℚ) ≤ 20 := by
  intro p; let ρ : ℚ := 2 / (3 * k)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ0 : 0 ≤ ρ := by positivity
  have hp_nn : 0 ≤ p.eval ρ := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (coeff_truncExp_X_pow_sub_one_nonneg k s m) (pow_nonneg hρ0 m)
  have hp_le : p.eval ρ ≤ 128 / 135 := by
    have hexp : ((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k).eval ρ ≤ 263 / 135 := by
      rw [Polynomial.eval_eq_sum_range]
      refine (Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_right (coeff_truncExp_X_pow_le k s m) (pow_nonneg hρ0 m)).trans ?_
      rw [Finset.sum_congr rfl fun m _ => by
        rw [div_mul_eq_mul_div, ← mul_pow, show (k : ℚ) * ρ = 2 / 3 by
          dsimp only [ρ]; field_simp [hk0]]]
      exact sum_two_thirds_pow_div_factorial_le _
    change ((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k - 1).eval ρ ≤ 128 / 135
    rw [Polynomial.eval_sub, Polynomial.eval_one]; linarith
  change Polynomial.evalRingHom ρ (∑ j ∈ Finset.Icc 1 s, p ^ j) ≤ 20
  rw [map_sum, show Finset.Icc 1 s = Finset.Ico 1 (s + 1) by ext; simp]
  exact (Finset.sum_le_sum (g := fun j => (128 / 135 : ℚ) ^ j) fun j _ => by
    rw [map_pow]; exact pow_le_pow_left₀ hp_nn hp_le j).trans
    ((geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num))

private lemma sum_abs_bchWordCoeff_le_coeff_sum_pow (k s n : ℕ) :
    ∑ w : Fin n → Fin k, |bchWordCoeff k s (List.ofFn w)| ≤
      (∑ j ∈ Finset.Icc 1 s, ((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k - 1) ^ j).coeff n := by
  refine (Finset.sum_le_sum (g := fun w => ∑ j ∈ Finset.Icc 1 s,
    (expProdSubOneMA k s ^ j).coeff (FreeMonoid.ofList (List.ofFn w))) fun w _ => ?_).trans_eq ?_
  · rw [bchWordCoeff_eq_monoidAlgebra]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj1 : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hj).left
    have hnn : 0 ≤ (expProdSubOneMA k s ^ j).coeff (FreeMonoid.ofList (List.ofFn w)) :=
      coeff_pow_ofList_nonneg (expProdSubOneMA_coeff_nonneg k s) j _
    rw [abs_mul, div_eq_mul_inv, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ (j : ℚ)⁻¹), abs_of_nonneg hnn]
    have hinv : ((j : ℚ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hj1
    nlinarith
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => (coeff_toPoly_eq_sum k n _).symm]
    simp [map_pow, toPoly_expProdSubOneMA]

/-- **`ℓ¹` bound for universal BCH coefficients**: for all `k`, `s`, and `n`, the absolute values
of the coefficients of all words of length `n` sum to at most `20 * (3 * k / 2) ^ n`. -/
theorem sum_abs_bchWordCoeff_le (k s n : ℕ) :
    ∑ w : Fin n → Fin k, |bchWordCoeff k s (List.ofFn w)| ≤ 20 * (3 * k / 2 : ℚ) ^ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases n with
    | zero => simp
    | succ n => have : IsEmpty (Fin (n + 1) → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩; simp
  · let Q : Polynomial ℚ :=
      ∑ j ∈ Finset.Icc 1 s, ((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k - 1) ^ j
    let ρ : ℚ := 2 / (3 * k)
    have hρ_pos : 0 < ρ := by positivity
    have hQ_nn (m : ℕ) : 0 ≤ Q.coeff m := by
      rw [show Q.coeff m = ∑ j ∈ Finset.Icc 1 s,
        (((truncExp s (Polynomial.X : Polynomial ℚ)) ^ k - 1) ^ j).coeff m by simp [Q]]
      exact Finset.sum_nonneg fun j _ =>
        coeff_pow_nonneg_of_coeff_nonneg (coeff_truncExp_X_pow_sub_one_nonneg k s) j m
    have hmul : Q.coeff n * ρ ^ n ≤ 20 :=
      (coeff_mul_pow_le_eval hQ_nn hρ_pos.le n).trans (eval_sum_pow_le k s hk)
    refine (sum_abs_bchWordCoeff_le_coeff_sum_pow k s n).trans ?_
    rw [show Q.coeff n = (Q.coeff n * ρ ^ n) * ρ⁻¹ ^ n by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, mul_one]]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq
      (by dsimp only [ρ]; rw [inv_div])

/-- Pointwise bound for a single word `w`: `|bchWordCoeff k s w| ≤ 20 * (3 * k / 2) ^ w.length`. -/
theorem abs_bchWordCoeff_le (k s : ℕ) (w : List (Fin k)) :
    |bchWordCoeff k s w| ≤ 20 * (3 * k / 2 : ℚ) ^ w.length := by
  refine (?_ : |bchWordCoeff k s w| ≤ _).trans (sum_abs_bchWordCoeff_le k s w.length)
  simpa [List.ofFn_getElem] using Finset.single_le_sum
    (f := fun f : Fin w.length → Fin k => |bchWordCoeff k s (List.ofFn f)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (fun i : Fin w.length => w[i]))

end SizeBound

/-! ### Explicit low-degree values -/

section LowDegree

private lemma prod_inv_factorial_of_nodup {k : ℕ} {w : List (Fin k)} (hw : w.Nodup) :
    ∏ x : Fin k, ((w.count x).factorial : ℚ)⁻¹ = 1 :=
  Finset.prod_eq_one fun x _ => by
    rw [Nat.factorial_eq_one.mpr (List.nodup_iff_count_le_one.mp hw x)]; norm_num

private lemma prod_inv_factorial_count_single {k : ℕ} (w : List (Fin k)) (a : Fin k)
    (h : ∀ x : Fin k, x ≠ a → w.count x ≤ 1) :
    ∏ x : Fin k, ((w.count x).factorial : ℚ)⁻¹ = ((w.count a).factorial : ℚ)⁻¹ :=
  Finset.prod_eq_single a (fun x _ hxa => by rw [Nat.factorial_eq_one.mpr (h x hxa)]; norm_num)
    (fun hnot => (hnot (Finset.mem_univ a)).elim)

private lemma coeff_expProdSubOneMA_of_not_pairwise {k s : ℕ} {w : List (Fin k)}
    (h : ¬ w.Pairwise (· ≤ ·)) : (expProdSubOneMA k s).coeff (FreeMonoid.ofList w) = 0 := by
  rw [expProdSubOneMA_coeff]; simp [h]

private lemma coeff_expProdSubOneMA_singleton {k s : ℕ} (hs : 1 ≤ s) (a : Fin k) :
    (expProdSubOneMA k s).coeff (FreeMonoid.ofList [a]) = 1 := by
  rw [expProdSubOneMA_coeff_of_length_le k s (by simpa using hs), ite_eq_left (by simp)]
  exact prod_inv_factorial_of_nodup (by simp)

private lemma coeff_expProdSubOneMA_pair {k s : ℕ} (hs : 2 ≤ s) (a b : Fin k) :
    (expProdSubOneMA k s).coeff (FreeMonoid.ofList [a, b]) =
      if a < b then 1 else if a = b then 1 / 2 else 0 := by
  rw [expProdSubOneMA_coeff_of_length_le k s (by simpa using hs)]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [ite_eq_left (by simp [hab.le]), ite_eq_left hab]
    exact prod_inv_factorial_of_nodup (by simp [hab.ne])
  · rw [ite_eq_left (by simp), ite_eq_right (lt_irrefl a), ite_eq_left rfl,
      prod_inv_factorial_count_single [a, a] a (fun _ hxa => by simp [hxa.symm])]
    norm_num [List.count_cons, Nat.factorial]
  · rw [ite_eq_right (by simp [not_le.mpr hba]), ite_eq_right (not_lt.mpr hba.le),
      ite_eq_right hba.ne']

private lemma prod_inv_factorial_dup {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ∏ x : Fin k, ((([a, a, b] : List (Fin k)).count x).factorial : ℚ)⁻¹ = 1 / 2 := by
  rw [prod_inv_factorial_count_single [a, a, b] a (fun _ hxa => by
    simp only [List.count_cons, List.count_nil, beq_iff_eq, hxa.symm, ↓reduceIte, add_zero]
    split_ifs <;> omega)]
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, beq_iff_eq, hab.symm, ↓reduceIte]
  norm_num [Nat.factorial]

private lemma coeff_expProdSubOneMA_sq_pair {k s : ℕ} (hs : 1 ≤ s) (a b : Fin k) :
    (expProdSubOneMA k s ^ 2).coeff (FreeMonoid.ofList [a, b]) = 1 := by
  rw [sq, coeff_mul_ofList]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.take, List.drop, show (expProdSubOneMA k s).coeff (FreeMonoid.ofList []) = 0 from
      expProdSubOneMA_coeff_one k s, coeff_expProdSubOneMA_singleton hs]; norm_num

private lemma coeff_expProdSubOneMA_sq_triple {k s : ℕ} (hs : 2 ≤ s) (a b c : Fin k) :
    (expProdSubOneMA k s ^ 2).coeff (FreeMonoid.ofList [a, b, c]) =
      (expProdSubOneMA k s).coeff (FreeMonoid.ofList [a, b]) +
        (expProdSubOneMA k s).coeff (FreeMonoid.ofList [b, c]) := by
  rw [sq, coeff_mul_ofList]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.take, List.drop, show (expProdSubOneMA k s).coeff (FreeMonoid.ofList []) = 0 from
      expProdSubOneMA_coeff_one k s, coeff_expProdSubOneMA_singleton (by omega : 1 ≤ s)]; ring

private lemma coeff_expProdSubOneMA_cube_triple {k s : ℕ} (hs : 1 ≤ s) (a b c : Fin k) :
    (expProdSubOneMA k s ^ 3).coeff (FreeMonoid.ofList [a, b, c]) = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', coeff_mul_ofList]
  have h2 (u : List (Fin k)) (hu : u.length < 2) :
      (expProdSubOneMA k s ^ 2).coeff (FreeMonoid.ofList u) = 0 :=
    coeff_pow_ofList_eq_zero_of_length_lt (expProdSubOneMA_coeff_one k s) hu
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.take, List.drop, show (expProdSubOneMA k s).coeff (FreeMonoid.ofList []) = 0 from
      expProdSubOneMA_coeff_one k s, h2 [] (by simp), h2 [c] (by simp),
    coeff_expProdSubOneMA_singleton hs, coeff_expProdSubOneMA_sq_pair hs]; norm_num

private lemma bchWordCoeff_pair_formula {k s : ℕ} (hs : 2 ≤ s) (a b : Fin k) :
    bchWordCoeff k s [a, b] = (expProdSubOneMA k 2).coeff (FreeMonoid.ofList [a, b]) - 1 / 2 := by
  rw [bchWordCoeff_eq_length k s [a, b] (by simpa using hs), bchWordCoeff_eq_monoidAlgebra]
  simp only [List.length_cons, List.length_nil, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, pow_one, coeff_expProdSubOneMA_sq_pair (by omega : 1 ≤ 2)]; norm_num; ring

private lemma bchWordCoeff_triple_formula {k s : ℕ} (hs : 3 ≤ s) (a b c : Fin k) :
    bchWordCoeff k s [a, b, c] =
      (expProdSubOneMA k 3).coeff (FreeMonoid.ofList [a, b, c]) -
        ((expProdSubOneMA k 3).coeff (FreeMonoid.ofList [a, b]) +
          (expProdSubOneMA k 3).coeff (FreeMonoid.ofList [b, c])) / 2 + 1 / 3 := by
  rw [bchWordCoeff_eq_length k s [a, b, c] (by simpa using hs), bchWordCoeff_eq_monoidAlgebra]
  simp only [List.length_cons, List.length_nil, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one,
    coeff_expProdSubOneMA_sq_triple (by omega : 2 ≤ 3),
    coeff_expProdSubOneMA_cube_triple (by omega : 1 ≤ 3)]; norm_num; ring

/-- Every letter has BCH coefficient `1` for truncation cutoff `s ≥ 1`. -/
theorem bchWordCoeff_singleton {k s : ℕ} (hs : 1 ≤ s) (a : Fin k) : bchWordCoeff k s [a] = 1 := by
  rw [bchWordCoeff_eq_length k s [a] (by simpa using hs), bchWordCoeff_eq_monoidAlgebra]
  simp only [List.length_cons, List.length_nil, Finset.Icc_self, Finset.sum_singleton, pow_one,
    coeff_expProdSubOneMA_singleton le_rfl]; norm_num

/-- For `a < b` and `s ≥ 2`, the coefficient of `[a, b]` is `1 / 2`. -/
theorem bchWordCoeff_pair_of_lt {k s : ℕ} (hs : 2 ≤ s) {a b : Fin k} (hab : a < b) :
    bchWordCoeff k s [a, b] = 1 / 2 := by
  rw [bchWordCoeff_pair_formula hs, coeff_expProdSubOneMA_pair le_rfl, ite_eq_left hab]; norm_num

/-- For any letter `a` and any truncation cutoff `s`, the coefficient of `[a, a]` is `0`. -/
@[simp]
theorem bchWordCoeff_pair_self (k s : ℕ) (a : Fin k) : bchWordCoeff k s [a, a] = 0 := by
  match s with
  | 0 => exact bchWordCoeff_zero_cutoff k [a, a]
  | 1 =>
    rw [bchWordCoeff_eq_monoidAlgebra]
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, expProdSubOneMA_coeff]
    rw [ite_eq_right fun h => by have := h.right.right a; simp at this]; ring
  | s + 2 =>
    rw [bchWordCoeff_pair_formula (by omega : 2 ≤ s + 2), coeff_expProdSubOneMA_pair le_rfl,
      ite_eq_right (lt_irrefl a), ite_eq_left rfl]; norm_num

/-- For `b < a` and `s ≥ 2`, the coefficient of `[a, b]` is `-1 / 2`. -/
theorem bchWordCoeff_pair_of_gt {k s : ℕ} (hs : 2 ≤ s) {a b : Fin k} (hba : b < a) :
    bchWordCoeff k s [a, b] = -(1 / 2) := by
  rw [bchWordCoeff_pair_formula hs, coeff_expProdSubOneMA_pair le_rfl,
    ite_eq_right (not_lt.mpr hba.le), ite_eq_right hba.ne']; norm_num

/-- For `a ≠ b` and `s ≥ 3`, the coefficient of `[a, a, b]` is `1 / 12`. -/
theorem bchWordCoeff_triple_left {k s : ℕ} (hs : 3 ≤ s) {a b : Fin k} (hab : a ≠ b) :
    bchWordCoeff k s [a, a, b] = 1 / 12 := by
  rw [bchWordCoeff_triple_formula hs, coeff_expProdSubOneMA_pair (by omega),
    coeff_expProdSubOneMA_pair (by omega)]
  rcases lt_or_gt_of_ne hab with h | h
  · rw [expProdSubOneMA_coeff_of_length_le k 3 (by simp), ite_eq_left (by simp [h.le]),
      prod_inv_factorial_dup h.ne]; simp [h]; norm_num
  · rw [coeff_expProdSubOneMA_of_not_pairwise (by simp [not_le.mpr h])]
    simp [not_lt.mpr h.le, h.ne']; norm_num

/-- For `a ≠ b` and `s ≥ 3`, the coefficient of `[a, b, a]` is `-1 / 6`. -/
theorem bchWordCoeff_triple_mid {k s : ℕ} (hs : 3 ≤ s) {a b : Fin k} (hab : a ≠ b) :
    bchWordCoeff k s [a, b, a] = -(1 / 6) := by
  rw [bchWordCoeff_triple_formula hs, coeff_expProdSubOneMA_pair (by omega),
    coeff_expProdSubOneMA_pair (by omega)]
  rcases lt_or_gt_of_ne hab with h | h <;>
    (rw [coeff_expProdSubOneMA_of_not_pairwise (by simp [not_le.mpr h])];
      simp [h, not_lt.mpr h.le, h.ne']; norm_num)

/-- For `a ≠ b` and `s ≥ 3`, the coefficient of `[b, a, a]` is `1 / 12`. -/
theorem bchWordCoeff_triple_right {k s : ℕ} (hs : 3 ≤ s) {a b : Fin k} (hab : a ≠ b) :
    bchWordCoeff k s [b, a, a] = 1 / 12 := by
  rw [bchWordCoeff_triple_formula hs, coeff_expProdSubOneMA_pair (by omega),
    coeff_expProdSubOneMA_pair (by omega)]
  rcases lt_or_gt_of_ne hab with h | h
  · rw [coeff_expProdSubOneMA_of_not_pairwise (by simp [not_le.mpr h])]
    simp [not_lt.mpr h.le, h.ne']; norm_num
  · rw [expProdSubOneMA_coeff_of_length_le k 3 (by simp), ite_eq_left (by simp [h.le]),
      Finset.prod_congr rfl fun x _ => by
        rw [show ([b, a, a] : List (Fin k)).count x = [a, a, b].count x by
          simp [List.count_cons]; ring],
      prod_inv_factorial_dup h.ne']; simp [h]; norm_num

/-- For any letter `a` and `s ≥ 3`, the coefficient of `[a, a, a]` is `0`. -/
theorem bchWordCoeff_triple_self {k s : ℕ} (hs : 3 ≤ s) (a : Fin k) :
    bchWordCoeff k s [a, a, a] = 0 := by
  rw [bchWordCoeff_triple_formula hs, coeff_expProdSubOneMA_pair (by omega),
    expProdSubOneMA_coeff_of_length_le k 3 (by simp), ite_eq_left (by simp),
    prod_inv_factorial_count_single [a, a, a] a (fun _ hxa => by simp [hxa.symm])]
  norm_num [List.count_cons, Nat.factorial]

/-- For `a < b < c` and `s ≥ 3`, the coefficient of `[a, b, c]` is `1 / 3`. -/
theorem bchWordCoeff_triple_of_lt_of_lt {k s : ℕ} (hs : 3 ≤ s) {a b c : Fin k} (hab : a < b)
    (hbc : b < c) : bchWordCoeff k s [a, b, c] = 1 / 3 := by
  rw [bchWordCoeff_triple_formula hs, coeff_expProdSubOneMA_pair (by omega),
    coeff_expProdSubOneMA_pair (by omega), expProdSubOneMA_coeff_of_length_le k 3 (by simp),
    ite_eq_left (by simp [hab.le, hbc.le, (hab.trans hbc).le]),
    prod_inv_factorial_of_nodup (by simp [hab.ne, hbc.ne, (hab.trans hbc).ne])]
  simp [hab, hbc]

end LowDegree

/-! ### Concrete checks and hypothesis sharpness -/

section Examples

-- Degree 1, 2, 3 BCH checks (`1`, `1/2`, `-1/2`, `1/12`, `-1/6`) and denominators `2`, `3`.
example :
    bchWordCoeff 2 1 [0] = 1 ∧ bchWordCoeff 2 2 [0, 1] = 1 / 2 ∧
    bchWordCoeff 2 2 [1, 0] = -(1 / 2) ∧ bchWordCoeff 2 3 [0, 0, 1] = 1 / 12 ∧
    bchWordCoeff 2 3 [0, 1, 0] = -(1 / 6) ∧
    (((2 : ℕ).factorial * (Finset.Icc 1 2).lcm id : ℕ) : ℚ) * bchWordCoeff 2 2 [0, 1] = (2 : ℤ) ∧
    (((3 : ℕ).factorial * (Finset.Icc 1 3).lcm id : ℕ) : ℚ) * bchWordCoeff 2 3 [0, 0, 1] =
      (3 : ℤ) := by
  have h1 : bchWordCoeff 2 2 [0, 1] = 1 / 2 := bchWordCoeff_pair_of_lt le_rfl (by decide)
  have h3 : bchWordCoeff 2 3 [0, 0, 1] = 1 / 12 := bchWordCoeff_triple_left le_rfl (by decide)
  exact ⟨bchWordCoeff_singleton le_rfl 0, h1, bchWordCoeff_pair_of_gt le_rfl (by decide), h3,
    bchWordCoeff_triple_mid le_rfl (by decide),
    by rw [h1, show (Finset.Icc 1 2).lcm id = 2 by decide]; norm_num [Nat.factorial],
    by rw [h3, show (Finset.Icc 1 3).lcm id = 6 by decide]; norm_num [Nat.factorial]⟩

-- Sharpness of cutoff hypotheses (`w.length ≤ s`, `1 ≤ s`, `2 ≤ s`, `3 ≤ s`), `w.length ≤ n`,
-- and necessity of both `n!` and `lcm(1, ..., n)` in `bchWordCoeff_den`.
example :
    bchWordCoeff 2 1 [0, 1] = 1 ∧ bchWordCoeff 2 1 [0, 1] ≠ bchWordCoeff 2 2 [0, 1] ∧
    bchWordCoeff 2 2 [0, 0, 1] = -(1 / 4) ∧
    bchWordCoeff 2 2 [0, 0, 1] ≠ bchWordCoeff 2 3 [0, 0, 1] ∧ bchWordCoeff 1 0 [0] = 0 ∧
    (¬ ∃ z : ℤ, ((Nat.factorial 1 * (Finset.Icc 1 1).lcm id : ℕ) : ℚ) *
      bchWordCoeff 2 2 [0, 1] = z) ∧
    (¬ ∃ z : ℤ, (Nat.factorial 3 : ℚ) * bchWordCoeff 2 3 [0, 0, 1] = z) ∧
    (¬ ∃ z : ℤ, (((Finset.Icc 1 3).lcm id : ℕ) : ℚ) * bchWordCoeff 2 3 [0, 0, 1] = z) := by
  have h1 : bchWordCoeff 2 1 [0, 1] = 1 := by
    rw [bchWordCoeff_eq_monoidAlgebra]
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, expProdSubOneMA_coeff]
    rw [ite_eq_left (by decide)]; norm_num [Fin.prod_univ_two, Nat.factorial]
  have h2 : bchWordCoeff 2 2 [0, 0, 1] = -(1 / 4) := by
    rw [bchWordCoeff_eq_monoidAlgebra]
    simp only [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_singleton, pow_one]
    rw [coeff_expProdSubOneMA_sq_triple le_rfl, expProdSubOneMA_coeff, ite_eq_left (by decide),
      coeff_expProdSubOneMA_pair le_rfl, coeff_expProdSubOneMA_pair le_rfl]
    norm_num [Fin.prod_univ_two, Nat.factorial]
  have h12 : bchWordCoeff 2 2 [0, 1] = 1 / 2 := bchWordCoeff_pair_of_lt le_rfl (by decide)
  have h112 : bchWordCoeff 2 3 [0, 0, 1] = 1 / 12 := bchWordCoeff_triple_left le_rfl (by decide)
  have hnot : ¬ ∃ z : ℤ, (1 / 2 : ℚ) = z := fun ⟨z, hz⟩ => by
    have : (1 : ℤ) = 2 * z := by exact_mod_cast (by push_cast; linarith : (1 : ℚ) = (2 * z : ℤ))
    omega
  refine ⟨h1, by rw [h1, h12]; norm_num, h2, by rw [h2, h112]; norm_num,
    bchWordCoeff_zero_cutoff 1 [0],
    by rw [h12, show (Finset.Icc 1 1).lcm id = 1 by decide]; simpa [Nat.factorial] using hnot,
    by rw [h112]; convert hnot using 3; norm_num [Nat.factorial],
    by rw [h112, show (Finset.Icc 1 3).lcm id = 6 by decide]; convert hnot using 3; norm_num⟩

end Examples

end TauCeti
