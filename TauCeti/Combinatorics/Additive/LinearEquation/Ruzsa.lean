/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ruzsa's bound for symmetric linear equations

Let `a₁, …, a_k` be nonzero integers, `k ≥ 2`, and let `A ⊆ {1, …, N}` be a set in which
`a₁x₁ + ⋯ + a_kx_k = a₁y₁ + ⋯ + a_ky_k` has no solution with the `2k` variables pairwise
distinct. Then `|A|² ≤ C(2k, 2) (|a₁| + ⋯ + |a_k|) N` (Ruzsa, 1993, as reproduced by Bukh).

The proof compares two bounds for the number `E` of solutions `(x, y) ∈ Aᵏ × Aᵏ`.

* The values `∑ aᵢ xᵢ` lie in an interval of `‖a‖₁ (N − 1) + 1 ≤ ‖a‖₁ N` integers, so by the
  Cauchy–Schwarz inequality over the fibres `|A|^(2k) ≤ ‖a‖₁ N E`.
* Every solution repeats a value at two of its `2k` positions. For a fixed pair of positions,
  the values at all positions but the second of the pair and a third one determine the solution,
  the value at the third position through the equation, since its coefficient is nonzero. So
  `E ≤ C(2k, 2) |A|^(2k − 2)`.

The second count is stated for a general linear form `∑ bᵢ zᵢ = 0` with nonzero coefficients on
a finite type of at least three positions.

## Main declarations

* `TauCeti.card_sq_le_of_forall_not_injective`: Ruzsa's bound.
-/

public section

open Finset Fintype

namespace TauCeti

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Solutions of `∑ bᵢ zᵢ = 0` in `Aᶥ` with equal values at two given positions `u ≠ v` are
determined by their values off `v` and a third position `w` with `b w ≠ 0`, so there are at
most `|A|^(|ι| − 2)` of them. -/
private theorem card_filter_eq_le {A : Finset ℤ} {b : ι → ℤ} {u v w : ι} (hbw : b w ≠ 0)
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    #{z ∈ piFinset fun _ : ι ↦ A | ∑ i, b i * z i = 0 ∧ z u = z v} ≤
      #A ^ (card ι - 2) := by
  let R := {i : ι // i ≠ v ∧ i ≠ w}
  have hRset : ({i | i ≠ v ∧ i ≠ w} : Finset ι) = univ \ {v, w} := by ext; simp [not_or]
  have hR : card R = card ι - 2 := by
    rw [Fintype.card_subtype, ← card_univ, hRset, card_sdiff_of_subset (subset_univ _),
      card_pair hwv.symm]
  calc _ ≤ #(piFinset fun _ : R ↦ A) := by
        refine card_le_card_of_injOn (fun z r ↦ z r) (fun z hz ↦ ?_) fun z hz z' hz' hzz' ↦ ?_
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_piFinset] at hz
          simp [hz.1]
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_piFinset] at hz hz'
          have hoff : ∀ i, i ≠ v → i ≠ w → z i = z' i := fun i hiv hiw ↦
            congrFun hzz' ⟨i, hiv, hiw⟩
          have hv : z v = z' v := by
            rw [← hz.2.2, ← hz'.2.2]
            exact hoff u huv hwu.symm
          have hne : ∀ i, i ≠ w → z i = z' i := fun i hiw ↦ by
            by_cases hiv : i = v
            · exact hiv ▸ hv
            · exact hoff i hiv hiw
          have hsum := hz.2.1.trans hz'.2.1.symm
          rw [← add_sum_erase _ _ (mem_univ w), ← add_sum_erase _ _ (mem_univ w),
            Finset.sum_congr rfl fun i hi ↦ by rw [hne i (ne_of_mem_erase hi)]] at hsum
          funext i
          by_cases hiw : i = w
          · exact hiw ▸ mul_left_cancel₀ hbw (add_right_cancel hsum)
          · exact hne i hiw
    _ = #A ^ (card ι - 2) := by rw [card_piFinset, prod_const, card_univ, hR]

/-- The solutions of `∑ bᵢ zᵢ = 0` in `Aᶥ` that are not injective number at most
`C(|ι|, 2) |A|^(|ι| − 2)`, when every `bᵢ ≠ 0` and `|ι| ≥ 3`. -/
private theorem card_filter_not_injective_le {A : Finset ℤ} {b : ι → ℤ} (hb : ∀ i, b i ≠ 0)
    (hι : 3 ≤ card ι) :
    #{z ∈ piFinset fun _ : ι ↦ A | ∑ i, b i * z i = 0 ∧ ¬ Function.Injective z} ≤
      (card ι).choose 2 * #A ^ (card ι - 2) := by
  let S : Finset ι → Finset (ι → ℤ) := fun P ↦
    {z ∈ piFinset fun _ : ι ↦ A | ∑ i, b i * z i = 0 ∧ ∀ i ∈ P, ∀ j ∈ P, z i = z j}
  calc _ ≤ #((powersetCard 2 (univ : Finset ι)).biUnion S) := by
        refine card_le_card fun z hz ↦ ?_
        simp only [mem_filter, Function.Injective, not_forall] at hz
        obtain ⟨hzA, hsum, u, v, huv, hne⟩ := hz
        refine mem_biUnion.2 ⟨{u, v}, mem_powersetCard.2 ⟨subset_univ _, card_pair hne⟩,
          mem_filter.2 ⟨hzA, hsum, ?_⟩⟩
        simp only [mem_insert, mem_singleton]
        rintro i (rfl | rfl) j (rfl | rfl) <;> simp [huv]
    _ ≤ ∑ P ∈ powersetCard 2 univ, #(S P) := card_biUnion_le
    _ ≤ ∑ _P ∈ powersetCard 2 (univ : Finset ι), #A ^ (card ι - 2) := by
        refine sum_le_sum fun P hP ↦ ?_
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hP).2
        obtain ⟨w, hw⟩ : (univ \ {u, v}).Nonempty := by
          rw [← Finset.card_pos, card_sdiff_of_subset (subset_univ _), card_pair huv, card_univ]
          omega
        simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hw
        refine (card_le_card fun z hz ↦ ?_).trans (card_filter_eq_le (hb _) huv hw.1 hw.2)
        simp only [S, mem_filter, mem_insert, mem_singleton] at hz ⊢
        exact ⟨hz.1, hz.2.1, hz.2.2 u (Or.inl rfl) v (Or.inr rfl)⟩
    _ = (card ι).choose 2 * #A ^ (card ι - 2) := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

end Count

/-- Cauchy–Schwarz over the fibres of `f`: if `f` maps `X` into `T`, then
`|X|² ≤ |T| · #{(x, y) ∈ X × X | f x = f y}`. -/
private theorem card_sq_le_card_mul_card_filter {α β : Type*} [DecidableEq β] (X : Finset α)
    (f : α → β) (T : Finset β) (hT : ∀ x ∈ X, f x ∈ T) :
    #X ^ 2 ≤ #T * #{p ∈ X ×ˢ X | f p.1 = f p.2} := by
  have hfib : #{p ∈ X ×ˢ X | f p.1 = f p.2} = ∑ t ∈ T, #{x ∈ X | f x = t} ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p ↦ f p.1) fun p hp ↦
      hT _ (mem_product.1 (mem_filter.1 hp).1).1]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [sq, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h⟩, rfl⟩
      exact ⟨⟨h1, rfl⟩, h2, h.symm⟩
    · rintro ⟨⟨h1, rfl⟩, h2, h⟩
      exact ⟨⟨⟨h1, h2⟩, h.symm⟩, rfl⟩
  calc #X ^ 2 = (∑ t ∈ T, #{x ∈ X | f x = t}) ^ 2 := by rw [card_eq_sum_card_fiberwise hT]
    _ ≤ #T * ∑ t ∈ T, #{x ∈ X | f x = t} ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [hfib]

/-- The values `∑ aᵢ xᵢ` with every `xᵢ ∈ {1, …, N}` lie in an interval of
`‖a‖₁ (N − 1) + 1` integers. -/
private theorem exists_card_le_of_forall_mem {k : ℕ} (a : Fin k → ℤ) (N : ℕ) :
    ∃ T : Finset ℤ, #T ≤ (∑ i, (a i).natAbs) * (N - 1) + 1 ∧
      ∀ x : Fin k → ℤ, (∀ i, x i ∈ Icc (1 : ℤ) N) → ∑ i, a i * x i ∈ T := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- For `N = 0` no `xᵢ` exists, so only `k = 0` has tuples, with value `0`.
    refine ⟨{0}, by simp, fun x hx ↦ ?_⟩
    rcases k with _ | k
    · simp
    · have := mem_Icc.1 (hx 0)
      omega
  refine ⟨Icc (∑ i, (a i + min (a i) 0 * (N - 1))) (∑ i, (a i + max (a i) 0 * (N - 1))),
    ?_, fun x hx ↦ mem_Icc.2 ⟨sum_le_sum fun i _ ↦ ?_, sum_le_sum fun i _ ↦ ?_⟩⟩
  · rw [Int.card_Icc]
    have hlen : ∑ i, (a i + max (a i) 0 * (N - 1)) + 1 - ∑ i, (a i + min (a i) 0 * (N - 1)) =
        (((∑ i, (a i).natAbs) * (N - 1) + 1 : ℕ) : ℤ) := by
      rw [add_sub_right_comm, ← sum_sub_distrib]
      push_cast [Nat.cast_sub hN, sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_total (a i) 0 with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]
        ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]
        ring
    rw [hlen, Int.toNat_natCast]
  all_goals
    obtain ⟨h1, h2⟩ := mem_Icc.1 (hx i)
    rcases le_total (a i) 0 with h | h
  · simp only [min_eq_left h]; nlinarith
  · simp only [min_eq_right h]; nlinarith
  · simp only [max_eq_right h]; nlinarith
  · simp only [max_eq_left h]; nlinarith

/-- **Ruzsa's bound.** Let `k ≥ 2` and `a₁, …, a_k` be nonzero integers, and let
`A ⊆ {1, …, N}` be a set in which `a₁x₁ + ⋯ + a_kx_k = a₁y₁ + ⋯ + a_ky_k` has no solution with
the `2k` variables `x₁, …, x_k, y₁, …, y_k ∈ A` pairwise distinct. Then
`|A|² ≤ C(2k, 2) (|a₁| + ⋯ + |a_k|) N`. -/
theorem card_sq_le_of_forall_not_injective {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℤ)
    (ha : ∀ i, a i ≠ 0) {N : ℕ} {A : Finset ℤ} (hAN : A ⊆ Icc 1 N)
    (hA : ∀ x y : Fin k → ℤ, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) →
      ∑ i, a i * x i = ∑ i, a i * y i → ¬ Function.Injective (Sum.elim x y)) :
    #A ^ 2 ≤ (2 * k).choose 2 * (∑ i, (a i).natAbs) * N := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hN : 1 ≤ N := by
    have := mem_Icc.1 (hAN hx₀)
    omega
  have hS : 1 ≤ ∑ i, (a i).natAbs := by
    have h0 := single_le_sum (f := fun i ↦ (a i).natAbs) (fun i _ ↦ Nat.zero_le _)
      (mem_univ (⟨0, by omega⟩ : Fin k))
    have := Int.natAbs_pos.2 (ha ⟨0, by omega⟩)
    omega
  obtain ⟨T, hT, hfT⟩ := exists_card_le_of_forall_mem a N
  set M := #A
  set S := ∑ i, (a i).natAbs
  let X := piFinset fun _ : Fin k ↦ A
  let f : (Fin k → ℤ) → ℤ := fun x ↦ ∑ i, a i * x i
  -- The lower bound for the number `E` of solutions.
  have hlow := card_sq_le_card_mul_card_filter X f T fun x hx ↦
    hfT x fun i ↦ hAN (mem_piFinset.1 hx i)
  -- The upper bound: solutions correspond to non-injective zeros of `∑ bᵢ zᵢ` on `Fin k ⊕ Fin k`.
  let b : Fin k ⊕ Fin k → ℤ := Sum.elim a fun i ↦ -a i
  have hb : ∀ i, b i ≠ 0 := by rintro (i | i) <;> simp [b, ha i]
  have hup := card_filter_not_injective_le (A := A) hb (by simp; omega)
  have hE : #{p ∈ X ×ˢ X | f p.1 = f p.2} ≤
      #{z ∈ piFinset fun _ : Fin k ⊕ Fin k ↦ A |
        ∑ i, b i * z i = 0 ∧ ¬ Function.Injective z} := by
    refine card_le_card_of_injOn (fun p ↦ Sum.elim p.1 p.2) (fun p hp ↦ ?_) fun p _ q _ hpq ↦ ?_
    · simp only [coe_filter, mem_product, mem_piFinset, Set.mem_ofPred_eq, X, f] at hp
      simp only [coe_filter, mem_piFinset, Set.mem_ofPred_eq, Fintype.sum_sum_type, b,
        Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib]
      refine ⟨by rintro (i | i) <;> simp [hp.1.1 i, hp.1.2 i], by rw [hp.2]; ring,
        hA p.1 p.2 hp.1.1 hp.1.2 hp.2⟩
    · exact Prod.ext (funext fun i ↦ congrFun hpq (.inl i)) (funext fun i ↦ congrFun hpq (.inr i))
  simp only [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hup
  have hX : #X = M ^ k := by simp [X, M]
  -- Combine: `M^(2k) ≤ S N E ≤ S N C(2k, 2) M^(2k − 2)`.
  have hTle : #T ≤ S * N := by
    have hSN : S ≤ S * N := Nat.le_mul_of_pos_right S hN
    have := Nat.mul_sub_one S N
    omega
  have hkey : M ^ 2 * M ^ (2 * k - 2) ≤ (2 * k).choose 2 * S * N * M ^ (2 * k - 2) := by
    calc M ^ 2 * M ^ (2 * k - 2) = #X ^ 2 := by rw [hX, ← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ #T * #{p ∈ X ×ˢ X | f p.1 = f p.2} := hlow
      _ ≤ (S * N) * ((2 * k).choose 2 * M ^ (2 * k - 2)) :=
        Nat.mul_le_mul hTle (hE.trans hup)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hkey (pow_pos (card_pos.2 ⟨x₀, hx₀⟩) _)

end TauCeti
