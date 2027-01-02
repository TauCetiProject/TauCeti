/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

/-!
# Involutions of finite types

An involution of a finite type is a product of disjoint transpositions, so its cycle type is a
multiset of `2`s (Mathlib's `Equiv.Perm.cycleType_of_pow_prime_eq_one`). This file records the
resulting list of cycle types on at most six letters, and the cycle type of a product of three
disjoint transpositions, the analogue of Mathlib's `Equiv.Perm.cycleType_swap_mul_swap_of_nodup`.
It also shows that a permutation `p` of `Fin m` is an involution if `p (i + 1) = p i - 1` whenever
`p (i + 1) < p i`. Finally, it compares two families on which an involution acts in the same way.

## Main results

* `Equiv.Perm.cycleType_swap_mul_swap_mul_swap_of_nodup`: three disjoint transpositions multiply to
  a permutation of cycle type `{2, 2, 2}`.
* `Equiv.Perm.cycleType_eq_of_sq_eq_one_of_card_le_six`: an involution of at most six letters is
  the identity, a transposition, a double transposition or a triple transposition.
* `Equiv.Perm.apply_apply_eq_of_forall_lt_or_add_one_eq`: a permutation of `Fin m` whose descents
  are descents by one is an involution.
* `Equiv.Perm.apply_apply_eq_apply_of_forall_lt_or_add_one_eq`: a tuple which is constant
  along the descents of such a permutation is invariant under it.
* `Equiv.Perm.exists_commute_apply_eq`: the permutations that commute with an involution act
  transitively on its fixed points and on the other points.
* `Equiv.Perm.exists_commute_comp_eq_of_map_univ_eq`: two families with the same multiset of values
  that are equivariant for an involution, and agree at its fixed points, differ by a permutation
  commuting with the involution.
-/

public section

namespace Equiv.Perm

variable {α : Type*}

/-- A product of three disjoint transpositions has cycle type `{2, 2, 2}`. -/
theorem cycleType_swap_mul_swap_mul_swap_of_nodup [DecidableEq α] [Fintype α]
    {x y z t u v : α} (h : [x, y, z, t, u, v].Nodup) :
    (swap x y * swap z t * swap u v).cycleType = {2, 2, 2} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at h
  have hd : Disjoint (swap x y * swap z t) (swap u v) :=
    (disjoint_swap_swap (by simp [*, Ne.symm])).mul_left
      (disjoint_swap_swap (by simp [*, Ne.symm]))
  rw [hd.cycleType_mul, cycleType_swap_mul_swap_of_nodup (by simp [*, Ne.symm]),
    isSwap_iff_cycleType.mp ⟨u, v, by simp [*], rfl⟩]
  simp

/-- An involution of at most six letters is the identity, a transposition, a double transposition
or a triple transposition. -/
theorem cycleType_eq_of_sq_eq_one_of_card_le_six [DecidableEq α] [Fintype α]
    (hα : Fintype.card α ≤ 6) {σ : Perm α} (hσ : σ ^ 2 = 1) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {2, 2, 2} := by
  have h := cycleType_of_pow_prime_eq_one hσ
  have hle := σ.sum_cycleType_le
  rw [h, Multiset.sum_replicate, smul_eq_mul] at hle
  rw [h]
  generalize Multiset.card σ.cycleType = k at hle ⊢
  have hk : k ≤ 3 := by omega
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### Equivariant families with the same values -/

/-- Let `r` be an involution, and let `i` and `j` be two points that are both fixed by `r` or both
moved by `r`. Then some permutation that commutes with `r` maps `i` to `j` and fixes all points
other than `i`, `r i`, `j`, `r j`. -/
theorem exists_commute_apply_eq {r : Perm α} (hr : Function.Involutive r) {i j : α}
    (h : r i = i ↔ r j = j) :
    ∃ τ : Perm α, Commute τ r ∧ τ i = j ∧
      ∀ x, x ≠ i → x ≠ r i → x ≠ j → x ≠ r j → τ x = x := by
  classical
  obtain rfl | hij := eq_or_ne i j
  · exact ⟨1, .one_left r, rfl, fun _ _ _ _ _ ↦ rfl⟩
  obtain rfl | hne := eq_or_ne j (r i)
  · refine ⟨swap i (r i), ?_, swap_apply_left _ _, fun x h₁ h₂ _ _ ↦
      swap_apply_of_ne_of_ne h₁ h₂⟩
    rw [commute_iff_eq, mul_swap_eq_swap_mul, hr, swap_comm]
  by_cases hi : r i = i
  · refine ⟨swap i j, ?_, swap_apply_left _ _, fun x h₁ _ h₃ _ ↦ swap_apply_of_ne_of_ne h₁ h₃⟩
    rw [commute_iff_eq, mul_swap_eq_swap_mul, hi, h.1 hi]
  have hj : r j ≠ j := fun e ↦ hi (h.2 e)
  have hirj : i ≠ r j := fun e ↦ hne (by rw [e, hr])
  refine ⟨swap i j * swap (r i) (r j), ?_, ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
  · have hd : Commute (swap i j) (swap (r i) (r j)) :=
      (disjoint_swap_swap (by simp [hij, Ne.symm hi, hirj, hne, hj.symm])).commute
    have h₂ := mul_swap_eq_swap_mul r (r i) (r j)
    rw [hr, hr] at h₂
    rw [commute_iff_eq, mul_assoc, ← mul_swap_eq_swap_mul, ← mul_assoc, ← h₂, mul_assoc, ← hd.eq]
  · rw [mul_apply, swap_apply_of_ne_of_ne (Ne.symm hi) hirj, swap_apply_left]
  · rw [mul_apply, swap_apply_of_ne_of_ne h₂ h₄, swap_apply_of_ne_of_ne h₁ h₃]

/-- Let `r` be an involution of a finite type, and let `f` and `g` be two families that `r`
transforms in the same way: `f (r i) = s (f i)` and `g (r i) = s (g i)`. If `f` and `g` agree at the
fixed points of `r` and have the same multiset of values, then they differ by a permutation that
commutes with `r`. Without `r` this is `Function.exists_perm_of_map_univ_eq`. -/
theorem exists_commute_comp_eq_of_map_univ_eq {κ : Type*} [Fintype α] {r : Perm α}
    {s : κ → κ} {f g : α → κ} (hr : Function.Involutive r) (hf : ∀ i, f (r i) = s (f i))
    (hg : ∀ i, g (r i) = s (g i)) (hfix : ∀ i, r i = i → f i = g i)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Perm α, Commute σ r ∧ f ∘ σ = g := by
  classical
  induction hn : (Finset.univ.filter fun i ↦ f i ≠ g i).card using Nat.strong_induction_on
    generalizing f with
  | _ n ih =>
  by_cases hall : ∀ i, f i = g i
  · exact ⟨1, Commute.one_left r, funext hall⟩
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  -- `f` takes the value `g i` at an index `j` at which it differs from `g`
  obtain ⟨j, hj, hj'⟩ : ∃ j, f j = g i ∧ f j ≠ g j := by
    by_contra! H
    have hsub : (Finset.univ.filter fun j ↦ f j = g i) ⊂ Finset.univ.filter fun j ↦ g j = g i :=
      (Finset.ssubset_iff_of_subset fun j hj ↦ by
        have hj : f j = g i := by simpa using hj
        simpa using (H j hj).symm.trans hj).2 ⟨i, by simpa using hi⟩
    have hcount := congrArg (Multiset.count (g i)) h
    simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_val, eq_comm (a := g i)]
      at hcount
    exact (Finset.card_lt_card hsub).ne hcount
  have hri : r i ≠ i := fun e ↦ hi (hfix i e)
  have hrj : r j ≠ j := fun e ↦ hj' (hfix j e)
  have hrj' : f (r j) ≠ g (r j) := fun e ↦ hj' <| by
    rw [← hr j, hf, hg, e]
  obtain ⟨τ, hτ, hτi, hτo⟩ := exists_commute_apply_eq hr (iff_of_false hri hrj)
  have hτr (x : α) : τ (r x) = r (τ x) := congr($hτ.eq x)
  have hlt : (Finset.univ.filter fun x ↦ (f ∘ τ) x ≠ g x) ⊂
      Finset.univ.filter fun x ↦ f x ≠ g x := by
    refine (Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2 ⟨i, by simpa [hτi] using ⟨hi, hj⟩⟩
    simp only [Finset.mem_filter_univ, Function.comp_apply] at hx ⊢
    by_cases h₁ : x = i
    · exact absurd (by rw [h₁, hτi, hj]) hx
    by_cases h₂ : x = r i
    · exact absurd (by rw [h₂, hτr, hτi, hf, hj, hg]) hx
    by_cases h₃ : x = j
    · rwa [h₃]
    by_cases h₄ : x = r j
    · rwa [h₄]
    rwa [hτo x h₁ h₂ h₃ h₄] at hx
  obtain ⟨σ, hσ, hσ'⟩ := ih _ (hn ▸ Finset.card_lt_card hlt) (f := f ∘ τ)
    (fun x ↦ by simp [hτr, hf])
    (fun x hx ↦ by
      rw [Function.comp_apply, hτo x, hfix x hx] <;> rintro rfl
      exacts [hri hx, hri (r.injective hx), hrj hx, hrj (r.injective hx)])
    (by rw [← h, ← Multiset.map_map, Multiset.map_univ_val_equiv]) rfl
  exact ⟨τ * σ, hτ.mul_left hσ, by rw [← hσ', coe_mul, Function.comp_assoc]⟩

/-! ### Permutations whose descents are descents by one -/

section Step

variable {m : ℕ} {M : Type*} {p : Perm (Fin m)} {c : Fin m → M}

/-- If `p` ascends from `k` to `k + 1`, then `p i < p (k + 1)` for all `i ≤ k`. -/
private theorem lt_of_ascent
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    {k l : Fin m} (hkl : (k : ℕ) + 1 = l) (hp : p k < p l) (i : Fin m) (hi : i ≤ k) :
    p i < p l := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hi)
  induction t generalizing i with
  | zero => rwa [show i = k from Fin.ext ht.symm]
  | succ t ih =>
    let j : Fin m := ⟨i + 1, by omega⟩
    have hj := ih j (Fin.le_def.2 (by simp only [j]; omega)) (by simp only [j]; omega)
    rcases h i j rfl with h' | ⟨h', -⟩
    · exact h'.trans hj
    · have hne : (p i : ℕ) ≠ p l := fun h ↦ by
        have := congrArg Fin.val (p.injective (Fin.ext h))
        omega
      rw [Fin.lt_def] at hj ⊢
      omega

/-- At an inversion of `p`, every step between the two indices is a descent by one. -/
private theorem add_eq_add_of_inversion
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    {i j : Fin m} (hij : i < j) (hp : p j < p i) : (p i + i : ℕ) = p j + j ∧ c j = c i := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hij)
  induction t generalizing j with
  | zero =>
    obtain h' | ⟨h', hc⟩ := h i j (by omega)
    · exact absurd h' hp.not_gt
    · exact ⟨by omega, hc⟩
  | succ t ih =>
    let k : Fin m := ⟨i + t + 1, by omega⟩
    have hik : i < k := Fin.lt_def.2 (by simp only [k]; omega)
    have hkj : (k : ℕ) + 1 = j := by simp only [k]; omega
    obtain h' | ⟨h', hc⟩ := h k j hkj
    · exact absurd (lt_of_ascent h hkj h' i hik.le) hp.not_gt
    · have hne : (p i : ℕ) ≠ p k := fun h ↦ hik.ne (p.injective (Fin.ext h))
      have := ih hik (Fin.lt_def.2 (by rw [Fin.lt_def] at hp; omega)) rfl
      exact ⟨by omega, hc.trans this.2⟩

/-- The common proof of the next two theorems. -/
private theorem apply_apply_eq_and_apply_eq
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    (i : Fin m) : p (p i) = i ∧ c (p i) = c i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (p i) i with hi | hi | hi
    · have := ih _ hi
      have hpi := p.injective this.1
      exact ⟨hpi, by rw [← this.2, hpi]⟩
    · exact ⟨by rw [hi, hi], by rw [hi]⟩
    · obtain ⟨k, rfl⟩ := p.surjective i
      rcases lt_trichotomy k (p k) with hk | hk | hk
      · exact absurd hi (by rw [(ih k hk).1]; exact hk.not_gt)
      · exact absurd hi (by rw [← hk, ← hk]; exact lt_irrefl _)
      · have := add_eq_add_of_inversion h hk hi
        have hk' : k = p (p k) := Fin.ext (by omega)
        exact ⟨congrArg p hk'.symm, hk' ▸ this.2⟩

/-- A permutation of `Fin m` each of whose steps is an ascent or a descent by one is an
involution. -/
theorem apply_apply_eq_of_forall_lt_or_add_one_eq
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i) (i : Fin m) :
    p (p i) = i :=
  (apply_apply_eq_and_apply_eq (c := fun _ ↦ ()) (fun i j hij ↦ (h i j hij).imp_right (⟨·, rfl⟩))
    i).1

/-- Let `p` be a permutation of `Fin m` each of whose steps is an ascent or a descent by one. If a
tuple is constant along the descents of `p`, then it is invariant under `p`. -/
theorem apply_apply_eq_apply_of_forall_lt_or_add_one_eq
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i)
    (hc : ∀ i j : Fin m, (i : ℕ) + 1 = j → (p j : ℕ) + 1 = p i → c j = c i) (i : Fin m) :
    c (p i) = c i :=
  (apply_apply_eq_and_apply_eq (fun i j hij ↦ (h i j hij).imp_right fun h' ↦ ⟨h', hc i j hij h'⟩)
    i).2

end Step

end Equiv.Perm
