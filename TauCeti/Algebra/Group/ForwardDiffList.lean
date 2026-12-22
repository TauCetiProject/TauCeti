/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Abel

/-!
# Forward differences along a list of steps

For an additive commutative monoid `M` and a function `f : M → G` to an additive commutative
group, the *mixed forward difference* `Δ_{h₁} ⋯ Δ_{hₙ} f` along a list of steps applies Mathlib's
`fwdDiff` once for each step. Differences along different steps commute, so only the multiset of
steps matters, and the value at `x` is the inclusion–exclusion sum
`∑_J (-1)^{n - |J|} f (x + ∑_{j ∈ J} hⱼ)` over the subsets `J` of the steps.

## Main declarations

* `TauCeti.fwdDiffList`: the forward difference `Δ_{h₁} ⋯ Δ_{hₙ} f` along a list of steps.
* `TauCeti.fwdDiffList_eq_of_perm`: permuting the steps does not change it.
* `TauCeti.fwdDiffList_map_toList_apply` and `TauCeti.fwdDiffList_ofFn_apply`: its
  inclusion–exclusion expansion over subsets of the steps.
* `TauCeti.fwdDiffList_add`, `TauCeti.fwdDiffList_const_smul`, `TauCeti.fwdDiffList_neg`: it is
  additive in the function.
* `TauCeti.fwdDiffList_congr_of_add_mem`: a mixed difference only reads the function on a set
  closed under adding the steps.
-/

public section

namespace TauCeti

variable {M G : Type*} [AddCommMonoid M] [AddCommGroup G]

/-- The iterated forward difference of `f` along a list of steps: `fwdDiffList [h₁, …, hₙ] f` is
`Δ_{h₁} (⋯ (Δ_{hₙ} f))`, built from Mathlib's `fwdDiff`. The order of the steps is irrelevant,
but keeping them in a list is what makes *mixed* step sizes available, which is strictly more
information than the iterates `(Δ_h)^[n]` of a single step. -/
@[expose] def fwdDiffList (l : List M) (f : M → G) : M → G :=
  l.foldr fwdDiff f

/-- The empty list of steps takes no difference at all. -/
@[simp]
theorem fwdDiffList_nil (f : M → G) : fwdDiffList [] f = f := by
  simp only [fwdDiffList, List.foldr]

/-- Consing a step applies one more forward difference on the outside. -/
@[simp]
theorem fwdDiffList_cons (h : M) (l : List M) (f : M → G) :
    fwdDiffList (h :: l) f = fwdDiff h (fwdDiffList l f) := by
  simp only [fwdDiffList, List.foldr]

/-- Concatenating step lists composes the corresponding difference operators. -/
theorem fwdDiffList_append (l l' : List M) (f : M → G) :
    fwdDiffList (l ++ l') f = fwdDiffList l (fwdDiffList l' f) := by
  induction l with
  | nil => rfl
  | cons h l ih => rw [List.cons_append, fwdDiffList_cons, ih, fwdDiffList_cons]

/-- Permuting the step sizes does not change a mixed forward difference. -/
theorem fwdDiffList_eq_of_perm {l l' : List M} (h : l.Perm l') (f : M → G) :
    fwdDiffList l f = fwdDiffList l' f := by
  let _ : LeftCommutative (fun h : M => fun g : M → G => fwdDiff h g) :=
    ⟨fun a b g => by
      ext t
      simp only [fwdDiff]
      rw [add_right_comm t b a]
      abel⟩
  exact h.foldr_eq f

/-- The outermost difference of a mixed difference may instead be taken innermost, since
differences commute. -/
theorem fwdDiffList_cons_eq_fwdDiffList_fwdDiff (h : M) (l : List M) (f : M → G) :
    fwdDiffList (h :: l) f = fwdDiffList l (fwdDiff h f) := by
  rw [← fwdDiffList_eq_of_perm (List.perm_append_singleton h l), fwdDiffList_append,
    fwdDiffList_cons, fwdDiffList_nil]

/-- Along a constant list the mixed difference is the iterated single-step difference. -/
theorem fwdDiffList_replicate (n : ℕ) (h : M) (f : M → G) :
    fwdDiffList (List.replicate n h) f = (fwdDiff h)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, fwdDiffList_cons, ih, Function.iterate_succ_apply']

/-- Inclusion–exclusion for the mixed difference along the steps `a i`, `i ∈ s`, listed in any
order. -/
theorem fwdDiffList_map_toList_apply {ι : Type*} (a : ι → M)
    (s : Finset ι) (f : M → G) (x : M) :
    fwdDiffList (s.toList.map a) f x =
      ∑ J ∈ s.powerset, (-1 : ℤ) ^ (s.card - J.card) • f (x + ∑ j ∈ J, a j) := by
  classical
  induction s using Finset.cons_induction generalizing x with
  | empty => simp
  | cons i s hi ih =>
    rw [fwdDiffList_eq_of_perm ((Finset.toList_cons hi).map a), List.map_cons, fwdDiffList_cons,
      fwdDiff, ih, ih, Finset.cons_eq_insert, Finset.sum_powerset_insert hi,
      Finset.card_insert_of_notMem hi, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun J hJ ↦ ?_
    · rw [Nat.succ_sub (Finset.card_le_card (Finset.mem_powerset.mp hJ)), pow_succ, mul_neg_one,
        neg_smul]
    · have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_powerset.mp hJ h)
      rw [Finset.card_insert_of_notMem hiJ, Finset.sum_insert hiJ, Nat.add_sub_add_right,
        add_assoc]

/-- **Inclusion–exclusion for a mixed difference.** The mixed difference along the steps
`a 0, …, a (d - 1)` is the alternating sum `∑_J (-1)^{d - |J|} f (x + ∑_{j ∈ J} a j)` over all
subsets `J` of the steps. -/
theorem fwdDiffList_ofFn_apply {d : ℕ} (a : Fin d → M) (f : M → G) (x : M) :
    fwdDiffList (List.ofFn a) f x =
      ∑ J : Finset (Fin d), (-1 : ℤ) ^ (d - J.card) • f (x + ∑ j ∈ J, a j) := by
  have hperm : (List.ofFn a).Perm ((Finset.univ : Finset (Fin d)).toList.map a) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Fin.univ_val_map]
  rw [fwdDiffList_eq_of_perm hperm, fwdDiffList_map_toList_apply, Finset.powerset_univ,
    Finset.card_univ, Fintype.card_fin]

/-- Mixed differences commute with addition. -/
theorem fwdDiffList_add (l : List M) (f g : M → G) :
    fwdDiffList l (fun t => f t + g t) = fun t => fwdDiffList l f t + fwdDiffList l g t := by
  induction l with
  | nil => rfl
  | cons h l ih =>
      simp only [fwdDiffList_cons, ih]
      exact fwdDiff_add h (fwdDiffList l f) (fwdDiffList l g)

/-- Mixed differences commute with scalar multiplication by a constant. -/
theorem fwdDiffList_const_smul {R : Type*} [Monoid R] [DistribMulAction R G]
    (c : R) (l : List M) (f : M → G) :
    fwdDiffList l (fun t => c • f t) = fun t => c • fwdDiffList l f t := by
  induction l with
  | nil => rfl
  | cons h l ih =>
      simp only [fwdDiffList_cons, ih]
      exact fwdDiff_const_smul h c (fwdDiffList l f)

/-- Mixed differences are additive-group homomorphisms: they commute with negation. -/
theorem fwdDiffList_neg (l : List M) (f : M → G) :
    fwdDiffList l (fun t => -f t) = fun t => -fwdDiffList l f t := by
  simpa only [neg_one_zsmul] using fwdDiffList_const_smul (-1 : ℤ) l f

/-- **A mixed forward difference only reads the function on a set closed under its steps.** If `S`
contains the base point and is closed under adding each step, the difference at that point depends
on the function only through its values on `S`. Compare `TauCeti.fwdDiffList_congr`, which is the
case of nonnegative real steps and `S = [0, ∞)`. -/
theorem fwdDiffList_congr_of_add_mem {S : Set M} {l : List M} {f g : M → G} {t : M}
    (hS : ∀ h ∈ l, ∀ u ∈ S, u + h ∈ S) (ht : t ∈ S) (hfg : ∀ u ∈ S, f u = g u) :
    fwdDiffList l f t = fwdDiffList l g t := by
  induction l generalizing t with
  | nil => simpa using hfg t ht
  | cons h l ih =>
      have hrest : ∀ k ∈ l, ∀ u ∈ S, u + k ∈ S := fun k hk => hS k (List.mem_cons_of_mem h hk)
      simp only [fwdDiffList_cons, fwdDiff]
      rw [ih hrest (hS h (by simp) t ht), ih hrest ht]

end TauCeti
