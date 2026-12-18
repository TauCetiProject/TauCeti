/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import Mathlib.Data.Fintype.Fin
import TauCeti.Logic.Equiv.Fin.Rotate
-- Non-public: a cycle and an adjacent transposition generate the permutation group.
import Mathlib.GroupTheory.Perm.Closure

/-!
# Permutations of `Fin n`

This file supplements Mathlib's `Mathlib.GroupTheory.Perm.Fin`.

## Main results

* `Fin.coe_cycleRange`: the value of the cycle `Fin.cycleRange i = (0 1 ⋯ i)` at `j`, as a
  natural number, read off the comparison of the values of `j` and `i`. Unlike
  `Fin.cycleRange_apply` it needs no `NeZero n` instance, and both its case split and its result
  are stated on natural numbers, ready for `omega`.
* `List.formPerm_finRange`, `Fin.formPerm_sort_univ`: the cycle through the points of `Fin n` in
  increasing order is the rotation `finRotate n`, that is `i ↦ i + 1` modulo `n`.
* `Fin.cons_comp_perm`: prepending a fixed first entry commutes with permuting the other entries,
  through the permutation `Equiv.Perm.decomposeFin.symm (0, σ)` of `Fin (n + 1)` fixing `0`.
* `Fin.exists_perm_mem_iff_val_lt_card`: some permutation of `Fin n` carries the first `#S`
  indices onto a given `S : Finset (Fin n)`.
* `Fin.exists_equiv_comp_castAdd_eq`: an embedding `Fin r ↪ Fin N` extends to a bijection
  `Fin (r + (N - r)) ≃ Fin N` that is the embedding on the first `r` indices.
* `TauCeti.isCycleOn_finRotate`: the rotation `finRotate n` is a single cycle on all of `Fin n`.
* `TauCeti.closure_finRotate_swap_eq_top`: the rotation `finRotate n` and the transposition `(0 1)`
  generate the permutations of `Fin n`.
* `MonoidHom.ext_perm_fin`: a monoid homomorphism out of the permutations of `Fin n` is
  determined by its values at `finRotate n` and `(0 1)`.
* `Equiv.Perm.eq_one_of_rows`: a permutation of `Fin (m * n)` that fixes every point of each
  row `finProdFinEquiv (i, ·)` is the identity. Checking one row at a time keeps each
  `decide +kernel` certificate small.
* `Equiv.Perm.sum_comp_symm_apply_zero`: summing a function of `σ⁻¹ 0` over all permutations of
  `Fin (n + 1)` counts each value `n!` times.
* `Equiv.Perm.consFin`, `Equiv.Perm.snocFin`: ordered insertion and its sign in every
  dimension, including the empty tail missing from the primed Mathlib decomposition.
* `Equiv.Perm.insertLastEquiv`: order-preserving insertion of `Fin.last n` at a prescribed
  position, obtained by conjugating `snocFinEquiv n` with permutation inversion.
* `TauCeti.sum_sign_smul_eq_sum_consFin`: reindex a signed permutation sum through ordered
  first-coordinate insertion, including dimension zero.
* `Equiv.Perm.card_filter_val_lt`: a permutation of `Fin n` maps `min n m` indices below `m`.
* `Equiv.Perm.IsSwap.two_le`: if `Fin n` admits a transposition, then `2 ≤ n`.
* `Equiv.Perm.finRotatePowEquiv`: every permutation of `Fin (n + 1)` is uniquely an inverse power
  of `finRotate (n + 1)` followed by a permutation fixing `0`; `Equiv.Perm.sign_finRotatePowEquiv`
  gives its sign.
  `Equiv.Perm.finRotatePowEquiv_last_apply_castSucc` evaluates it at rotation index `Fin.last n`,
  and `Equiv.Perm.finRotatePowEquiv_mk_symm_snd` recovers a permutation sending `k` to `0` from
  its inverse decomposition.
* `Fin.revPerm_mul_self`: reversing indices twice via `Fin.revPerm` is the identity.
-/

public section

namespace Fin

/-- The value of the cycle `(0 1 ⋯ i)` at `j`: one more than `j` below `i`, `0` at `i`, and `j`
above `i`. -/
theorem coe_cycleRange {n : ℕ} (i j : Fin n) :
    (cycleRange i j : ℕ) = if (j : ℕ) < i then (j : ℕ) + 1 else if (j : ℕ) = i then 0 else j := by
  rcases le_or_gt j i with h | h
  · rw [coe_cycleRange_of_le h]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  · rw [cycleRange_of_gt h]
    split_ifs <;> omega

/-- The cycle through the points of `Fin n` in increasing order is the rotation `i ↦ i + 1`
modulo `n`. -/
@[simp]
theorem _root_.List.formPerm_finRange (n : ℕ) : (List.finRange n).formPerm = finRotate n := by
  ext x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.pos; omega⟩
  have hx : (List.finRange (m + 1))[(x : ℕ)]'(by simp [x.isLt]) = x := by simp
  rw [← hx, List.formPerm_apply_getElem _ (List.nodup_finRange _)]
  simp only [List.getElem_finRange, Fin.val_cast, List.length_finRange, coe_finRotate, Fin.ext_iff,
    Fin.val_last]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The cycle through the points of `Fin n`, enumerated in increasing order by `Finset.sort`, is
the rotation `i ↦ i + 1` modulo `n`. -/
@[simp]
theorem formPerm_sort_univ (n : ℕ) :
    (Finset.univ : Finset (Fin n)).sort.formPerm = finRotate n := by
  rw [sort_univ, List.formPerm_finRange]

/-- Prepending a fixed first entry commutes with permuting the other entries: the permutation `σ`
of the last `n` coordinates extends, by `Equiv.Perm.decomposeFin`, to the permutation of
`Fin (n + 1)` that fixes `0`. -/
theorem cons_comp_perm {α : Type*} {n : ℕ} (a : α) (y : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (cons a (y ∘ σ) : Fin (n + 1) → α) =
      (cons a y : Fin (n + 1) → α) ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
  funext i
  cases i using Fin.cases <;>
    simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]

open Finset in
/-- For `S : Finset (Fin n)`, some permutation of `Fin n` carries the first `#S` indices onto
`S`. -/
theorem exists_perm_mem_iff_val_lt_card {n : ℕ} (S : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ S ↔ (i : ℕ) < #S := by
  classical
  have h₁ : Fintype.card {i : Fin n // (i : ℕ) < #S} = Fintype.card {i : Fin n // i ∈ S} := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, Fintype.card_coe,
      min_eq_right (by simpa using S.card_le_univ)]
  -- Match the indices below `#S` with `S`; the others go to its complement.
  exact ⟨(Fintype.equivOfCardEq h₁).extendSubtype, fun i ↦
    ⟨fun h ↦ by_contra fun hi ↦ Equiv.extendSubtype_not_mem _ i hi h,
      fun hi ↦ Equiv.extendSubtype_mem _ i hi⟩⟩

/-- An embedding `g : Fin r ↪ Fin N` extends to a bijection `Fin (r + (N - r)) ≃ Fin N` that is
`g` on the first `r` indices. -/
theorem exists_equiv_comp_castAdd_eq {r N : ℕ} (g : Fin r ↪ Fin N) :
    ∃ e : Fin (r + (N - r)) ≃ Fin N, e ∘ castAdd (N - r) = g := by
  have hr : r ≤ N := by simpa using Fintype.card_le_of_embedding g
  let c : Fin r → Fin N := finCongr (Nat.add_sub_cancel' hr) ∘ castAdd (N - r)
  have hc : Function.Injective c := (finCongr _).injective.comp (castAdd_injective _ _)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair c g hc g.injective
  exact ⟨(finCongr (Nat.add_sub_cancel' hr)).trans σ, funext hσ⟩

/-- Reversing indices twice via `Fin.revPerm` is the identity permutation. -/
@[simp]
theorem revPerm_mul_self {n : ℕ} : (revPerm : Equiv.Perm (Fin n)) * revPerm = 1 := by
  ext i
  simp [revPerm_apply]

end Fin

namespace TauCeti

/-- The rotation `i ↦ i + 1` of `Fin n` is a single cycle on all of `Fin n`. -/
theorem isCycleOn_finRotate : ∀ {n : ℕ}, (finRotate n).IsCycleOn Set.univ
  | 0 => Equiv.Perm.isCycleOn_of_subsingleton _ _
  | 1 => Equiv.Perm.isCycleOn_of_subsingleton _ _
  | _ + 2 => by
    convert isCycle_finRotate.isCycleOn using 1
    ext x
    simp

/-- **The rotation `finRotate n` and the transposition `(0 1)` generate the permutations of
`Fin n`.** -/
theorem closure_finRotate_swap_eq_top : ∀ {n : ℕ} [NeZero n],
    Subgroup.closure {finRotate n, Equiv.swap (0 : Fin n) 1} = ⊤
  | 0, h => absurd rfl h.out
  | 1, _ => eq_top_iff.2 fun g _ => Subsingleton.elim g 1 ▸ one_mem _
  | n + 2, _ => by
    simpa using Equiv.Perm.closure_cycle_adjacent_swap (σ := finRotate (n + 2)) isCycle_finRotate
      supportFinset_finRotate 0

end TauCeti

namespace MonoidHom

/-- A monoid homomorphism out of the permutations of `Fin n` is determined by its values at the
generators `finRotate n` and `(0 1)`. -/
theorem ext_perm_fin {n : ℕ} [NeZero n] {M : Type*} [Monoid M]
    {f g : Equiv.Perm (Fin n) →* M} (h₁ : f (finRotate n) = g (finRotate n))
    (h₂ : f (Equiv.swap 0 1) = g (Equiv.swap 0 1)) : f = g :=
  eq_of_eqOn_dense TauCeti.closure_finRotate_swap_eq_top <| by
    rintro x (rfl | rfl)
    exacts [h₁, h₂]

end MonoidHom

namespace Equiv.Perm

/-- A permutation preserving consecutive adjacency and fixing the last point of a finite
chain is the identity. Only forward preservation of adjacency is needed. -/
theorem eq_one_of_adjacent_of_apply_last_eq_self {n : ℕ} {σ : Perm (Fin (n + 1))}
    (hadj : ∀ i j, i.val + 1 = j.val →
      (σ i).val + 1 = (σ j).val ∨ (σ j).val + 1 = (σ i).val)
    (hlast : σ (Fin.last n) = Fin.last n) : σ = 1 := by
  have hfix : ∀ k : ℕ, ∀ j : Fin (n + 1), n - j.val ≤ k → σ j = j := by
    intro k
    induction k with
    | zero =>
        intro j hj
        have hjlast : j = Fin.last n := by apply Fin.ext; simp only [Fin.val_last]; omega
        simpa [hjlast] using hlast
    | succ k ih =>
        intro j hj
        by_cases hj' : n - j.val ≤ k
        · exact ih j hj'
        let s : Fin (n + 1) := ⟨j.val + 1, by omega⟩
        have hs : σ s = s := ih s (by dsimp only [s, Fin.val_mk]; omega)
        have hstep := hadj j s rfl
        rw [hs] at hstep
        have hne : (σ j).val ≠ j.val + 2 := by
          intro he
          have hfixed := ih (σ j) (by omega)
          have hjfix : σ j = j := σ.injective hfixed
          have := congrArg Fin.val hjfix
          omega
        apply Fin.ext
        dsimp only [s, Fin.val_mk] at hstep
        omega
  exact Equiv.ext fun j ↦ hfix (n - j.val) j le_rfl

/-- A permutation of `Fin (m * n)` is the identity once it fixes every point of each row
`finProdFinEquiv (i, ·)`. Splitting a kernel decision over the rows keeps each certificate small. -/
theorem eq_one_of_rows {m n : ℕ} (p : Equiv.Perm (Fin (m * n)))
    (h : ∀ i j, p (finProdFinEquiv (i, j)) = finProdFinEquiv (i, j)) : p = 1 := by
  refine Equiv.ext fun k ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  exact h i j

/-- A product over all permutations of `Fin (n + 1)` of a function of `σ⁻¹ 0` takes each value
`n!` times. -/
@[to_additive /-- A sum over all permutations of `Fin (n + 1)` of a function of `σ⁻¹ 0` takes each
value `n!` times. -/]
theorem prod_comp_symm_apply_zero {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    ∏ σ : Perm (Fin (n + 1)), f (σ.symm 0) = (∏ p, f p) ^ n.factorial := by
  rw [← Fintype.prod_equiv (Equiv.inv (Perm (Fin (n + 1)))) (fun σ ↦ f (σ 0))
    (fun σ ↦ f (σ.symm 0)) fun σ ↦ rfl,
    ← Fintype.prod_equiv (decomposeFin.symm : Fin (n + 1) × Perm (Fin n) ≃ _)
      (fun pe ↦ f pe.1) (fun σ ↦ f (σ 0)) fun pe ↦ by rw [decomposeFin_symm_apply_zero]]
  simp [Fintype.prod_prod_type, Finset.prod_const, Fintype.card_perm, Finset.prod_pow]

section

open _root_.Finset

/-- A permutation of `Fin n` maps `min n m` indices below `m`. -/
theorem card_filter_val_lt {n m : ℕ} (σ : Perm (Fin n)) :
    #{i : Fin n | (σ i : ℕ) < m} = min n m :=
  (card_equiv σ fun _ => by simp).trans Fin.card_filter_val_lt

end

/-- If `Fin n` admits a transposition, then `2 ≤ n`. -/
theorem IsSwap.two_le {n : ℕ} {τ : Perm (Fin n)} (hτ : τ.IsSwap) : 2 ≤ n := by
  simpa only [Fintype.card_fin] using hτ.two_le_card

end Equiv.Perm

noncomputable section

namespace Equiv.Perm


/-- Ordered first-coordinate insertion, extending Mathlib's primed decomposition to the
empty tail. The positive-dimensional cases are exactly `decomposeFin'Symm`. -/
def consFin : {n : ℕ} → Fin (n + 1) → Perm (Fin n) → Perm (Fin (n + 1))
  | 0, _, _ => 1
  | _ + 1, j, π => decomposeFin'Symm j π

/-- Positive-dimensional ordered insertion is the native Mathlib construction. -/
lemma consFin_eq_decomposeFin'Symm {n : ℕ} (j : Fin (n + 2)) (π : Perm (Fin (n + 1))) :
    consFin j π = decomposeFin'Symm j π := by
  rfl

/-- The distinguished coordinate is first. -/
@[simp]
lemma consFin_zero {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    consFin j π 0 = j := by
  cases n with
  | zero => exact Subsingleton.elim (α := Fin 1) _ _
  | succ n => exact decomposeFin'Symm_zero j π

/-- The remaining coordinates preserve their increasing-coordinate identification. -/
@[simp]
lemma consFin_succ {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) (k : Fin n) :
    consFin j π k.succ = j.succAbove (π k) := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact decomposeFin'Symm_succ j π k

/-- The first coordinate has position zero. -/
@[simp]
lemma consFin_symm_self {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    (consFin j π).symm j = 0 := by
  cases n with
  | zero => exact Subsingleton.elim (α := Fin 1) _ _
  | succ n => exact decomposeFin'Symm_symm_eq_zero j π

/-- The position of another coordinate is its position in the smaller permutation, plus one. -/
@[simp]
lemma consFin_symm_succAbove {n : ℕ} (j : Fin (n + 1))
    (π : Perm (Fin n)) (k : Fin n) :
    (consFin j π).symm (j.succAbove (π k)) = k.succ := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact decomposeFin'Symm_symm_succAbove j π k

/-- Ordered insertion has the native coordinate insertion sign, including the empty tail. -/
@[simp]
lemma sign_consFin {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    (consFin j π).sign = (-1) ^ (j : ℕ) * π.sign := by
  cases n with
  | zero =>
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hπ : π = 1 := Subsingleton.elim _ _
    subst j
    subst π
    simp [consFin]
  | succ n => exact sign_decomposeFin'Symm j π

/-- Every permutation is uniquely an ordered insertion. For a nonempty tail this is the
inverse of Mathlib's `decomposeFin'`; the empty-tail case is the unique map. -/
def consFinEquiv : (n : ℕ) → Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))
  | 0 => Equiv.ofBijective (fun p : Fin 1 × Perm (Fin 0) ↦
      (consFin p.1 p.2 : Perm (Fin 1)))
      (Function.bijective_of_subsingleton' (α := Fin 1 × Perm (Fin 0))
        (β := Perm (Fin 1)) _)
  | _ + 1 => decomposeFin'.symm

/-- The first-coordinate equivalence evaluates to ordered insertion. -/
@[simp]
lemma consFinEquiv_apply {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    consFinEquiv n (j, π) = consFin j π := by
  cases n with
  | zero => exact Subsingleton.elim (α := Perm (Fin 1)) _ _
  | succ n => exact decomposeFin'_symm j π

/-- The ordering obtained by placing the distinguished coordinate last. -/
def snocFin {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    Perm (Fin (n + 1)) := consFin j π * finRotate (n + 1)

/-- The earlier steps of the last-coordinate ordering follow the smaller permutation. -/
@[simp]
lemma snocFin_castSucc {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n))
    (i : Fin n) : snocFin j π i.castSucc = j.succAbove (π i) := by
  have hi : finRotate (n + 1) i.castSucc = i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
    rfl
  simp [snocFin, Perm.mul_apply, hi]

/-- The distinguished coordinate is the last step. -/
@[simp]
lemma snocFin_last {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    snocFin j π (Fin.last (n)) = j := by
  simp [snocFin, Perm.mul_apply]

/-- The distinguished coordinate has the last position in this ordering. -/
@[simp]
lemma snocFin_symm_self {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    (snocFin j π).symm j = Fin.last (n) := by
  apply (snocFin j π).injective
  simp

/-- The position of an earlier coordinate in the last-coordinate ordering. -/
@[simp]
lemma snocFin_symm_succAbove {n : ℕ} (j : Fin (n + 1))
    (π : Perm (Fin n)) (i : Fin n) :
    (snocFin j π).symm (j.succAbove (π i)) = i.castSucc := by
  apply (snocFin j π).injective
  simp

/-- The sign of the ordering with the distinguished coordinate last. -/
@[simp]
lemma sign_snocFin {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    (snocFin j π).sign = (-1) ^ ((j : ℕ) + n) * π.sign := by
  simp [snocFin, Perm.sign_mul, sign_consFin, sign_finRotate,
    pow_add, mul_assoc, mul_comm]

/-- Every permutation is uniquely a last-coordinate insertion, including the empty tail. -/
def snocFinEquiv (n : ℕ) : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  (consFinEquiv n).trans (Equiv.mulRight (finRotate (n + 1)))

/-- The last-coordinate equivalence evaluates to ordered insertion. -/
@[simp]
lemma snocFinEquiv_apply {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    snocFinEquiv n (j, π) = snocFin j π := by
  simp [snocFinEquiv, snocFin]

/-- Order-preserving insertion of `Fin.last n` at position `p` into a permutation `σ` of `Fin n`,
obtained by transporting `snocFinEquiv n` under inversion. -/
def insertLastEquiv (n : ℕ) : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans ((snocFinEquiv n).trans (Equiv.inv _))

/-- Evaluating `insertLastEquiv` in terms of `snocFin`. -/
lemma insertLastEquiv_apply {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    insertLastEquiv n (p, σ) = (snocFin p σ⁻¹)⁻¹ := by
  simp [insertLastEquiv]

/-- In `insertLastEquiv n (p, σ)`, the maximum value `Fin.last n` sits at position `p`. -/
@[simp]
lemma insertLastEquiv_apply_self {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    insertLastEquiv n (p, σ) p = Fin.last n := by
  rw [insertLastEquiv_apply, Perm.inv_def, snocFin_symm_self]

/-- At any position `p.succAbove j`, `insertLastEquiv n (p, σ)` takes the shifted value
`Fin.castSucc (σ j)`. -/
@[simp]
lemma insertLastEquiv_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) (j : Fin n) :
    insertLastEquiv n (p, σ) (p.succAbove j) = (σ j).castSucc := by
  rw [insertLastEquiv_apply, Perm.inv_def]
  simpa using snocFin_symm_succAbove p σ⁻¹ (σ j)

/-- Away from the inserted position `p`, `insertLastEquiv` preserves strict order of values. -/
lemma insertLastEquiv_apply_succAbove_lt_iff {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n))
    (a b : Fin n) :
    insertLastEquiv n (p, σ) (p.succAbove a) < insertLastEquiv n (p, σ) (p.succAbove b) ↔
      σ a < σ b := by
  simp [Fin.castSucc_lt_castSucc_iff]

/-- In the inverse decomposition `(insertLastEquiv n).symm τ`, the inserted position of `Fin.last n`
is `τ.symm (Fin.last n)`. -/
@[simp]
lemma insertLastEquiv_symm_fst {n : ℕ} (τ : Perm (Fin (n + 1))) :
    ((insertLastEquiv n).symm τ).1 = τ.symm (Fin.last n) := by
  obtain ⟨⟨p, σ⟩, rfl⟩ := (insertLastEquiv n).surjective τ
  rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply, insertLastEquiv_apply_self]

/-- In the inverse decomposition `(insertLastEquiv n).symm τ`, the smaller permutation evaluates at
`j` to `τ` evaluated at `(τ.symm (Fin.last n)).succAbove j`, shifted by `Fin.castSucc`. -/
@[simp]
lemma castSucc_insertLastEquiv_symm_snd {n : ℕ} (τ : Perm (Fin (n + 1))) (j : Fin n) :
    (((insertLastEquiv n).symm τ).2 j).castSucc =
      τ ((τ.symm (Fin.last n)).succAbove j) := by
  obtain ⟨⟨p, σ⟩, rfl⟩ := (insertLastEquiv n).surjective τ
  rw [← insertLastEquiv_symm_fst, Equiv.symm_apply_apply, insertLastEquiv_apply_succAbove]

/-- The inverse of the `k`-th power of `finRotate (n + 1)`, followed by the permutation fixing `0`
and acting by `σ` on the remaining points, sends `k` to `0`. -/
private theorem decomposeFin_symm_mul_finRotate_pow_symm_apply_self {n : ℕ} (k : Fin (n + 1))
    (σ : Perm (Fin n)) :
    (decomposeFin.symm (0, σ) * (finRotate (n + 1) ^ (k : ℕ)).symm) k = 0 := by
  rw [mul_apply, (Equiv.symm_apply_eq _).2 (Fin.finRotate_pow_apply_zero k).symm,
    decomposeFin_symm_apply_zero]

/-- Every permutation of `Fin (n + 1)` is uniquely an inverse power of the rotation
`finRotate (n + 1)` followed by a permutation fixing `0`: the pair `(k, σ)` goes to the product
`decomposeFin.symm (0, σ) * (finRotate (n + 1) ^ k)⁻¹`, the inverse of the `k`-th power of the
rotation followed by the permutation fixing `0` and acting by `σ` on the remaining points. The
resulting permutation sends `k` to `0`. -/
def finRotatePowEquiv (n : ℕ) : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun p ↦ decomposeFin.symm (0, p.2) * (finRotate (n + 1) ^ (p.1 : ℕ)).symm) <| by
    have hself (p : Fin (n + 1) × Perm (Fin n)) :
        (decomposeFin.symm (0, p.2) * (finRotate (n + 1) ^ (p.1 : ℕ)).symm) p.1 = 0 :=
      decomposeFin_symm_mul_finRotate_pow_symm_apply_self p.1 p.2
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h ↦ ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
    beta_reduce at h
    have hk : p.1 = q.1 := by
      apply (decomposeFin.symm (0, q.2) * (finRotate (n + 1) ^ (q.1 : ℕ)).symm).injective
      rw [hself, ← h, hself]
    rw [hk] at h
    exact Prod.ext hk (Prod.ext_iff.mp (decomposeFin.symm.injective (mul_right_cancel h))).2

/-- The permutation `finRotatePowEquiv n (k, σ)` is the inverse of the `k`-th power of
`finRotate (n + 1)`, followed by the permutation fixing `0` and acting by `σ` on the remaining
points. -/
-- The definition is not `@[expose]`d; the parentheses in `(rfl)` keep the definitional step inside
-- this module.
theorem finRotatePowEquiv_apply (n : ℕ) (p : Fin (n + 1) × Perm (Fin n)) :
    finRotatePowEquiv n p = decomposeFin.symm (0, p.2) * (finRotate (n + 1) ^ (p.1 : ℕ)).symm :=
  (rfl)

/-- The permutation `finRotatePowEquiv n (k, σ)` sends `k` to `0`. -/
@[simp]
theorem finRotatePowEquiv_apply_self (n : ℕ) (k : Fin (n + 1)) (σ : Perm (Fin n)) :
    finRotatePowEquiv n (k, σ) k = 0 := by
  rw [finRotatePowEquiv_apply]
  exact decomposeFin_symm_mul_finRotate_pow_symm_apply_self k σ

/-- In the inverse decomposition `(finRotatePowEquiv n).symm τ`, the rotation index is `τ.symm 0`,
the position that `τ` sends to `0`. -/
@[simp]
theorem finRotatePowEquiv_symm_fst (n : ℕ) (τ : Perm (Fin (n + 1))) :
    ((finRotatePowEquiv n).symm τ).1 = τ.symm 0 := by
  obtain ⟨⟨k, σ⟩, rfl⟩ := (finRotatePowEquiv n).surjective τ
  rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply, finRotatePowEquiv_apply_self]

/-- In the inverse decomposition `(finRotatePowEquiv n).symm τ`, the permutation of the remaining
points is read off from `τ * finRotate (n + 1) ^ k`, which fixes `0`, where `k = τ.symm 0`. -/
@[simp]
theorem finRotatePowEquiv_symm_snd (n : ℕ) (τ : Perm (Fin (n + 1))) :
    ((finRotatePowEquiv n).symm τ).2 =
      (decomposeFin (τ * finRotate (n + 1) ^ (τ.symm 0 : ℕ))).2 := by
  obtain ⟨p, rfl⟩ := (finRotatePowEquiv n).surjective τ
  rw [← finRotatePowEquiv_symm_fst, Equiv.symm_apply_apply, finRotatePowEquiv_apply,
    mul_assoc, ← Perm.inv_def, inv_mul_cancel, mul_one, Equiv.apply_symm_apply]

/-- A permutation `τ` with `τ k = 0` is `finRotatePowEquiv n (k, σ)`, where `σ` is the permutation
of the remaining points in its inverse decomposition. -/
theorem finRotatePowEquiv_mk_symm_snd {n : ℕ} {k : Fin (n + 1)} {τ : Perm (Fin (n + 1))}
    (h : τ k = 0) : finRotatePowEquiv n (k, ((finRotatePowEquiv n).symm τ).2) = τ := by
  rw [← (Equiv.symm_apply_eq τ).2 h.symm, ← finRotatePowEquiv_symm_fst, Prod.mk.eta,
    Equiv.apply_symm_apply]

/-- The permutation `finRotatePowEquiv n (Fin.last n, σ)` sends `i.castSucc` to `(σ i).succ`: it
acts by `σ` on the points `1, …, n`, shifted down by one, and sends `Fin.last n` to `0`. -/
@[simp]
theorem finRotatePowEquiv_last_apply_castSucc {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    finRotatePowEquiv n (Fin.last n, σ) i.castSucc = (σ i).succ := by
  have : (finRotate (n + 1) ^ n) i.succ = i.castSucc := Fin.ext <| by
    rw [Fin.coe_finRotate_pow, Fin.val_succ, Fin.val_castSucc, add_assoc, add_comm 1 n,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [finRotatePowEquiv_apply, mul_apply, Fin.val_last, (Equiv.symm_apply_eq _).2 this.symm]
  simp

/-- The inverse of the `k`-th power of the rotation `finRotate (n + 1)`, a cycle of length
`n + 1`, has sign `(-1) ^ (n k)`. -/
theorem sign_finRotate_pow_symm (n k : ℕ) :
    sign ((finRotate (n + 1) ^ k).symm) = (-1) ^ (n * k) := by
  rw [sign_symm, map_pow, sign_finRotate, Nat.add_sub_cancel, pow_mul]

/-- The sign of `finRotatePowEquiv n (k, σ)` is `sign σ · (-1) ^ (n k)`: the sign of the `k`-th
power of a cycle of length `n + 1` is `(-1) ^ (n k)`. -/
@[simp]
theorem sign_finRotatePowEquiv (n : ℕ) (p : Fin (n + 1) × Perm (Fin n)) :
    sign (finRotatePowEquiv n p) = sign p.2 * (-1) ^ (n * (p.1 : ℕ)) := by
  rw [finRotatePowEquiv_apply, sign_mul, sign_finRotate_pow_symm,
    Equiv.Perm.decomposeFin.symm_sign]
  simp

/-- **Pigeonhole principle for permutations on `Fin m`**: for any `σ : Perm (Fin m)` and
`r : Fin m`, some `j ≤ r` is mapped to `σ j ≥ r`. -/
theorem exists_le_and_le_apply {m : ℕ} (σ : Perm (Fin m)) (r : Fin m) :
    ∃ j : Fin m, j ≤ r ∧ r ≤ σ j := by
  by_contra hno
  push Not at hno
  let s : Finset (Fin m) := Finset.univ.filter fun j ↦ j ≤ r
  let t : Finset (Fin m) := Finset.univ.filter fun k ↦ k < r
  have hle : s.card ≤ t.card := Finset.card_le_card_of_injOn σ
    (fun j hj ↦ by
      simp only [s, t, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hno j hj)
    (fun _ _ _ _ h ↦ σ.injective h)
  have hlt : t.card < s.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ by
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.le,
      fun heq ↦ by
        have hr : r ∈ s := by simp [s]
        rw [← heq] at hr
        simp [t] at hr⟩)
  exact not_lt_of_ge hle hlt

end Equiv.Perm

end

namespace TauCeti

open Equiv

/-- Reindex a signed permutation sum by the first coordinate and the remaining ordering.
This is the common decomposition step in simplex and cube boundary formulas. -/
theorem sum_sign_smul_eq_sum_consFin {A : Type*} [AddCommGroup A] (n : ℕ)
    (F : Perm (Fin (n + 1)) → A) :
    ∑ π : Perm (Fin (n + 1)), π.sign • F π =
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ π : Perm (Fin n), π.sign • F (Perm.consFin j π) := by
  rw [← (Perm.consFinEquiv n).sum_comp, Fintype.sum_prod_type]
  simp only [Perm.consFinEquiv_apply, Perm.sign_consFin, mul_smul, Finset.smul_sum,
    Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end TauCeti
