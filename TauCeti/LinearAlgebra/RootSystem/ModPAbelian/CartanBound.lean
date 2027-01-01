/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Base.CartanDifferential
public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.TestWeight
import TauCeti.LinearAlgebra.Matrix.Cartan.Chain
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# The Cartan bound of the minuscule test weights

Let `μ` be a coweight of mod `p` abelian type and let `lam ≤ μ` be a dominant coweight. As in
`TauCeti.LinearAlgebra.RootSystem.ModPAbelian.TestWeight`, the tangent space at `t^lam` of the
affine Schubert variety of `μ` is bounded above by means of the weights `χ` in the Weyl orbits of
the minuscule test weights `ωᵢ`. For a direction `H = ∑ᵢ cᵢ ⊗ αᵢ^∨` in the span of the simple
coroots over a field `k`, the bound is the least gap `l_H` of a weight `χ` whose differential
`dχ(H) = ∑ᵢ ⟨χ, αᵢ^∨⟩ cᵢ` is not zero.

Conjugating the curves in the direction of the root `-αᵢ` shows that the tangent space contains the
directions of `αᵢ^∨` up to the root bound of `-αᵢ`. This file proves that the two bounds meet:

`l_H = min {j_(-αᵢ) : cᵢ ≠ 0}`.

The coefficients `cᵢ` may lie in any abelian group. In types `A`, `B`, `C` and `D^ℝ` there is no
further hypothesis, so the equality holds over fields of every characteristic. If `cᵢ ≠ 0` for a
simple root `αᵢ` at the fork of a block of type `D^ℍ`, it is required that `2` is injective on the
coefficients, and that `lam` vanishes on one of the two simple roots at this fork. The affine
Schubert varieties themselves do not appear.

## Strategy

The inequality `min {j_(-αᵢ) : cᵢ ≠ 0} ≤ l_H` is elementary. For the converse, let `v` be a weight
in the orbit of `ωₘ` with `⟨v, α_a^∨⟩ = 1` whose gap is the root bound `g` of `-α_a`, and suppose
that `dχ(H) = 0` for all weights `χ` of gap at most `g`. We have to show that `c_a = 0`.

* Raise `v` to `ωₘ` by simple roots. The gap does not increase on the way, so `dαₗ(H) = 0` for each
  simple root `αₗ` used, and these roots connect `m` to `a` in the Dynkin diagram.
* The equation `dαₗ(H) = 0` is a row of the linear system with the Cartan matrix as coefficients.
  Following the path from `m` to `a`, these rows show that `c` vanishes along the path. At some
  nodes the test weights are needed again, and then their gaps are estimated by means of the
  coefficients of `μ - lam` in the simple coroots.

## Main definitions

* `RootPairing.Base.ModPAbelianLabelling.cartanTangentBound`: the least gap `l_H`.

## Main results

* `RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily.isLeast_cartanTangentBound`: for
  `H ≠ 0` some weight attains `l_H`.
* `RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily.isLeast_image_rootTangentBound`:
  `l_H = min {j_(-αᵢ) : cᵢ ≠ 0}`.
* `RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily.pi_coroot'_surjective`: the existence
  of the test weights implies that of all fundamental weights.
* `exists_cartanDifferential_eq_and_le_saturatedStringLength`, in the same namespace: let an
  additive map on the characters vanish on the characters orthogonal to the simple coroots, and let
  the weights of the test modules on which it does not vanish have gap at least `n`. Then it is the
  differential at a combination of the simple coroots `αᵢ^∨` with `n ≤ k_(-αᵢ)`. Here `μ` is a
  mod-`p` abelian coweight, `lam ≤ μ` is dominant, and the coefficients and `lam` satisfy the
  conditions of `isLeast_image_rootTangentBound` in the blocks of type `D^ℍ`.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §4.3, in particular Theorem 4.3.2 and Propositions 4.3.9 and 4.3.10.
-/

public section

open MulAction TauCeti Relation
open scoped Matrix

namespace TauCeti.ModPAbelianType

variable {A : Type*} [AddCommGroup A]

/-! ### Rows of a Cartan matrix along a path in the diagram -/

section Row

variable {κ : Type*} [Fintype κ] {C : Matrix κ κ ℤ} {c : κ → A}

/-- One step from `l` to `l'` along an edge of the diagram of `C`, where the row of `l` kills
`c`. -/
private def Step (C : Matrix κ κ ℤ) (c : κ → A) (l l' : κ) : Prop :=
  l ≠ l' ∧ C l l' ≠ 0 ∧ ∑ j, C l j • c j = 0

/-- If a row kills `c`, and `c` vanishes at all nodes met by the row except `l'`, then the term of
the row at `l'` vanishes too. -/
private theorem smul_eq_zero_of_row {l l' : κ} (h : ∑ j, C l j • c j = 0)
    (hc : ∀ j ≠ l', C l j ≠ 0 → c j = 0) : C l l' • c l' = 0 := by
  rwa [Fintype.sum_eq_single l' fun j hj ↦ ?_] at h
  by_cases h0 : C l j = 0
  · rw [h0, zero_smul]
  · rw [hc j hj h0, smul_zero]

/-- **Propagation along a path.** Let `S l` be sets of nodes such that a step from `l` to `l'`
enlarges the set at most by `l'`, and in that case `C l l' = -1` and the other nodes met by the row
of `l` lie in `S l`. If `c` vanishes on `S m`, then it vanishes on `S a` for every node `a` reached
from `m`. -/
private theorem eq_zero_of_reflTransGen (S : κ → Set κ)
    (hS : ∀ l l', l ≠ l' → C l l' ≠ 0 → ∀ j ∈ S l', j ∉ S l →
      j = l' ∧ C l l' = -1 ∧ ∀ i ≠ l', C l i ≠ 0 → i ∈ S l)
    {m a : κ} (hm : ∀ j ∈ S m, c j = 0) (h : ReflTransGen (Step C c) m a) :
    ∀ j ∈ S a, c j = 0 := by
  induction h with
  | refl => exact hm
  | @tail l l' _ hl ih =>
    obtain ⟨hne, hC, hrow⟩ := hl
    intro j hj
    by_cases hjl : j ∈ S l
    · exact ih j hjl
    obtain ⟨rfl, h1, h2⟩ := hS l l' hne hC j hj hjl
    simpa [h1] using smul_eq_zero_of_row hrow fun i hi hi' ↦ ih i (h2 i hi hi')

end Row

/-- Decide a statement on nodes of a diagram from the formula `h` for the entries of the matrix. -/
local macro "diagram_omega" h:ident : tactic =>
  `(tactic| (simp only [$h:ident, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Iic, Fin.ext_iff,
    Fin.le_def, ne_eq] at *; split_ifs at * <;> omega))

/-- In type `A` all nodes are test nodes. By the row of `m` for `x`, one of the neighbours of `m`
has a coefficient `≤ g`. So `c` vanishes there, and by the row of `m` for `c` also at the
other neighbour. -/
private theorem eq_zero_A {n : ℕ} {x : Fin n → ℤ} {c : Fin n → A} {g : ℤ} {m a : Fin n}
    (hc : ∀ i, x i ≤ g → c i = 0) (h1 : x m ≤ g)
    (h2 : a ≠ m → x m - (CartanMatrix.A n *ᵥ x) m ≤ g)
    (h : ReflTransGen (Step (CartanMatrix.A n) c) m a) : c a = 0 := by
  obtain rfl | ham := eq_or_ne a m
  · exact hc a h1
  have hrow : ∑ j, CartanMatrix.A n m j • c j = 0 := by
    obtain h | ⟨_, h, -⟩ := h.cases_head
    exacts [(ham h.symm).elim, h.2.2]
  have hA (i j : Fin n) := (chainEntry_eq_cartanMatrix_A i j).symm.trans (chainEntry_def i j)
  have hsum (i j : Fin n) (hi : (i : ℕ) + 1 = m) (hj : (m : ℕ) + 1 = j) : x i + x j ≤ 2 * g := by
    have hx := h2 ham
    rw [mulVec_apply_of_eq_chainBEntry (L := 0) fun s ↦ by
      rw [hA, chainBEntry_def, Int.cast_id]; split_ifs <;> omega] at hx
    have hi' : (⟨m - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp [← hi])
    have hj' : (⟨m + 1, hj ▸ j.isLt⟩ : Fin n) = j := Fin.ext hj
    rw [ite_eq_right (by omega), dite_eq_left (by omega), ite_eq_right (by omega), hi', hj'] at hx
    linarith
  have hnbr (j : Fin n) (hj : (j : ℕ) + 1 = m ∨ (m : ℕ) + 1 = j) : c j = 0 := by
    by_contra hcj
    have hxj : g < x j := lt_of_not_ge fun h ↦ hcj (hc j h)
    have h := smul_eq_zero_of_row hrow (l' := j) fun i hij hi ↦ hc i ?_
    · have h' : CartanMatrix.A n m j = -1 := by rw [hA]; split_ifs <;> omega
      exact hcj (by simpa [h'] using h)
    · obtain hi | hi | hi : i = m ∨ (i : ℕ) + 1 = m ∨ (m : ℕ) + 1 = i := by diagram_omega hA
      · exact hi ▸ h1
      · linarith [hsum i j hi (hj.resolve_left fun h ↦ hij (Fin.ext (by omega)))]
      · linarith [hsum j i (hj.resolve_right fun h ↦ hij (Fin.ext (by omega))) hi]
  -- `c` vanishes at `m`, at its neighbours, and at the nodes between `m` and the current node.
  refine eq_zero_of_reflTransGen (S := fun l : Fin n ↦ {j : Fin n | (m ≤ j ∧ j ≤ l) ∨
    (l ≤ j ∧ j ≤ m) ∨ (j : ℕ) + 1 = m ∨ (m : ℕ) + 1 = j}) ?_ ?_ h a ?_
  · refine fun l l' hne hl j hj hj' ↦ ⟨?_, ?_, fun i hi hi' ↦ ?_⟩ <;> diagram_omega hA
  · rintro j (hj | hj | hj)
    · exact (le_antisymm hj.1 hj.2) ▸ hc m h1
    · exact (le_antisymm hj.1 hj.2) ▸ hc m h1
    · exact hnbr j hj
  · exact (le_total m a).imp (⟨·, le_rfl⟩) fun h ↦ .inl ⟨le_rfl, h⟩

/-- In type `B` the path starts at the last node, and `c` vanishes from there to the current
node. -/
private theorem eq_zero_B {n : ℕ} {c : Fin n → A} {m a : Fin n} (hm : (m : ℕ) + 1 = n)
    (hc : c m = 0) (h : ReflTransGen (Step (CartanMatrix.B n) c) m a) : c a = 0 := by
  have hB (i j : Fin n) := (chainBEntry_eq_cartanMatrix_B i j).symm.trans (chainBEntry_def _ i j)
  refine eq_zero_of_reflTransGen (S := Set.Ici) ?_ (fun j hj ↦ ?_) h a Set.self_mem_Ici
  · refine fun l l' hne hl j hj hj' ↦ ⟨?_, ?_, fun i hi hi' ↦ ?_⟩ <;> diagram_omega hB
  · rwa [show j = m by simp only [Set.mem_Ici, Fin.le_def, Fin.ext_iff] at *; omega]

/-- In type `C` the path starts at the first node, and `c` vanishes from there to the current
node. -/
private theorem eq_zero_C {n : ℕ} {c : Fin n → A} {m a : Fin n} (hm : (m : ℕ) = 0)
    (hc : c m = 0) (h : ReflTransGen (Step (CartanMatrix.C n) c) m a) : c a = 0 := by
  have hC (i j : Fin n) : CartanMatrix.C n i j = if (j : ℕ) = i then 2 else
      if (j : ℕ) + 1 = i then (if (i : ℕ) = n - 1 then -2 else -1) else
      if (i : ℕ) + 1 = j then -1 else 0 := by
    rw [← CartanMatrix.B_transpose, Matrix.transpose_apply, ← chainBEntry_eq_cartanMatrix_B,
      chainBEntry_def]
  refine eq_zero_of_reflTransGen (S := Set.Iic) ?_ (fun j hj ↦ ?_) h a Set.self_mem_Iic
  · refine fun l l' hne hl j hj hj' ↦ ⟨?_, ?_, fun i hi hi' ↦ ?_⟩ <;> diagram_omega hC
  · rwa [show j = m by simp only [Set.mem_Iic, Fin.le_def, Fin.ext_iff] at *; omega]

section D

variable {n : ℕ} {x : Fin n → ℤ} {c : Fin n → A} {g : ℤ} {m a : Fin n}

/-- In type `D^ℝ` the path starts at one of the nodes `0`, `1` of the fork. The rows of these nodes
for `x` show that both have a coefficient `≤ g`. So `c` vanishes at both, and at all nodes up to the
current one. -/
private theorem eq_zero_DR (hn : 3 < n)
    (hx : ∀ i : Fin n, (i : ℕ) + 1 ≠ n → (CartanMatrix.D n *ᵥ x) i ≤ 0)
    (hc : ∀ i : Fin n, (i : ℕ) < 2 → x i ≤ g → c i = 0) (hm : (m : ℕ) < 2) (h1 : x m ≤ g)
    (h2 : a ≠ m → x m - (CartanMatrix.D n *ᵥ x) m ≤ g)
    (h : ReflTransGen (Step (CartanMatrix.D n) c) m a) : c a = 0 := by
  obtain rfl | ham := eq_or_ne a m
  · exact hc a hm h1
  have hxm := h2 ham
  rw [cartanMatrix_D_mulVec_of_lt_two x hm (by omega)] at hxm
  refine eq_zero_of_reflTransGen (S := fun l : Fin n ↦ {j : Fin n | j ≤ l ∨ (j : ℕ) < 2}) ?_
    (fun j hj ↦ ?_) h a (.inl le_rfl)
  · refine fun l l' hne hl j hj hj' ↦ ⟨?_, ?_, fun i hi hi' ↦ ?_⟩ <;>
      diagram_omega cartanMatrix_D_apply
  · have hj2 : (j : ℕ) < 2 := by simp only [Set.mem_ofPred_eq, Fin.le_def] at hj; omega
    have hxj := hx j (by omega)
    rw [cartanMatrix_D_mulVec_of_lt_two x hj2 (by omega)] at hxj
    exact hc j hj2 (by linarith)

/-- In type `D` all edges are simple. So if a nontrivial path ends at `a`, and `c` vanishes at all
other nodes, then the row of the last step shows that `c` vanishes at `a` too. -/
private theorem eq_zero_D_of_forall_ne (ham : a ≠ m) (hc : ∀ i ≠ a, c i = 0)
    (h : ReflTransGen (Step (CartanMatrix.D n) c) m a) : c a = 0 := by
  obtain h | ⟨l, -, hne, hl, hrow⟩ := h.cases_tail
  · exact (ham h).elim
  have hla : CartanMatrix.D n l a = -1 := by diagram_omega cartanMatrix_D_apply
  simpa [hla] using smul_eq_zero_of_row hrow fun i hi _ ↦ hc i hi

/-- In type `D^ℍ`, let `x` be nonnegative with `x 2 ≤ 2 g`. The differences `x i - x (i + 1)` do not
increase along the chain, so from the node `3` on they are at most `g`. If this implies that
`c i = c (i + 1)`, then `c` vanishes from the last node down to the node `3`. -/
private theorem eq_zero_DH_of_three_le
    (hx : ∀ i : Fin n, 2 ≤ (i : ℕ) → (CartanMatrix.D n *ᵥ x) i ≤ 0)
    (h0 : ∀ i, 0 ≤ x i) (hlast : ∀ i : Fin n, (i : ℕ) + 1 = n → x i ≤ g → c i = 0)
    (hE : ∀ i j : Fin n, 3 ≤ (i : ℕ) → (i : ℕ) + 1 = j → x i - x j ≤ g → c i = c j)
    (hx2 : ∀ i : Fin n, (i : ℕ) = 2 → x i ≤ 2 * g) (j : Fin n) (hj : 3 ≤ (j : ℕ)) : c j = 0 := by
  -- Extend `x` by zero.
  obtain ⟨y, hy, hyn⟩ : ∃ y : ℕ → ℤ, (∀ i : Fin n, x i = y i) ∧ ∀ i, n ≤ i → y i = 0 :=
    ⟨fun i ↦ if h : i < n then x ⟨i, h⟩ else 0, fun i ↦ by simp,
      fun i hi ↦ dite_eq_right hi.not_gt⟩
  have hy0 (i : ℕ) : 0 ≤ y i := by
    obtain hi | hi := lt_or_ge i n
    exacts [hy ⟨i, hi⟩ ▸ h0 _, (hyn i hi).ge]
  have row (i : ℕ) (hi : i + 3 < n) : y (i + 3) - y (i + 4) ≤ y (i + 2) - y (i + 3) := by
    have := hx ⟨i + 3, hi⟩ (by simp)
    rw [cartanMatrix_D_mulVec_add_three x hi] at this
    simp only [hy] at this
    split_ifs at this with h4
    · linarith
    · linarith [hyn (i + 4) (by omega)]
  have hstep (i : ℕ) (hi : i + 3 < n) : y (i + 3) - y (i + 4) ≤ g := by
    induction i with
    | zero =>
      have h2 := hx2 ⟨2, by omega⟩ rfl
      rw [hy] at h2
      linarith [row 0 hi, hy0 4]
    | succ i ih => exact (row (i + 1) hi).trans (ih (by omega))
  have hchain (k i : ℕ) (hk : i + 3 + k + 1 = n) : c ⟨i + 3, by omega⟩ = 0 := by
    have hi := hstep i (by omega)
    induction k generalizing i with
    | zero => exact hlast _ hk (by rw [hy]; linarith [hyn (i + 4) (by omega)])
    | succ k ih =>
      rw [hE _ ⟨i + 1 + 3, by omega⟩ (by simp) (by simp)
        (by simpa only [hy, add_right_comm i 1 3] using hi)]
      exact ih (i + 1) (by omega) (hstep (i + 1) (by omega))
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' hj
  exact (Fin.ext hi : j = ⟨i + 3, by omega⟩) ▸ hchain (n - 1 - j) i (by omega)

/-- In type `D^ℍ`, consider a path that starts at one of the nodes `0`, `1` of the fork. The entry
of `c` at the branch node `2` vanishes by the row of the starting node, and the entry at the other
node of the fork by the row of the branch node. -/
private theorem eq_zero_DH_of_fork (hn : 3 < n)
    (hx : ∀ i : Fin n, 2 ≤ (i : ℕ) → (CartanMatrix.D n *ᵥ x) i ≤ 0)
    (h0 : ∀ i, 0 ≤ x i) (hlast : ∀ i : Fin n, (i : ℕ) + 1 = n → x i ≤ g → c i = 0)
    (hE : ∀ i j : Fin n, 3 ≤ (i : ℕ) → (i : ℕ) + 1 = j → x i - x j ≤ g → c i = c j)
    (hm : (m : ℕ) < 2) (hcm : c m = 0) (h1 : x m ≤ g)
    (h2 : a ≠ m → x m - (CartanMatrix.D n *ᵥ x) m ≤ g)
    (h : ReflTransGen (Step (CartanMatrix.D n) c) m a) : c a = 0 := by
  obtain rfl | ham := eq_or_ne a m
  · exact hcm
  have h3 := eq_zero_DH_of_three_le hx h0 hlast hE fun i hi ↦ by
    have hx2 := h2 ham
    rw [cartanMatrix_D_mulVec_of_lt_two x hm (by omega),
      show (⟨2, by omega⟩ : Fin n) = i from Fin.ext hi.symm] at hx2
    linarith
  have hc2 (j : Fin n) (hj : (j : ℕ) = 2) : c j = 0 := by
    obtain h | ⟨l, ⟨-, -, hrow⟩, -⟩ := h.cases_head
    · exact (ham h.symm).elim
    have hD : CartanMatrix.D n m j = -1 := by
      rw [cartanMatrix_D_apply]
      split_ifs <;> omega
    have := smul_eq_zero_of_row hrow (l' := j) fun i hij hi ↦ ?_
    · simpa [hD] using this
    · rw [cartanMatrix_D_apply] at hi
      have hij' := Fin.val_ne_of_ne hij
      exact (Fin.ext (by split_ifs at hi <;> omega) : i = m) ▸ hcm
  obtain ha | ha | ha : 3 ≤ (a : ℕ) ∨ (a : ℕ) = 2 ∨ (a : ℕ) < 2 := by omega
  · exact h3 a ha
  · exact hc2 a ha
  refine eq_zero_D_of_forall_ne ham (fun i hia ↦ ?_) h
  obtain hi | hi | hi : 3 ≤ (i : ℕ) ∨ (i : ℕ) = 2 ∨ i = m := by
    simp only [Fin.ext_iff, ne_eq] at *
    omega
  exacts [h3 i hi, hc2 i hi, hi ▸ hcm]

/-- In type `D^ℍ`, consider a path that starts at the last node. Then `c` vanishes from there to the
current node, as long as that is not a node of the fork. -/
private theorem eq_zero_DH_of_last (hm : (m : ℕ) + 1 = n) (hcm : c m = 0)
    (h : ReflTransGen (Step (CartanMatrix.D n) c) m a) (j : Fin n) (haj : a ≤ j)
    (hj : 2 ≤ (j : ℕ)) : c j = 0 := by
  refine eq_zero_of_reflTransGen (S := fun l : Fin n ↦ {j : Fin n | l ≤ j ∧ 2 ≤ (j : ℕ)}) ?_
    (fun j hj ↦ ?_) h j ⟨haj, hj⟩
  · refine fun l l' hne hl j hj hj' ↦ ⟨?_, ?_, fun i hi hi' ↦ ?_⟩ <;>
      diagram_omega cartanMatrix_D_apply
  · rwa [show j = m by simp only [Set.mem_ofPred_eq, Fin.le_def, Fin.ext_iff] at *; omega]

/-- In type `D^ℍ`, a path from the last node to a node of the fork passes through the branch node,
whose row says that the two entries of `c` at the fork are opposite. If moreover the row of one of
these two nodes kills `c`, then twice the entry vanishes there. -/
private theorem eq_zero_DH_of_last_of_lt_two (hn : 3 < n) (htwo : ∀ x : A, 2 • x = 0 → x = 0)
    (hm : (m : ℕ) + 1 = n) (hcm : c m = 0) (ha : (a : ℕ) < 2) {s : Fin n} (hs : (s : ℕ) < 2)
    (hrow : ∑ j, CartanMatrix.D n s j • c j = 0)
    (h : ReflTransGen (Step (CartanMatrix.D n) c) m a) : c a = 0 := by
  have hc (j : Fin n) (hj : 2 ≤ (j : ℕ)) : c j = 0 :=
    eq_zero_DH_of_last hm hcm h j (by simp only [Fin.le_def]; omega) hj
  have hcs : c s = 0 := by
    refine htwo _ ?_
    have := smul_eq_zero_of_row hrow (l' := s) fun j hj hj' ↦ hc j ?_
    · simpa [CartanMatrix.D_diag, ofNat_smul_eq_nsmul] using this
    · diagram_omega cartanMatrix_D_apply
  obtain rfl | has := eq_or_ne a s
  · exact hcs
  refine eq_zero_D_of_forall_ne (by rintro rfl; omega) (fun i hia ↦ ?_) h
  by_cases hi : 2 ≤ (i : ℕ)
  · exact hc i hi
  · obtain rfl : i = s := by
      simp only [Fin.ext_iff, ne_eq] at *
      omega
    exact hcs

end D

/-- **Propagation from a test node, in all types.** Let `x` be a nonnegative vector whose product
with the Cartan matrix is nonpositive outside the nodes of the family, and suppose that `c` vanishes
at the test nodes `i` with `x i ≤ g`. Consider a path of rows killing `c` from a test node `m` to
`a`, where `x m ≤ g`, and also `x m - (C x) m ≤ g` unless `a = m`. Then `c a = 0`, if in type `D^ℍ`
the hypotheses `hE` and `hfork` hold. -/
private theorem eq_zero_of_reflTransGen_step (t : ModPAbelianType) (ht : t.dynkinType.Valid)
    {x : Fin t.dynkinType.rank → ℤ} {c : Fin t.dynkinType.rank → A} {g : ℤ}
    {m a : Fin t.dynkinType.rank}
    (hx : ∀ i ∉ t.cocharacterNodes, (t.dynkinType.cartanMatrix *ᵥ x) i ≤ 0) (h0 : ∀ i, 0 ≤ x i)
    (hc : ∀ i ∈ t.testNodes, x i ≤ g → c i = 0) (hm : m ∈ t.testNodes) (h1 : x m ≤ g)
    (h2 : a ≠ m → x m - (t.dynkinType.cartanMatrix *ᵥ x) m ≤ g)
    (hE : ∀ n, t = DH n → ∀ i j : Fin t.dynkinType.rank, 3 ≤ (i : ℕ) → (i : ℕ) + 1 = j →
      x i - x j ≤ g → c i = c j)
    (hfork : ∀ n, t = DH n → (m : ℕ) + 1 = n → (a : ℕ) < 2 → (∀ x : A, 2 • x = 0 → x = 0) ∧
      ∃ s : Fin t.dynkinType.rank, (s : ℕ) < 2 ∧ ∑ j, t.dynkinType.cartanMatrix s j • c j = 0)
    (h : ReflTransGen (Step t.dynkinType.cartanMatrix c) m a) : c a = 0 := by
  cases t with
  | A n =>
    simp only [dynkinType_A, DynkinType.cartanMatrix_A] at h h2
    exact eq_zero_A (fun i ↦ hc i mem_testNodes_A) h1 h2 h
  | B n =>
    simp only [dynkinType_B, DynkinType.cartanMatrix_B] at h
    exact eq_zero_B (mem_testNodes_B.mp hm) (hc m hm h1) h
  | C n =>
    simp only [dynkinType_C, DynkinType.cartanMatrix_C] at h
    exact eq_zero_C (mem_testNodes_C.mp hm) (hc m hm h1) h
  | DR n =>
    simp only [dynkinType_DR, DynkinType.cartanMatrix_D, DynkinType.valid_D] at h h2 hx ht
    exact eq_zero_DR ht (fun i hi ↦ hx i (mem_cocharacterNodes_DR.not.mpr hi))
      (fun i hi ↦ hc i (mem_testNodes_DR.mpr hi)) (mem_testNodes_DR.mp hm) h1 h2 h
  | DH n =>
    simp only [dynkinType_DH, DynkinType.cartanMatrix_D, DynkinType.valid_D] at h h2 hx ht hfork
    obtain hm' | hm' := mem_testNodes_DH.mp hm
    · exact eq_zero_DH_of_fork ht
        (fun i hi ↦ hx i (mem_cocharacterNodes_DH.not.mpr (Nat.not_lt.mpr hi))) h0
        (fun i hi ↦ hc i (mem_testNodes_DH.mpr (.inr hi))) (hE n rfl) hm' (hc m hm h1) h1 h2 h
    · by_cases ha : (a : ℕ) < 2
      · obtain ⟨htwo, s, hs, hrow⟩ := hfork n rfl hm' ha
        exact eq_zero_DH_of_last_of_lt_two ht htwo hm' (hc m hm h1) ha hs hrow h
      · exact eq_zero_DH_of_last hm' (hc m hm h1) h a le_rfl (not_lt.mp ha)

private theorem mem_cocharacterNodes_of_eq_DH {t : ModPAbelianType} {n : ℕ} (h : t = DH n)
    {i : Fin t.dynkinType.rank} : i ∈ t.cocharacterNodes ↔ (i : ℕ) < 2 := by
  subst h
  exact mem_cocharacterNodes_DH

private theorem mem_testNodes_of_eq_DH {t : ModPAbelianType} {n : ℕ} (h : t = DH n)
    {i : Fin t.dynkinType.rank} : i ∈ t.testNodes ↔ (i : ℕ) < 2 ∨ (i : ℕ) + 1 = n := by
  subst h
  exact mem_testNodes_DH

private theorem cartanMatrix_of_eq_DH {t : ModPAbelianType} {n : ℕ} (h : t = DH n)
    (i j : Fin t.dynkinType.rank) : t.dynkinType.cartanMatrix i j =
      if i = j then 2 else if ¬ n ≤ 2 ∧ ((i.val = 2 ∧ j.val < 2) ∨ (j.val = 2 ∧ i.val < 2) ∨
        (i.val + 1 = j.val ∧ 2 ≤ i.val) ∨ (j.val + 1 = i.val ∧ 2 ≤ j.val)) then -1 else 0 := by
  subst h
  simp only [dynkinType_DH, DynkinType.cartanMatrix_D]
  exact cartanMatrix_D_apply _ _

end TauCeti.ModPAbelianType

namespace RootPairing.Base

variable {ι X Y κ A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
  {P : RootPairing ι ℤ X Y} {b : P.Base}

/-! ### The weights in the orbit of a minuscule fundamental weight -/

section Orbit

variable [Finite ι] {ω : X} {lam : Y} {m : b.support} {c : b.support → A} {g : ℤ}

/-- Let `ω` be a minuscule fundamental weight at `m`, and suppose that `dχ(H) = 0` for all weights
`χ` in its orbit with `⟨χ, lam⟩ ≥ g`. If one of these weights pairs to `1` with `α_a^∨`, then the
simple roots by which it is raised to `ω` contain a path in the diagram from `m` to `a`, and
`dα(H) = 0` for each root `α` on this path except possibly `α_a`. -/
private theorem reflTransGen_step_of_coroot'_eq_one (hmin : P.IsMinuscule ω)
    (hdom : ω ∈ dominantChamber P b) (hωm : ∀ j : b.support, m ≠ j → P.coroot' j ω = 0)
    (hlam : lam ∈ dominantChamber P.flip b.flip)
    (H : ∀ χ ∈ orbit P.weylGroup ω, g ≤ P.toLinearMap χ lam → b.cartanDifferential c χ = 0)
    {v : X} (hv : v ∈ orbit P.weylGroup ω) (hvg : g ≤ P.toLinearMap v lam) {a : b.support}
    (ha : P.coroot' a v = 1) : ReflTransGen (ModPAbelianType.Step b.cartanMatrix c) m a := by
  revert a hvg
  refine hmin.orbit_induction hdom (fun _ a ha ↦ ?_) (fun y hy i hi hyi ih hyg a ha ↦ ?_) hv
  · obtain rfl | h := eq_or_ne m a
    · rfl
    · exact absurd ((hωm a h).symm.trans ha) zero_ne_one
  have hyg' : g ≤ P.toLinearMap (y + P.root i) lam := by
    rw [map_add, LinearMap.add_apply]
    exact hyg.trans (le_add_of_nonneg_right ((mem_dominantChamber_flip_iff _ _ _).mp hlam i hi))
  have hrow : ∑ j, b.cartanMatrix ⟨i, hi⟩ j • c j = 0 := by
    rw [← cartanDifferential_root, ← add_sub_cancel_left y (P.root i), map_sub,
      H _ (add_root_mem_orbit_weylGroup hy hyi) hyg', H y hy hyg, sub_zero]
  have hia : (⟨i, hi⟩ : b.support) ≠ a := by
    rintro rfl
    exact absurd (hyi.symm.trans ha) (by norm_num)
  by_cases h0 : b.cartanMatrix ⟨i, hi⟩ a = 0
  · exact ih hyg' (by rw [map_add, ha, b.root_coroot'_eq_cartanMatrix ⟨i, hi⟩,
      h0, Int.cast_zero, add_zero])
  · refine (ih hyg' (a := ⟨i, hi⟩) ?_).tail ⟨hia, h0, hrow⟩
    rw [map_add, hyi, root_coroot'_eq_pairing, pairing_same]
    norm_num

end Orbit

namespace ModPAbelianLabelling

variable (L : b.ModPAbelianLabelling κ) {ω : b.support → X} {μ lam : Y} {c : b.support → A} {g : ℤ}

/-- The differential of the test weight at a test node reads off the coefficient at that node. -/
theorem IsMinusculeTestFamily.cartanDifferential_eq {L : b.ModPAbelianLabelling κ}
    (hω : L.IsMinusculeTestFamily ω) (c : b.support → A) {i : b.support} (hi : i ∈ L.testNodes) :
    b.cartanDifferential c (ω i) = c i := by
  rw [Base.cartanDifferential_apply, Fintype.sum_eq_single i fun j hj ↦ by
    rw [hω.coroot'_of_ne hi hj.symm, zero_smul], hω.coroot'_self hi, one_smul]

/-- A path of rows killing `c` stays in one block of the labelling. -/
private theorem exists_reflTransGen_step_node_symm {k : κ} {m : Fin (L.type k).dynkinType.rank}
    {a : b.support}
    (h : ReflTransGen (ModPAbelianType.Step b.cartanMatrix c) (L.node.symm ⟨k, m⟩) a) :
    ∃ a', a = L.node.symm ⟨k, a'⟩ ∧ ReflTransGen
      (ModPAbelianType.Step (L.type k).dynkinType.cartanMatrix fun j ↦ c (L.node.symm ⟨k, j⟩))
      m a' := by
  induction h with
  | refl => exact ⟨m, rfl, .refl⟩
  | @tail _ a _ h ih =>
    obtain ⟨l, rfl, hl⟩ := ih
    obtain ⟨hne, hC, hrow⟩ := h
    obtain ⟨⟨k', a'⟩, rfl⟩ := L.node.symm.surjective a
    obtain rfl : k = k' := by
      by_contra hk
      exact hC (L.cartanMatrix_node_symm_of_ne hk l a')
    refine ⟨a', rfl, hl.tail ⟨fun h ↦ hne (h ▸ rfl), by rwa [L.cartanMatrix_node_symm] at hC, ?_⟩⟩
    rwa [← L.sum_cartanMatrix_node_symm_smul]

/-- The differential of a weight that pairs to `1` and `-1` with two simple coroots in one block,
and to `0` with the others. -/
private theorem cartanDifferential_eq_sub {k : κ} {χ : X} (c : b.support → A)
    {i j : Fin (L.type k).dynkinType.rank} (hij : (i : ℕ) + 1 = j)
    (h0 : ∀ l ≠ k, ∀ j, P.coroot' (L.node.symm ⟨l, j⟩) χ = 0)
    (hk : ∀ j : Fin (L.type k).dynkinType.rank, P.coroot' (L.node.symm ⟨k, j⟩) χ =
      (if (j : ℕ) = i then 1 else 0) - if (j : ℕ) = i + 1 then 1 else 0) :
    b.cartanDifferential c χ = c (L.node.symm ⟨k, i⟩) - c (L.node.symm ⟨k, j⟩) := by
  rw [cartanDifferential_apply, L.sum_eq_sum_node_symm fun l hl j ↦ by rw [h0 l hl, zero_smul]]
  simp [hk, hij, ← Fin.ext_iff, sub_smul]

/-! ### The vector representation in type `D^ℍ`

The test weight at the last node of a block of type `D^ℍ` is the highest weight of the vector
representation. In the usual coordinates its orbit consists of the weights `± eᵢ`. -/

section DH

variable {k : κ} {n : ℕ} (hk : L.type k = .DH n) {m : Fin (L.type k).dynkinType.rank}
  (hmt : L.node.symm ⟨k, m⟩ ∈ L.testNodes) (hm : (m : ℕ) + 1 = n)

include hk hmt hm

/-- The pairings of `± eᵢ` with the two simple coroots at the fork have the same parity. -/
private theorem even_coroot'_add_coroot' [Finite ι] (hn : 3 < n)
    (hω : L.IsMinusculeTestFamily ω) {i j : Fin (L.type k).dynkinType.rank} (hi : (i : ℕ) < 2)
    (hj : (j : ℕ) < 2) {v : X} (hv : v ∈ orbit P.weylGroup (ω (L.node.symm ⟨k, m⟩))) :
    Even (P.coroot' (L.node.symm ⟨k, i⟩) v + P.coroot' (L.node.symm ⟨k, j⟩) v) := by
  have hne (i : Fin (L.type k).dynkinType.rank) (hi : (i : ℕ) < 2) :
      P.coroot' (L.node.symm ⟨k, i⟩) (ω (L.node.symm ⟨k, m⟩)) = 0 :=
    hω.coroot'_of_ne hmt (by simp [Fin.ext_iff]; omega)
  refine (hω.isMinuscule hmt).orbit_induction (hω.mem_dominantChamber hmt) ?_
    (fun y _ l hl _ ih ↦ ?_) hv
  · rw [hne i hi, hne j hj]
    exact Even.zero
  have hroot : Even (P.coroot' (L.node.symm ⟨k, i⟩) (P.root l) +
      P.coroot' (L.node.symm ⟨k, j⟩) (P.root l)) := by
    obtain ⟨⟨k', l'⟩, h⟩ := L.node.symm.surjective ⟨l, hl⟩
    obtain rfl : l = L.node.symm ⟨k', l'⟩ := congr_arg Subtype.val h.symm
    simp only [root_coroot'_eq_cartanMatrix, Int.cast_id]
    obtain rfl | hkk := eq_or_ne k' k
    · rw [L.cartanMatrix_node_symm, L.cartanMatrix_node_symm,
        ModPAbelianType.cartanMatrix_of_eq_DH hk, ModPAbelianType.cartanMatrix_of_eq_DH hk]
      split_ifs <;> first | omega | decide
    · rw [L.cartanMatrix_node_symm_of_ne hkk, L.cartanMatrix_node_symm_of_ne hkk]
      exact Even.zero
  rw [map_add, map_add, add_add_add_comm] at ih
  exact (Int.even_add.mp ih).mpr hroot

/-- For each node `q ≥ 3` the orbit contains a weight that pairs to `1` with the simple coroot at
`q`, to `-1` with the one at `q + 1`, if there is one, and to `0` with the others. It is obtained
from the highest weight by subtracting the simple roots at the nodes after `q`, and `μ` vanishes on
these. -/
private theorem exists_mem_orbit_coroot'_eq_sub (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) (p q : ℕ) (hpq : q + p + 1 = n) (hq : 3 ≤ q) :
    ∃ χ ∈ orbit P.weylGroup (ω (L.node.symm ⟨k, m⟩)),
      P.toLinearMap χ μ = P.toLinearMap (ω (L.node.symm ⟨k, m⟩)) μ ∧
      (∀ l ≠ k, ∀ j, P.coroot' (L.node.symm ⟨l, j⟩) χ = 0) ∧
      ∀ j : Fin (L.type k).dynkinType.rank, P.coroot' (L.node.symm ⟨k, j⟩) χ =
        (if (j : ℕ) = q then 1 else 0) - if (j : ℕ) = q + 1 then 1 else 0 := by
  induction p generalizing q with
  | zero =>
    refine ⟨_, mem_orbit_self _, rfl, fun l hl j ↦ hω.coroot'_of_ne hmt (by simp [hl.symm]),
      fun j ↦ ?_⟩
    obtain rfl | hj := eq_or_ne j m
    · rw [hω.coroot'_self hmt, ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
    · have hj' := Fin.val_ne_of_ne hj
      have hr : (L.type k).dynkinType.rank = n := by simp [hk]
      rw [hω.coroot'_of_ne hmt (by simpa using hj.symm), ite_eq_right (by omega),
        ite_eq_right (by omega), sub_zero]
  | succ p ih =>
    obtain ⟨χ, hχ, hχμ, hχ0, hχk⟩ := ih (q + 1) (by omega) (by omega)
    let i : Fin (L.type k).dynkinType.rank := ⟨q + 1, by omega⟩
    have hi : (i : ℕ) = q + 1 := rfl
    have hiμ : P.root' (L.node.symm ⟨k, i⟩) μ = 0 := by
      refine (L.mem_modPAbelianCoweights.mp hμ).2 _ (L.node_symm_mem_cocharacterNodes.not.mpr ?_)
      rw [ModPAbelianType.mem_cocharacterNodes_of_eq_DH hk]
      omega
    refine ⟨χ - P.root (L.node.symm ⟨k, i⟩), sub_root_mem_orbit_weylGroup hχ ?_, ?_,
      fun l hl j ↦ ?_, fun j ↦ ?_⟩
    · simp [hχk, hi]
    · rw [map_sub, LinearMap.sub_apply, hχμ]
      exact sub_eq_self.mpr hiμ
    · rw [map_sub, hχ0 l hl, root_coroot'_eq_cartanMatrix, L.cartanMatrix_node_symm_of_ne hl.symm,
        Int.cast_zero, sub_zero]
    · rw [map_sub, hχk, root_coroot'_eq_cartanMatrix, Int.cast_id, L.cartanMatrix_node_symm,
        ModPAbelianType.cartanMatrix_of_eq_DH hk, hi]
      split_ifs <;> omega

/-- The weights of `RootPairing.Base.ModPAbelianLabelling.exists_mem_orbit_coroot'_eq_sub` have the
differentials `cᵢ - cᵢ₊₁` and the gaps `xᵢ - xᵢ₊₁`, where `x` lists the coefficients of `μ - lam` in
the simple coroots. So `cᵢ = cᵢ₊₁` if such a gap is at most `g`. -/
private theorem apply_eq_apply_of_sub_le (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) {x : b.support → ℤ}
    (hx : ∀ χ, b.cartanDifferential x χ = P.toLinearMap χ μ - P.toLinearMap χ lam)
    (H : ∀ i ∈ L.testNodes, ∀ χ ∈ orbit P.weylGroup (ω i),
      P.toLinearMap (ω i) μ - P.toLinearMap χ lam ≤ g → b.cartanDifferential c χ = 0)
    {i j : Fin (L.type k).dynkinType.rank} (hi : 3 ≤ (i : ℕ)) (hij : (i : ℕ) + 1 = j)
    (hg : x (L.node.symm ⟨k, i⟩) - x (L.node.symm ⟨k, j⟩) ≤ g) :
    c (L.node.symm ⟨k, i⟩) = c (L.node.symm ⟨k, j⟩) := by
  have hr : (L.type k).dynkinType.rank = n := by simp [hk]
  obtain ⟨χ, hχ, hχμ, hχ0, hχk⟩ :=
    L.exists_mem_orbit_coroot'_eq_sub hk hmt hm hω hμ (n - 1 - i) i (by omega) hi
  have h := H _ hmt χ hχ
    (by rwa [← hχμ, ← hx, L.cartanDifferential_eq_sub x hij hχ0 hχk])
  rwa [L.cartanDifferential_eq_sub c hij hχ0 hχk, sub_eq_zero] at h

/-- Let `v = ± eᵢ` be a weight of gap at most `g` that does not vanish on the simple coroots at the
fork. If `lam` vanishes on the simple root `α_f` at a node `f` of the fork, then the reflection of
`v` in `α_f` has the same gap, so `dα_f(H) = 0`. -/
private theorem sum_cartanMatrix_smul_eq_zero_of_fork [Finite ι] (hn : 3 < n)
    (hω : L.IsMinusculeTestFamily ω)
    (H : ∀ i ∈ L.testNodes, ∀ χ ∈ orbit P.weylGroup (ω i),
      P.toLinearMap (ω i) μ - P.toLinearMap χ lam ≤ g → b.cartanDifferential c χ = 0)
    {v : X} (hv : v ∈ orbit P.weylGroup (ω (L.node.symm ⟨k, m⟩)))
    (hvg : P.toLinearMap (ω (L.node.symm ⟨k, m⟩)) μ - P.toLinearMap v lam ≤ g)
    {a f : Fin (L.type k).dynkinType.rank} (ha2 : (a : ℕ) < 2)
    (ha : P.coroot' (L.node.symm ⟨k, a⟩) v = 1) (hf : (f : ℕ) < 2)
    (hflam : P.root' (L.node.symm ⟨k, f⟩) lam = 0) :
    ∑ j, (L.type k).dynkinType.cartanMatrix f j • c (L.node.symm ⟨k, j⟩) = 0 := by
  have heven := L.even_coroot'_add_coroot' hk hmt hm hn hω hf ha2 hv
  have habs := abs_le.mp (isMinuscule_iff.mp ((hω.isMinuscule hmt).of_mem_orbit hv)
    (L.node.symm ⟨k, f⟩))
  rw [ha] at heven
  have hf1 : P.coroot' (L.node.symm ⟨k, f⟩) v = 1 ∨
      P.coroot' (L.node.symm ⟨k, f⟩) v = -1 := by
    grind
  have hv0 := H _ hmt v hv hvg
  rw [← L.sum_cartanMatrix_node_symm_smul, ← cartanDifferential_root]
  obtain hf1 | hf1 := hf1
  · have hgap : P.toLinearMap (v - P.root (L.node.symm ⟨k, f⟩)) lam = P.toLinearMap v lam := by
      rw [map_sub, LinearMap.sub_apply]
      exact sub_eq_self.mpr hflam
    simpa [hv0] using H _ hmt _ (sub_root_mem_orbit_weylGroup hv hf1) (hgap ▸ hvg)
  · have hgap : P.toLinearMap (v + P.root (L.node.symm ⟨k, f⟩)) lam = P.toLinearMap v lam := by
      rw [map_add, LinearMap.add_apply]
      exact add_eq_left.mpr hflam
    simpa [hv0] using H _ hmt _ (add_root_mem_orbit_weylGroup hv hf1) (hgap ▸ hvg)

end DH

variable [Finite ι]

/-- **The coefficients that no weight of small gap detects.** Suppose that `dχ(H) = 0` for all
weights `χ` of gap at most `g`, and that one of these weights pairs to `1` with `α_a^∨`. Then
`c_a = 0`. The extra hypotheses in type `D^ℍ` are only needed if `a` is a node of the fork. -/
private theorem eq_zero_of_forall_cartanDifferential_eq_zero
    (hω : L.IsMinusculeTestFamily ω) (hμ : μ ∈ L.modPAbelianCoweights)
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hle : P.flip.rootLE b.flip lam μ)
    {i a : b.support} (hD : ∀ k n (j : Fin (L.type k).dynkinType.rank), L.type k = .DH n →
      (j : ℕ) < 2 → a = L.node.symm ⟨k, j⟩ →
      (∀ x : A, 2 • x = 0 → x = 0) ∧ ∃ i : Fin (L.type k).dynkinType.rank,
        (i : ℕ) < 2 ∧ P.root' (L.node.symm ⟨k, i⟩) lam = 0)
    (H : ∀ i ∈ L.testNodes, ∀ χ ∈ orbit P.weylGroup (ω i),
      P.toLinearMap (ω i) μ - P.toLinearMap χ lam ≤ g → b.cartanDifferential c χ = 0)
    (hi : i ∈ L.testNodes) {v : X} (hv : v ∈ orbit P.weylGroup (ω i))
    (hvg : P.toLinearMap (ω i) μ - P.toLinearMap v lam ≤ g) (ha : P.coroot' a v = 1) :
    c a = 0 := by
  have hne (j : b.support) (hij : i ≠ j) : P.coroot' j (ω i) = 0 := hω.coroot'_of_ne hi hij
  -- The coefficients `x` of `μ - lam` in the simple coroots compute the pairings with `μ - lam`.
  obtain ⟨x, hx⟩ := b.mem_corootSpan_int_iff_exists.mp
    (P.rootSpan_flip ℤ ▸ P.flip.sub_mem_rootSpan_of_rootLE b.flip hle)
  have hxd (χ : X) : b.cartanDifferential x χ = P.toLinearMap χ μ - P.toLinearMap χ lam := by
    rw [cartanDifferential_eq_toLinearMap, ← hx, map_sub]
  have hrow (j : b.support) : (b.cartanMatrix *ᵥ x) j = P.root' j μ - P.root' j lam := by
    rw [← map_sub, hx, b.root'_sum_zsmul_coroot, Int.cast_id]
  have hwalk := reflTransGen_step_of_coroot'_eq_one (hω.isMinuscule hi)
    (hω.mem_dominantChamber hi) hne hlam (g := P.toLinearMap (ω i) μ - g)
    (fun χ hχ h ↦ H i hi χ hχ (by linarith)) hv (by linarith) ha
  have hxm := (hω.cartanDifferential_eq x hi).symm.trans (hxd _)
  have hx1 : v = ω i ∨ x i + P.root' i lam ≤ g := or_iff_not_imp_left.mpr fun h ↦ by
    obtain ⟨j, hj, hj1, hjle⟩ := (hω.isMinuscule hi).exists_toLinearMap_le_sub_of_mem_orbit_of_ne
      (hω.mem_dominantChamber hi) hlam hv h
    obtain rfl : i = ⟨j, hj⟩ := by
      by_contra hij
      exact zero_ne_one ((hne _ hij).symm.trans hj1)
    linarith
  obtain ⟨⟨k, m⟩, rfl⟩ := L.node.symm.surjective i
  obtain ⟨a, rfl, hwalk'⟩ := L.exists_reflTransGen_step_node_symm hwalk
  refine (L.type k).eq_zero_of_reflTransGen_step (L.valid k)
    (x := fun j ↦ x (L.node.symm ⟨k, j⟩)) (c := fun j ↦ c (L.node.symm ⟨k, j⟩)) (g := g)
    (fun j hj ↦ ?_) (fun j ↦ (P.rootLE_flip_iff_forall_nonneg_of_sub_eq b hx).mp hle _)
    (fun j hj hjg ↦ ?_) (L.node_symm_mem_testNodes.mp hi) ?_
    (fun ham ↦ ?_) (fun n hn j j' hj hjj' hjg ↦ ?_) (fun n hn hm ha2 ↦ ?_) hwalk'
  · rw [← L.cartanMatrix_mulVec_node_symm, hrow]
    exact sub_nonpos.mpr <| root'_le_root'_of_notMem_cocharacterNodes hμ hlam
      (L.node_symm_mem_cocharacterNodes.not.mpr hj)
  · have hj' := L.node_symm_mem_testNodes.mpr hj
    rw [← hω.cartanDifferential_eq c hj']
    exact H _ hj' _ (mem_orbit_self _) (by rwa [← hxd, hω.cartanDifferential_eq x hj'])
  · obtain rfl | hx1 := hx1
    · exact hxm.trans_le hvg
    · exact (le_add_of_nonneg_right ((mem_dominantChamber_flip_iff _ _ _).mp hlam _
        (L.node.symm ⟨k, m⟩).property)).trans hx1
  · rw [← L.cartanMatrix_mulVec_node_symm, hrow]
    obtain rfl | hx1 := hx1
    · exact (zero_ne_one ((hne _ (by simpa using ham.symm)).symm.trans ha)).elim
    · linarith [(L.mem_modPAbelianCoweights.mp hμ).1 (L.node.symm ⟨k, m⟩)]
  · have hr : (L.type k).dynkinType.rank = n := by simp [hn]
    have hl : ((⟨n - 1, by omega⟩ : Fin (L.type k).dynkinType.rank) : ℕ) + 1 = n := by grind
    exact L.apply_eq_apply_of_sub_le hn (L.node_symm_mem_testNodes.mpr
      ((ModPAbelianType.mem_testNodes_of_eq_DH hn).mpr (.inr hl))) hl hω hμ hxd H hj hjj' hjg
  · obtain ⟨htwo, f, hf, hflam⟩ := hD k n a hn ha2 rfl
    have hn4 : 4 ≤ n := by simpa [hn] using L.valid k
    exact ⟨htwo, f, hf,
      L.sum_cartanMatrix_smul_eq_zero_of_fork hn hi hm hn4 hω H hv hvg ha2 ha hf hflam⟩

/-! ### The Cartan bound -/

/-- **The Cartan bound** `l_H` of the test weights, for `H = ∑ᵢ cᵢ ⊗ αᵢ^∨`: the least gap
`⟨ωᵢ, μ⟩ - ⟨χ, lam⟩` of a weight `χ` in the Weyl orbit of a test weight `ωᵢ` with `dχ(H) ≠ 0`. For
`H = 0` there is no such weight, and the definition has no meaning. -/
noncomputable def cartanTangentBound (ω : b.support → X) (μ lam : Y) (c : b.support → A) : ℤ :=
  sInf (L.testGaps ω μ lam {χ | b.cartanDifferential c χ ≠ 0})

omit [Finite ι] in
/-- The Cartan bound does not change if `H` is multiplied by a unit. -/
@[simp]
theorem cartanTangentBound_smul {G : Type*} [Group G] [DistribMulAction G A] (μ lam : Y) (u : G)
    (c : b.support → A) :
    L.cartanTangentBound ω μ lam (u • c) = L.cartanTangentBound ω μ lam c := by
  simp [cartanTangentBound, smul_eq_zero_iff_eq]

namespace IsMinusculeTestFamily

variable {L}

/-- Some weight in the orbits of the test weights detects `H ≠ 0`. This holds in all types, without
the hypotheses on type `D^ℍ`. -/
theorem testGaps_cartanDifferential_ne_zero_nonempty (hω : L.IsMinusculeTestFamily ω) (μ lam : Y)
    (hc : c ≠ 0) : (L.testGaps ω μ lam {χ | b.cartanDifferential c χ ≠ 0}).Nonempty := by
  by_contra h
  rw [testGaps_nonempty_iff] at h
  push Not at h
  refine hc (funext fun a ↦ ?_)
  by_cases ha : a ∈ L.testNodes
  · simpa [hω.cartanDifferential_eq c ha] using h a ha _ (mem_orbit_self _)
  · -- The weights do not depend on the coweights, so we may argue with `μ = lam = 0`.
    obtain ⟨i, hi, v, hv, hva⟩ := testGaps_nonempty_iff.mp
      (hω.testGaps_coroot'_eq_neg_one_nonempty 0 0 (P.reflectionPerm a a))
    exact L.eq_zero_of_forall_cartanDifferential_eq_zero hω (zero_mem _)
      (zero_mem_dominantChamber _ _) (P.flip.rootLE_refl b.flip 0)
      (fun k n j hk hj haj ↦ absurd (haj ▸ L.node_symm_mem_testNodes.mpr
        ((ModPAbelianType.mem_testNodes_of_eq_DH hk).mpr (.inl hj))) ha)
      (fun i hi χ hχ _ ↦ by simpa using h i hi χ hχ) hi hv le_rfl
      (by simpa [coroot'_reflectionPerm] using hva)

/-- **All fundamental weights exist.** If there is a family of minuscule test weights, then the
pairings with the simple coroots take all integral values on the characters, also at the nodes that
are not test nodes. For the root datum of a reductive group this means that its derived group is
simply connected. -/
theorem pi_coroot'_surjective (hω : L.IsMinusculeTestFamily ω) :
    Function.Surjective (LinearMap.pi fun i : b.support ↦ P.coroot' i) := by
  classical
  -- Otherwise the unit vectors `c` in the cokernel are not all zero, but all differentials vanish.
  let f : X →ₗ[ℤ] b.support → ℤ := LinearMap.pi fun i ↦ P.coroot' i
  let c (i : b.support) : (b.support → ℤ) ⧸ LinearMap.range f :=
    Submodule.Quotient.mk (Pi.single i 1)
  have hf (χ : X) : b.cartanDifferential c χ = 0 := by
    rw [cartanDifferential_apply]
    simp only [c, ← Submodule.mkQ_apply, ← map_zsmul, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← pi_eq_sum_univ' fun i : b.support ↦ P.coroot' i χ]
    exact ⟨χ, rfl⟩
  have hc : c = 0 := by
    by_contra hc
    obtain ⟨_, -, χ, -, hχ⟩ :=
      testGaps_nonempty_iff.mp (hω.testGaps_cartanDifferential_ne_zero_nonempty 0 0 hc)
    exact hχ (hf χ)
  refine LinearMap.range_eq_top.mp (Submodule.eq_top_iff'.mpr fun a ↦ ?_)
  rw [pi_eq_sum_univ' a]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _
    ((Submodule.Quotient.mk_eq_zero _).mp (congrFun hc i))

/-- **The Cartan bound is attained**: for `H ≠ 0`, it is the least gap of a weight `χ` with
`dχ(H) ≠ 0`. -/
theorem isLeast_cartanTangentBound (hω : L.IsMinusculeTestFamily ω) (μ lam : Y) (hc : c ≠ 0) :
    IsLeast (L.testGaps ω μ lam {χ | b.cartanDifferential c χ ≠ 0})
      (L.cartanTangentBound ω μ lam c) :=
  isLeast_sInf_testGaps (hω.testGaps_cartanDifferential_ne_zero_nonempty μ lam hc)

/-- For `H ≠ 0` the Cartan bound is nonnegative. -/
theorem cartanTangentBound_nonneg (hω : L.IsMinusculeTestFamily ω)
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hle : P.flip.rootLE b.flip lam μ) (hc : c ≠ 0) :
    0 ≤ L.cartanTangentBound ω μ lam c :=
  nonneg_of_mem_testGaps (fun _ ↦ hω.mem_dominantChamber) hlam hle
    (hω.isLeast_cartanTangentBound μ lam hc).1

/-- **Every weight that detects `H` has gap at least the root bound of some `-αᵢ` with `cᵢ ≠ 0`.**
This is the elementary half of
`RootPairing.Base.ModPAbelianLabelling.IsMinusculeTestFamily.isLeast_image_rootTangentBound`, and it
holds in all types and for all coefficients. -/
theorem exists_rootTangentBound_le_of_mem_testGaps (hω : L.IsMinusculeTestFamily ω)
    (hlam : lam ∈ dominantChamber P.flip b.flip) {z : ℤ}
    (hz : z ∈ L.testGaps ω μ lam {χ | b.cartanDifferential c χ ≠ 0}) :
    ∃ i : b.support, c i ≠ 0 ∧ L.rootTangentBound ω μ lam (P.reflectionPerm i i) ≤ z := by
  obtain ⟨m, hm, χ, hχ, hd, rfl⟩ := mem_testGaps.mp hz
  rw [Set.mem_ofPred_eq, cartanDifferential_apply] at hd
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨i, right_ne_zero_of_smul hi, ?_⟩
  -- It is enough to find a weight that pairs to `1` with `αᵢ^∨` and whose gap is not larger.
  have key (v : X) (hv : v ∈ orbit P.weylGroup (ω m)) (h1 : P.coroot' i v = 1)
      (h : P.toLinearMap χ lam ≤ P.toLinearMap v lam) :
      L.rootTangentBound ω μ lam (P.reflectionPerm i i) ≤
        P.toLinearMap (ω m) μ - P.toLinearMap χ lam :=
    ((hω.isLeast_rootTangentBound μ lam _).2 <| mem_testGaps.mpr
      ⟨m, hm, v, hv, by simpa [coroot'_reflectionPerm] using h1, rfl⟩).trans (by linarith)
  have habs := abs_le.mp (isMinuscule_iff.mp ((hω.isMinuscule hm).of_mem_orbit hχ) i)
  have hne : P.coroot' i χ ≠ 0 := left_ne_zero_of_smul hi
  obtain h1 | h1 : P.coroot' i χ = 1 ∨ P.coroot' i χ = -1 := by omega
  · exact key χ hχ h1 le_rfl
  · refine key _ (add_root_mem_orbit_weylGroup hχ h1) ?_ ?_
    · rw [map_add, h1, root_coroot'_eq_pairing, pairing_same]
      norm_num
    · rw [map_add, LinearMap.add_apply]
      exact le_add_of_nonneg_right ((mem_dominantChamber_flip_iff _ _ _).mp hlam i i.property)

/-- **The Cartan bound is the minimum of root bounds**: for `H = ∑ᵢ cᵢ ⊗ αᵢ^∨ ≠ 0`,

`l_H = min {j_(-αᵢ) : cᵢ ≠ 0}`.

In types `A`, `B`, `C` and `D^ℝ` this holds for all coefficients. If `cᵢ ≠ 0` for one of the two
simple roots at the fork of a block of type `D^ℍ` (the nodes `n - 1` and `n` in Bourbaki's labels,
with the indices `0` and `1` in Lean), it is required that `2 x = 0` implies `x = 0` for the
coefficients, and that `lam` vanishes on one of the two simple roots at this fork.

Neither condition can be dropped. In the usual coordinates of type `D₄`, take `μ = (2, 2, 2, 0)`,
`lam = 0` and `H = α₃^∨ + α₄^∨` over the field with two elements, or `μ = (4, 4, 4, 0)`,
`lam = (2, 2, 2, 0)` and `H = α₃^∨ - α₄^∨` over the field with three elements. All these
coweights lie in the coroot lattice. In both cases `l_H = 3`, while the root bounds of `-α₃` and
`-α₄` are `2`. -/
theorem isLeast_image_rootTangentBound (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ)
    (hD : ∀ k n, L.type k = .DH n →
      (∃ i : Fin (L.type k).dynkinType.rank, (i : ℕ) < 2 ∧ c (L.node.symm ⟨k, i⟩) ≠ 0) →
      (∀ x : A, 2 • x = 0 → x = 0) ∧
        ∃ i : Fin (L.type k).dynkinType.rank, (i : ℕ) < 2 ∧ P.root' (L.node.symm ⟨k, i⟩) lam = 0)
    (hc : c ≠ 0) :
    IsLeast ((fun i : b.support ↦ L.rootTangentBound ω μ lam (P.reflectionPerm i i)) ''
      {i | c i ≠ 0}) (L.cartanTangentBound ω μ lam c) := by
  have hleast := hω.isLeast_cartanTangentBound μ lam hc
  have hlower : L.cartanTangentBound ω μ lam c ∈ lowerBounds
      ((fun i : b.support ↦ L.rootTangentBound ω μ lam (P.reflectionPerm i i)) ''
        {i | c i ≠ 0}) := by
    rintro _ ⟨a, ha, rfl⟩
    by_contra! hlt
    obtain ⟨i, hi, v, hv, hva, hgap⟩ := mem_testGaps.mp
      (hω.isLeast_rootTangentBound μ lam (P.reflectionPerm a a)).1
    refine ha (L.eq_zero_of_forall_cartanDifferential_eq_zero hω hμ hlam hle
      (fun k n j hk hj haj ↦ hD k n hk ⟨j, hj, haj ▸ ha⟩)
      (fun i hi χ hχ h ↦ ?_) hi hv hgap.le (by simpa [coroot'_reflectionPerm] using hva))
    by_contra hd
    exact (hlt.trans_le (hleast.2 (mem_testGaps.mpr ⟨i, hi, χ, hχ, hd, rfl⟩))).not_ge h
  obtain ⟨i, hi, hil⟩ := hω.exists_rootTangentBound_le_of_mem_testGaps hlam hleast.1
  exact ⟨⟨i, hi, le_antisymm hil (hlower ⟨i, hi, rfl⟩)⟩, hlower⟩

/-- **Additive maps with large gaps are differentials at coroots with long strings.** Let
`h : X → A` be an additive map that vanishes on the characters orthogonal to all simple coroots, and
let all weights `χ` in the Weyl orbits of the test weights with `h χ ≠ 0` have gap at least `n`.
Then `h` is the differential `χ ↦ dχ(H)` at an element `H = ∑ᵢ cᵢ ⊗ αᵢ^∨`, and `n ≤ k_(-αᵢ)` for all
`i` with `cᵢ ≠ 0`, where `k_(-αᵢ)` is the largest `m` for which `lam + m αᵢ^∨` lies in the saturated
set of `μ`. For a block of type `D^ℍ` it is required that `2` is injective on `A` and that `lam`
vanishes on one of the two simple roots at the fork, as in `isLeast_image_rootTangentBound`. -/
theorem exists_cartanDifferential_eq_and_le_saturatedStringLength (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ)
    (hD : ∀ k n, L.type k = .DH n → (∀ x : A, 2 • x = 0 → x = 0) ∧
      ∃ i : Fin (L.type k).dynkinType.rank, (i : ℕ) < 2 ∧ P.root' (L.node.symm ⟨k, i⟩) lam = 0)
    {h : X →ₗ[ℤ] A} (h₀ : ∀ χ, (∀ i ∈ b.support, P.coroot' i χ = 0) → h χ = 0) {n : ℤ}
    (hn : ∀ z ∈ L.testGaps ω μ lam {χ | h χ ≠ 0}, n ≤ z) :
    ∃ c, b.cartanDifferential c = h ∧ ∀ i, c i ≠ 0 →
      n ≤ P.flip.saturatedStringLength b.flip μ lam (P.reflectionPerm i i) := by
  obtain ⟨c, rfl⟩ := (exists_cartanDifferential_eq_iff hω.pi_coroot'_surjective).mpr h₀
  refine ⟨c, rfl, fun i hi ↦ ?_⟩
  have hc : c ≠ 0 := fun h ↦ hi (congrFun h i)
  rw [← hω.rootTangentBound_eq_saturatedStringLength hμ hlam hle]
  exact (hn _ (hω.isLeast_cartanTangentBound μ lam hc).1).trans
    ((hω.isLeast_image_rootTangentBound hμ hlam hle (fun k m hk _ ↦ hD k m hk) hc).2 ⟨i, hi, rfl⟩)

end IsMinusculeTestFamily

end ModPAbelianLabelling

end RootPairing.Base
