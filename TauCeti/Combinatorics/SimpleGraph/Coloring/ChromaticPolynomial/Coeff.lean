/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.Coloring.DeletionContraction

/-!
# Coefficients of the chromatic polynomial

Let `G` be a graph with `n` vertices, `m` edges and `c` connected components, with chromatic
polynomial `P_G`. For `n ≥ 1` the coefficient of `t^{n-1}` in `P_G` is `-m`. The coefficients
alternate strictly in sign from `t^c` to `t^n`: `(-1)^{n-i} [t^i] P_G > 0` for `c ≤ i ≤ n`, and
`[t^i] P_G = 0` for `i < c`.

The proof is by induction on the number of vertices and then on the number of edges, through
the deletion–contraction recurrence `P_G = P_{G - uv} - P_{G / uv}`: deleting an edge does not
decrease the number of components, and contracting it keeps the number of components.

## Main results

* `SimpleGraph.isMonicOfDegree_chromaticPolynomial`: `P_G` is monic of degree `n`.
* `SimpleGraph.coeff_chromaticPolynomial_card_sub_one`: for `n ≥ 1`, `[t^{n-1}] P_G = -m`.
* `SimpleGraph.coeff_chromaticPolynomial_alternating`: `[t^i] P_G = 0` for `i < c`, and
  `(-1)^{n-i} [t^i] P_G > 0` for `c ≤ i ≤ n`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press, 1993: p. 64, Proposition 10.6 and the remark after it, p. 76, and
  Corollary 10.8, pp. 77–78.

The statements are those of B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
file `ASGT/GraphPolynomials/Chromatic.lean`, where they are not proved.
-/

public section

open Finset Polynomial

namespace SimpleGraph

universe u

/-- The coefficient facts carried through the induction, for a polynomial `P` attached to a graph
with `n` vertices, `c` components and `m` edges. -/
private structure CoeffFacts (P : ℤ[X]) (n c m : ℕ) : Prop where
  coeff_gt : ∀ i, n < i → P.coeff i = 0
  coeff_top : P.coeff n = 1
  nonneg : ∀ i, 0 ≤ (-1) ^ (n - i) * P.coeff i
  coeff_lt_c : ∀ i, i < c → P.coeff i = 0
  pos : ∀ i, c ≤ i → i ≤ n → 0 < (-1) ^ (n - i) * P.coeff i
  coeff_sub_one : 1 ≤ n → P.coeff (n - 1) = -m

/-- The edgeless graph: `P = X ^ n` with `c = n` and `m = 0`. -/
private theorem coeffFacts_X_pow (n : ℕ) : CoeffFacts (X ^ n) n n 0 where
  coeff_gt i hi := by simp [coeff_X_pow, hi.ne']
  coeff_top := by simp
  nonneg i := by rcases eq_or_ne i n with rfl | hi <;> simp [coeff_X_pow, *]
  coeff_lt_c i hi := by simp [coeff_X_pow, hi.ne]
  pos i hi hi' := by simp [coeff_X_pow, le_antisymm hi' hi]
  coeff_sub_one h := by simp [coeff_X_pow, show n - 1 ≠ n by omega]

/-- Below the top degree, the signs of the two terms of `A - B` for a polynomial `B` of one degree
less agree. -/
private theorem neg_one_pow_mul_coeff_sub {A B : ℤ[X]} {n i : ℕ} (hi : i < n) :
    (-1) ^ (n - i) * (A - B).coeff i =
      (-1) ^ (n - i) * A.coeff i + (-1) ^ (n - 1 - i) * B.coeff i := by
  obtain ⟨k, hk, hk'⟩ : ∃ k, n - i = k + 1 ∧ n - 1 - i = k := ⟨n - 1 - i, by omega, rfl⟩
  rw [hk, hk', coeff_sub, pow_succ]
  ring

/-- The induction step: the facts for `G - uv` and `G / uv` give those for `G`. -/
private theorem CoeffFacts.sub {A B : ℤ[X]} {n c c' m m' : ℕ} (hA : CoeffFacts A n c' (m - 1))
    (hB : CoeffFacts B (n - 1) c m') (hc : c ≤ c') (hm : 1 ≤ m) (hn : 1 ≤ n) :
    CoeffFacts (A - B) n c m := by
  have htop : (A - B).coeff n = 1 := by
    rw [coeff_sub, hA.coeff_top, hB.coeff_gt n (by omega), sub_zero]
  refine {
    coeff_gt := fun i hi ↦ ?_
    coeff_top := htop
    nonneg := fun i ↦ ?_
    coeff_lt_c := fun i hi ↦ ?_
    pos := fun i hi hi' ↦ ?_
    coeff_sub_one := fun _ ↦ ?_ }
  · rw [coeff_sub, hA.coeff_gt i hi, hB.coeff_gt i (by omega), sub_zero]
  · rcases lt_or_ge i n with hi | hi
    · rw [neg_one_pow_mul_coeff_sub hi]
      exact add_nonneg (hA.nonneg i) (hB.nonneg i)
    · rw [coeff_sub, hB.coeff_gt i (by omega), sub_zero]
      exact hA.nonneg i
  · rw [coeff_sub, hA.coeff_lt_c i (by omega), hB.coeff_lt_c i hi, sub_zero]
  · rcases hi'.lt_or_eq with hi' | rfl
    · rw [neg_one_pow_mul_coeff_sub hi']
      exact add_pos_of_nonneg_of_pos (hA.nonneg i) (hB.pos i hi (by omega))
    · rw [Nat.sub_self, pow_zero, one_mul, htop]
      exact one_pos
  · rw [coeff_sub, hA.coeff_sub_one (by omega), hB.coeff_top, Nat.cast_sub hm]
    ring

/-- All coefficient facts, by induction on the number of vertices and then of edges. -/
private theorem coeffFacts_chromaticPolynomial (n : ℕ) :
    ∀ (m : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
      Fintype.card V = n → #G.edgeFinset = m →
        CoeffFacts G.chromaticPolynomial n (Nat.card G.ConnectedComponent) m := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro V _ G _ hn hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have he : G.edgeFinset = ∅ := card_eq_zero.1 hm
    obtain rfl : G = ⊥ := edgeFinset_eq_empty.1 he
    rw [chromaticPolynomial_bot, natCard_connectedComponent_bot, Nat.card_eq_fintype_card, hn]
    exact coeffFacts_X_pow n
  classical
  obtain ⟨e, he⟩ := card_pos.1 (hm ▸ hm0)
  induction e using Sym2.ind with
  | mk u v =>
  have huv : G.Adj u v := mem_edgeFinset.1 he
  have : Nontrivial V := ⟨⟨u, v, huv.ne⟩⟩
  have hn2 : 2 ≤ n := hn ▸ Fintype.one_lt_card
  have hdel : #(G.deleteEdges {s(u, v)}).edgeFinset = m - 1 := by
    rw [← hm, ← card_erase_of_mem he]
    congr 1
    ext e
    simp [and_comm]
  have hK := ihn (n - 1) (by omega) _ (G.contract u v) (by simp [hn]) rfl
  rw [natCard_connectedComponent_contract huv.ne huv.reachable] at hK
  rw [chromaticPolynomial_eq_sub G huv]
  exact CoeffFacts.sub (ihm (m - 1) (by omega) _ hn hdel) hK
    (ConnectedComponent.card_le_card_of_le (G.deleteEdges_le _)) hm0 (by omega)

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- The chromatic polynomial of a graph with `n` vertices is monic of degree `n`. -/
theorem isMonicOfDegree_chromaticPolynomial :
    G.chromaticPolynomial.IsMonicOfDegree (Fintype.card V) :=
  have h := coeffFacts_chromaticPolynomial _ _ G rfl rfl
  (isMonicOfDegree_iff _ _).2 ⟨natDegree_le_iff_coeff_eq_zero.2 h.coeff_gt, h.coeff_top⟩

/-- For a graph with `n ≥ 1` vertices, the coefficient of `t^{n-1}` in the chromatic polynomial
is minus the number of edges. -/
theorem coeff_chromaticPolynomial_card_sub_one (h : 1 ≤ Fintype.card V) :
    G.chromaticPolynomial.coeff (Fintype.card V - 1) = -(#G.edgeFinset : ℤ) :=
  (coeffFacts_chromaticPolynomial _ _ G rfl rfl).coeff_sub_one h

/-- **Strict alternation of the coefficients.** With `c` connected components and `n` vertices,
the coefficient of `t^i` in the chromatic polynomial is `0` for `i < c`, and
`(-1)^{n-i} [t^i] P_G > 0` for `c ≤ i ≤ n`. -/
theorem coeff_chromaticPolynomial_alternating (i : ℕ) :
    (i < Nat.card G.ConnectedComponent → G.chromaticPolynomial.coeff i = 0) ∧
      (Nat.card G.ConnectedComponent ≤ i → i ≤ Fintype.card V →
        0 < (-1) ^ (Fintype.card V - i) * G.chromaticPolynomial.coeff i) :=
  have h := coeffFacts_chromaticPolynomial _ _ G rfl rfl
  ⟨h.coeff_lt_c i, h.pos i⟩

end SimpleGraph
