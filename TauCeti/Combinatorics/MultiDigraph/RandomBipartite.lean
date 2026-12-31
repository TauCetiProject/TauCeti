/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.VertexExpansion
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Data.Fintype.SmallRange

/-!
# Random left-regular bipartite multidigraphs are vertex expanders

Let each of `n` left vertices choose `r` right vertices out of `n`, independently and uniformly,
with repetition allowed. At least two thirds of the outcomes are bipartite `(K, A)` vertex expanders
with `K = n / (e ^ 3 * r ^ 4)` and `A = r - 2`: every set `S` of at most `K` left vertices has at
least `(r - 2) * #S` distinct neighbours.

The sample space is the finite type of functions `M : V × P → W`, where `V` and `W` are the left
and right vertices and `P` has `r` elements: `M (v, i)` is the `i`-th choice of `v`. All
statements count functions, so the probability is the uniform one. The multidigraph of `M` is
`TauCeti.MultiDigraph.ofBipartite Prod.fst M`, and distinct functions have distinct multidigraphs,
since edges keep their identities. The uniform distribution on the functions is therefore the
uniform distribution on these multidigraphs, and the theorem is stated in both forms.

The proof is a union bound. If a set of `s` left vertices has fewer than `(r - 2) * s` neighbours,
then more than `2 * s` of its `r * s` choices repeat another one, which happens for at most a
fraction `(rs choose 2s) * (rs / n) ^ (2s)` of the functions. For `s ≤ K` this is so small that the
sum over the `n choose s` sets of size `s` is at most `4 ^ (-s)`, and these add up to at most `1/3`.
The bound is proved for left and right parts of any sizes.

## Main results

* `TauCeti.MultiDigraph.two_thirds_mul_card_le_card_forall_mul_card_le_card_image`: the union bound,
  for left and right parts of any sizes.
* `TauCeti.MultiDigraph.two_thirds_le_card_filter_isBipartiteVertexExpander_div`: at least two
  thirds of the functions give a bipartite vertex expander.
* `TauCeti.MultiDigraph.two_thirds_le_card_filter_image_isBipartiteVertexExpander_div`: the same for
  the set of all multidigraphs that arise.
* `TauCeti.MultiDigraph.exists_isBipartiteVertexExpander`: bipartite vertex expanders with these
  parameters exist for all `n` and `r`.

## References

* S. Vadhan, *Pseudorandomness*, lecture notes for CS225, Harvard University, Spring 2009,
  Chapter 4, Theorem 4.4,
  <https://people.seas.harvard.edu/~salil/cs225/spring09/lecnotes/Chap4.pdf>.
* S. Herbert, *Lean formalisation of elements of the theory of expander graphs*, abridged version of
  an MSc dissertation, Imperial College London, Lemma 30 and Theorem 31,
  <https://github.com/sjh227/LeanExpanderGraph/blob/main/Formalising_Expander_Graphs.pdf>. The
  constants are from Theorem 31.
* S. Herbert, *LeanExpanderGraph*, the accompanying Lean code,
  <https://github.com/sjh227/LeanExpanderGraph>.
-/

public section

open Finset Function Real

namespace TauCeti

namespace MultiDigraph

/-- The union-bound term: for `1 ≤ s ≤ m² / (e³ r⁴ n)`, the number `n choose s` of sets of size `s`
times the fraction `(rs choose 2s) (rs / m) ^ (2s)` is at most `4 ^ (-s)`. -/
private theorem choose_mul_choose_mul_div_pow_le {n m r s : ℕ} (hs : s ≠ 0)
    (hsK : (s : ℝ) ≤ m ^ 2 / (exp 1 ^ 3 * r ^ 4 * n)) :
    (n.choose s : ℝ) * ((s * r).choose (2 * s) * ((s * r : ℝ) / m) ^ (2 * s)) ≤ (1 / 4) ^ s := by
  have hs0 : (0 : ℝ) < s := by positivity
  -- Since `s > 0`, none of the quantities in the bound on `s` vanishes.
  have hpos : (0 : ℝ) < m ^ 2 / (exp 1 ^ 3 * r ^ 4 * n) := hs0.trans_le hsK
  have hD : (0 : ℝ) < exp 1 ^ 3 * r ^ 4 * n :=
    lt_of_le_of_ne (by positivity) fun h ↦ by rw [← h, div_zero] at hpos; exact hpos.false
  have hm : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hpos
    · exact_mod_cast h
  have hchoose : ((s * r).choose (2 * s) : ℝ) ≤ (exp 1 * r / 2) ^ (2 * s) := by
    refine ((s * r).choose_le_exp_one_mul_div_pow (2 * s)).trans_eq ?_
    push_cast
    field_simp
  calc _ ≤ (exp 1 * n / s) ^ s * ((exp 1 * r / 2) ^ (2 * s) * ((s * r : ℝ) / m) ^ (2 * s)) := by
        gcongr
        exact n.choose_le_exp_one_mul_div_pow s
    _ = (s * (exp 1 ^ 3 * r ^ 4 * n) / m ^ 2 / 4) ^ s := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        field_simp
        ring
    _ ≤ (1 / 4) ^ s := by
        gcongr
        exact (div_le_one (by positivity)).2 ((le_div_iff₀ hD).1 hsK)

/-- The union-bound terms over all sizes `1 ≤ s ≤ m² / (e³ r⁴ n)` add up to at most `1 / 3`. -/
private theorem sum_choose_mul_ite_le (n m r : ℕ) :
    ∑ s ∈ range (n + 1), (n.choose s : ℝ) *
      (if s ≠ 0 ∧ (s : ℝ) ≤ m ^ 2 / (exp 1 ^ 3 * r ^ 4 * n) then
        (s * r).choose (2 * s) * ((s * r : ℝ) / m) ^ (2 * s) else 0) ≤ 1 / 3 := by
  have hterm (s : ℕ) : (n.choose s : ℝ) *
      (if s ≠ 0 ∧ (s : ℝ) ≤ m ^ 2 / (exp 1 ^ 3 * r ^ 4 * n) then
        (s * r).choose (2 * s) * ((s * r : ℝ) / m) ^ (2 * s) else 0) ≤
      if s = 0 then 0 else (1 / 4) ^ s := by
    split_ifs with h h0 h0
    · exact absurd h0 h.1
    · exact choose_mul_choose_mul_div_pow_le h.1 h.2
    · simp
    · rw [mul_zero]; positivity
  refine (sum_le_sum fun s _ ↦ hterm s).trans ?_
  have h := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    ).sum_le_tsum (range n) fun _ _ ↦ by positivity
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  rw [sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, pow_succ,
    ← sum_mul, add_zero]
  linarith

variable {V W P : Type*} [Fintype V] [Fintype W] [Fintype P] [DecidableEq V] [DecidableEq W]
  [DecidableEq P]

/-- For a fixed set `S` of `s` left vertices, the functions for which `S` has fewer than
`(r - 2) * s` neighbours are at most a fraction `(rs choose 2s) (rs / m) ^ (2s)` of all. -/
private theorem card_filter_card_image_lt_le (S : Finset V) :
    (#{M : V × P → W | (#((S ×ˢ univ).image M) : ℝ) < (Fintype.card P - 2) * #S} : ℝ) ≤
      (#S * Fintype.card P).choose (2 * #S) *
        ((#S * Fintype.card P : ℝ) / Fintype.card W) ^ (2 * #S) *
        Fintype.card (V × P → W) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hT : #(S ×ˢ (univ : Finset P)) = #S * Fintype.card P := by simp
  have hTle : #S * Fintype.card P ≤ Fintype.card (V × P) := hT ▸ card_le_univ _
  have hrepeat (M : V × P → W) (hM : (#((S ×ˢ univ).image M) : ℝ) < (Fintype.card P - 2) * #S) :
      #((S ×ˢ univ).image M) + 2 * #S ≤ #(S ×ˢ (univ : Finset P)) := by
    rw [hT, ← Nat.cast_le (α := ℝ)]
    push_cast
    linarith
  have hcard := (card_le_card (monotone_filter_right univ fun M _ ↦ hrepeat M)).trans
    (card_filter_card_image_add_le _ (2 * #S))
  rw [hT] at hcard
  rcases lt_or_ge (#S * Fintype.card P) (2 * #S) with hlt | hle
  · -- There are fewer than `2s` choices, so there cannot be `2s` repetitions.
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.le_zero] at hcard
    rw [hcard, Nat.cast_zero]
    positivity
  have hle' := hle.trans hTle
  rcases isEmpty_or_nonempty W with hW | hW
  · -- Without right vertices there is no function, as there is a choice to make.
    have : Nonempty (V × P) := Fintype.card_pos_iff.1 (by have := hS.card_pos; omega)
    simp
  have hW' : (Fintype.card W : ℝ) ≠ 0 := by simp
  calc _ ≤ (((#S * Fintype.card P).choose (2 * #S) * ((#S * Fintype.card P - 2 * #S) ^ (2 * #S) *
          Fintype.card W ^ (Fintype.card (V × P) - 2 * #S)) : ℕ) : ℝ) := Nat.cast_le.2 hcard
    _ ≤ (#S * Fintype.card P).choose (2 * #S) * ((#S * Fintype.card P : ℝ) ^ (2 * #S) *
          Fintype.card W ^ (Fintype.card (V × P) - 2 * #S)) := by
        push_cast
        gcongr
        exact_mod_cast Nat.sub_le _ _
    _ = _ := by
        rw [Fintype.card_fun, Nat.cast_pow, div_pow, pow_sub₀ _ hW' hle']
        ring

/-- **Random bipartite multigraphs expand, for parts of any sizes.** Let every element of `V` choose
`r = |P|` elements of `W`, with repetition. For at least two thirds of the `|W| ^ (|V| * r)` ways to
do so, every set `S` of at most `|W|² / (e³ r⁴ |V|)` elements of `V` has chosen at least
`(r - 2) * #S` distinct elements in total. -/
theorem two_thirds_mul_card_le_card_forall_mul_card_le_card_image :
    2 / 3 * (Fintype.card (V × P → W) : ℝ) ≤
      #{M : V × P → W | ∀ S : Finset V,
        (#S : ℝ) ≤ Fintype.card W ^ 2 / (exp 1 ^ 3 * Fintype.card P ^ 4 * Fintype.card V) →
          (Fintype.card P - 2 : ℝ) * #S ≤ #((S ×ˢ univ).image M)} := by
  set N := Fintype.card (V × P → W)
  set K : ℝ := Fintype.card W ^ 2 / (exp 1 ^ 3 * Fintype.card P ^ 4 * Fintype.card V)
  set r := Fintype.card P
  let bad (S : Finset V) : Finset (V × P → W) := {M | (#((S ×ˢ univ).image M) : ℝ) < (r - 2) * #S}
  let sets : Finset (Finset V) := {S | S ≠ ∅ ∧ (#S : ℝ) ≤ K}
  -- Outside the good functions, some nonempty set of at most `K` left vertices is bad.
  have hcover : (univ : Finset (V × P → W)) ⊆
      ({M | ∀ S : Finset V, (#S : ℝ) ≤ K → (r - 2 : ℝ) * #S ≤ #((S ×ˢ univ).image M)} :
        Finset _) ∪ sets.biUnion bad := by
    intro M _
    by_contra hM
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion, not_or, not_exists, not_and,
      not_forall, not_le, sets, bad, not_lt] at hM
    obtain ⟨⟨S, hSK, hS⟩, hbad⟩ := hM
    refine hS.not_ge (hbad S ⟨?_, hSK⟩)
    rintro rfl
    simp at hS
  -- The bad functions of one set of size `s` are at most a fraction `f s` of all functions.
  let f (s : ℕ) : ℝ := if s ≠ 0 ∧ (s : ℝ) ≤ K then
    (s * r).choose (2 * s) * ((s * r : ℝ) / Fintype.card W) ^ (2 * s) else 0
  have hbad : (#(sets.biUnion bad) : ℝ) ≤ 1 / 3 * N := calc
    (#(sets.biUnion bad) : ℝ) ≤ ∑ S ∈ sets, (#(bad S) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ S ∈ sets, f #S * N := sum_le_sum fun S hS ↦ by
        have hS : #S ≠ 0 ∧ (#S : ℝ) ≤ K := by simpa [sets] using hS
        simpa only [f, ite_eq_left hS] using card_filter_card_image_lt_le (W := W) (P := P) S
    _ ≤ ∑ S ∈ (univ : Finset V).powerset, f #S * N :=
        sum_le_sum_of_subset_of_nonneg (by simp) fun S _ _ ↦ by
          dsimp only [f]; split_ifs <;> positivity
    _ = (∑ s ∈ range (Fintype.card V + 1), (Fintype.card V).choose s * f s) * N := by
        rw [← sum_mul, sum_powerset_apply_card f, card_univ]
        simp only [nsmul_eq_mul]
    _ ≤ 1 / 3 * N := by gcongr; exact sum_choose_mul_ite_le _ _ _
  have h := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_univ, ← Nat.cast_le (α := ℝ), Nat.cast_add] at h
  linarith

variable {n r : ℕ}

open Classical in
/-- **Random left-regular bipartite multigraphs are vertex expanders.** Let each of `n` left
vertices choose `r` of `n` right vertices, with repetition. At least two thirds of the choices
give a bipartite `(n / (e³ r⁴), r - 2)` vertex expander. -/
theorem two_thirds_le_card_filter_isBipartiteVertexExpander_div (hV : Fintype.card V = n)
    (hW : Fintype.card W = n) (hP : Fintype.card P = r) :
    (2 / 3 : ℝ) ≤ #{M : V × P → W | (ofBipartite Prod.fst M).IsBipartiteVertexExpander
        (univ.map .inl) n r (n / (exp 1 ^ 3 * r ^ 4)) (r - 2)} /
      Fintype.card (V × P → W) := by
  have hne : 0 < Fintype.card (V × P → W) := by
    rw [Fintype.card_fun, Fintype.card_prod, hV, hW]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · positivity
  rw [le_div_iff₀ (by exact_mod_cast hne)]
  refine two_thirds_mul_card_le_card_forall_mul_card_le_card_image.trans_eq ?_
  congr 2
  ext M
  have hK : (n : ℝ) ^ 2 / (exp 1 ^ 3 * r ^ 4 * n) = n / (exp 1 ^ 3 * r ^ 4) := by
    rcases eq_or_ne (n : ℝ) 0 with hn | hn
    · simp [hn]
    · rw [sq, mul_div_mul_right _ _ hn]
  have hfst (S : Finset V) : ({e | e.1 ∈ S} : Finset (V × P)) = S ×ˢ univ := by ext; simp
  have hfib (v : V) : #{e : V × P | e.1 = v} = r := by
    simpa [hP] using congrArg card (hfst {v})
  simp only [isBipartiteVertexExpander_ofBipartite_iff, mem_filter, mem_univ, true_and, hV, hW, hP,
    hK, hfst, hfib, implies_true]

open Classical in
/-- **Random left-regular bipartite multigraphs are vertex expanders**, for a uniformly random
element of the set of multidigraphs `ofBipartite Prod.fst M`, in which the edge `(v, i)` goes from
the left vertex `v` to the right vertex `M (v, i)`: at least two thirds of them are bipartite
`(n / (e³ r⁴), r - 2)` vertex expanders. -/
theorem two_thirds_le_card_filter_image_isBipartiteVertexExpander_div (hV : Fintype.card V = n)
    (hW : Fintype.card W = n) (hP : Fintype.card P = r) :
    (2 / 3 : ℝ) ≤ #{G ∈ univ.image fun M : V × P → W ↦ ofBipartite Prod.fst M |
        G.IsBipartiteVertexExpander (univ.map .inl) n r (n / (exp 1 ^ 3 * r ^ 4)) (r - 2)} /
      #(univ.image fun M : V × P → W ↦ ofBipartite Prod.fst M) := by
  have hinj : Injective fun M : V × P → W ↦ ofBipartite Prod.fst M := fun M M' h ↦
    (ofBipartite_inj.1 h).2
  rw [filter_image, card_image_of_injective _ hinj, card_image_of_injective _ hinj, card_univ]
  exact two_thirds_le_card_filter_isBipartiteVertexExpander_div hV hW hP

/-- For all `n` and `r` there is a bipartite `(n / (e³ r⁴), r - 2)` vertex expander with `n`
vertices in each part and `r` edges at each left vertex. -/
theorem exists_isBipartiteVertexExpander (n r : ℕ) :
    ∃ G : MultiDigraph (Fin n ⊕ Fin n) (Fin n × Fin r),
      G.IsBipartiteVertexExpander (univ.map .inl) n r (n / (exp 1 ^ 3 * r ^ 4)) (r - 2) := by
  classical
  have h := two_thirds_le_card_filter_isBipartiteVertexExpander_div
    (V := Fin n) (W := Fin n) (P := Fin r) (n := n) (r := r) (by simp) (by simp) (by simp)
  by_contra! hG
  simp only [hG, filter_false, card_empty, Nat.cast_zero, zero_div] at h
  norm_num at h

end MultiDigraph

end TauCeti
