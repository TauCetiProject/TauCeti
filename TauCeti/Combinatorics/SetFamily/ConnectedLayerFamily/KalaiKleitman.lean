/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# The Kalai–Kleitman bound for connected layer families

A connected layer family of rank `d ≥ 1` and length `N` on `n` points has
`N + 1 ≤ n ^ (log₂ d + 1)` (`Finset.IsConnectedLayerFamily.length_add_one_le_rpow`). This is the
abstract form, due to Eisenbrand, Hähnle, Razborov and Rothvoß, of the quasi-polynomial bound of
Kalai and Kleitman on the diameter of a polyhedron. For `d = 2` it reads `N + 1 ≤ n ^ 2`; for large
`d` and `n` close to `d` it is much smaller than the Larman–Barnette bound `2 N ≤ (n - 1) 2 ^ d` of
`TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily.Larman`.

The proof is by strong induction on `n`, after Santos. For `d ≥ 2` put `a = ⌊(n - 1) / 2⌋` and
`b = ⌊n / 2⌋`. The longest initial run of layers whose members use at most `a` elements and the
longest final run using at most `b` elements are families on fewer points. If they do not cover
all the layers, the layers right after the initial run and right before the final run together use
more than `n` elements, so that some element `e` lies in a member of each layer between them; the
link at `e` of these middle layers is a family of rank `d - 1` on `n - 1` points. This gives the
recursion `N + 1 ≤ F(a, d) + F(b, d) + F(n, d - 1)` for `F(m, r) = m ^ (log₂ r + 1)`, and
`F(a, d) + F(b, d) ≤ F(n, d) / d` and `F(n, d - 1) ≤ F(n, d) (d - 1) / d` close it.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), arXiv:1307.5900, Lemma 3.11 and Theorem 3.12.
* G. Kalai and D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of
  polyhedra*, Bull. Amer. Math. Soc. 26 (1992), 315–316.
-/

public section

namespace Finset.IsConnectedLayerFamily

open TauCeti Real

variable {α : Type*} {V : Finset α} {d N : ℕ} {L : ℕ → Finset (Finset α)}

/-- The real-power estimate closing the Kalai–Kleitman recursion: for `m ≥ 2`, `D ≥ 2` and
`0 ≤ a, b ≤ m / 2`, writing `F(x, r) = x ^ (log₂ r + 1)`, one has
`F(a, D) + F(b, D) + F(m, D - 1) ≤ F(m, D)`. -/
private theorem rpow_add_rpow_add_rpow_le {m D a b : ℝ} (hm : 2 ≤ m) (hD : 2 ≤ D)
    (ha₀ : 0 ≤ a) (ha : a ≤ m / 2) (hb₀ : 0 ≤ b) (hb : b ≤ m / 2) :
    a ^ (logb 2 D + 1) + b ^ (logb 2 D + 1) + m ^ (logb 2 (D - 1) + 1) ≤
      m ^ (logb 2 D + 1) := by
  set c := logb 2 D
  set c' := logb 2 (D - 1)
  have hc : (2 : ℝ) ^ c = D := rpow_logb two_pos (by norm_num) (by linarith)
  have hc' : (2 : ℝ) ^ c' = D - 1 := rpow_logb two_pos (by norm_num) (by linarith)
  have hcc : c' ≤ c := logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hc₀ : 0 ≤ c := logb_nonneg one_lt_two (by linarith)
  -- the first two terms are at most `(m / 2) ^ (c + 1) = m ^ (c + 1) / (2 D)` each
  have hhalf : (m / 2) ^ (c + 1) * (2 * D) = m ^ (c + 1) := by
    rw [div_rpow (by linarith) zero_le_two, rpow_add_one two_ne_zero, hc]
    field_simp
  have hA : a ^ (c + 1) ≤ (m / 2) ^ (c + 1) := rpow_le_rpow ha₀ ha (by linarith)
  have hB : b ^ (c + 1) ≤ (m / 2) ^ (c + 1) := rpow_le_rpow hb₀ hb (by linarith)
  -- the last term: `m ^ (c' + 1) · D / (D - 1) = m ^ (c' + 1) · 2 ^ (c - c') ≤ m ^ (c + 1)`
  have hQ : m ^ (c' + 1) * D ≤ m ^ (c + 1) * (D - 1) := by
    have h2m : (2 : ℝ) ^ (c - c') ≤ m ^ (c - c') := rpow_le_rpow zero_le_two hm (by linarith)
    rw [rpow_sub two_pos, hc, hc', div_le_iff₀ (by linarith)] at h2m
    calc m ^ (c' + 1) * D ≤ m ^ (c' + 1) * (m ^ (c - c') * (D - 1)) :=
          mul_le_mul_of_nonneg_left h2m (by positivity)
      _ = m ^ (c + 1) * (D - 1) := by
          rw [← mul_assoc, ← rpow_add (by linarith)]
          ring_nf
  have hAD := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ D)
  have hBD := mul_le_mul_of_nonneg_right hB (by linarith : (0 : ℝ) ≤ D)
  refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < D)
  linarith

/-- An initial run of layers: if families of rank `d` on at most `a` points have length plus one
at most `x ≥ 0`, there is `p ≤ N + 1` with `p ≤ x` such that, when `p ≤ N`, the members of
`L 0, …, L p` use more than `a` elements. -/
private theorem exists_initial_run [DecidableEq α] (hL : V.IsConnectedLayerFamily d N L) {a : ℕ}
    {x : ℝ} (hx : 0 ≤ x)
    (hA : ∀ (W : Finset α) (M : ℕ) (L' : ℕ → Finset (Finset α)), #W ≤ a →
      W.IsConnectedLayerFamily d M L' → (M + 1 : ℝ) ≤ x) :
    ∃ p ≤ N + 1, (p : ℝ) ≤ x ∧ (p ≤ N → a < #(blockUnion L p)) := by
  classical
  by_cases h : ∃ t ≤ N, a < #(blockUnion L t)
  · have hspec := Nat.find_spec h
    refine ⟨Nat.find h, by omega, ?_, fun _ ↦ hspec.2⟩
    rcases hp : Nat.find h with _ | t
    · simpa using hx
    · have ht : ¬(t ≤ N ∧ a < #(blockUnion L t)) := Nat.find_min h (by omega)
      have htN : t ≤ N := by omega
      push_cast
      exact hA _ t L (not_lt.1 fun h' ↦ ht ⟨htN, h'⟩) (hL.of_le_blockUnion htN)
  · simp only [not_exists, not_and, not_lt] at h
    refine ⟨N + 1, le_rfl, ?_, by omega⟩
    push_cast
    exact hA _ N L (h N le_rfl) (hL.of_le_blockUnion le_rfl)

/-- The Kalai–Kleitman recursion for a connected layer family of rank `d + 1` on `n ≤ a + b + 1`
points: if `x, y ≥ 0` and `z` bound the length plus one of families of rank `d + 1` on at most `a`
points, of rank `d + 1` on at most `b` points and of rank `d` on fewer than `n` points, then
`N + 1 ≤ x + y + z`. -/
private theorem length_add_one_le_add_add
    (hL : V.IsConnectedLayerFamily (d + 1) N L) {a b : ℕ} (hab : #V ≤ a + b + 1) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∀ (W : Finset α) (M : ℕ) (L' : ℕ → Finset (Finset α)), #W ≤ a →
      W.IsConnectedLayerFamily (d + 1) M L' → (M + 1 : ℝ) ≤ x)
    (hB : ∀ (W : Finset α) (M : ℕ) (L' : ℕ → Finset (Finset α)), #W ≤ b →
      W.IsConnectedLayerFamily (d + 1) M L' → (M + 1 : ℝ) ≤ y)
    (hC : ∀ (W : Finset α) (M : ℕ) (L' : ℕ → Finset (Finset α)), #W < #V →
      W.IsConnectedLayerFamily d M L' → (M + 1 : ℝ) ≤ z) :
    (N + 1 : ℝ) ≤ x + y + z := by
  classical
  obtain ⟨p, hpN, hpx, hpa⟩ := hL.exists_initial_run hx hA
  obtain ⟨q, hqN, hqy, hqb⟩ := hL.reverse.exists_initial_run hy hB
  by_cases hpq : N + 1 ≤ p + q
  · -- a member of `L 0` minus a point is a family of rank `d` and length `0`, so `1 ≤ z`
    obtain ⟨A, hA⟩ := hL.layer_nonempty 0 (Nat.zero_le N)
    have hAd := hL.card_eq_of_mem (Nat.zero_le N) hA
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #A)
    have hz := hC (A.erase u) 0 (fun _ ↦ {A.erase u})
      ((card_erase_lt_of_mem hu).trans_le (card_le_card (hL.subset_of_mem (Nat.zero_le N) hA)))
      (isConnectedLayerFamily_zero_iff.2 ⟨singleton_nonempty _, singleton_subset_iff.2
        (mem_powersetCard.2 ⟨subset_rfl, by rw [card_erase_of_mem hu, hAd]; omega⟩)⟩)
    have : ((N + 1 : ℕ) : ℝ) ≤ p + q := by exact_mod_cast hpq
    push_cast at this hz
    linarith
  -- otherwise some `e` lies in a member of a layer `≤ p` and in one of a layer `≥ N - q`
  obtain ⟨e, he⟩ := inter_nonempty_of_card_lt_card_add_card (hL.blockUnion_subset (t := p)
    (by omega)) (hL.reverse.blockUnion_subset (t := q) (by omega))
    (by have := hpa (by omega); have := hqb (by omega); omega)
  obtain ⟨i, hi, A, hA, heA⟩ := mem_blockUnion.1 (mem_inter.1 he).1
  obtain ⟨j, hj, C, hC', heC⟩ := mem_blockUnion.1 (mem_inter.1 he).2
  -- so `e` lies in a member of each of the layers `L p, …, L (N - q)`, and the link at `e` of
  -- these layers is a family of rank `d` on `V.erase e`
  have hmid (k : ℕ) (hk : k ≤ N - q - p) : ∃ B ∈ L (p + k), e ∈ B :=
    hL.exists_mem_of_le (i := i) (k := N - j) (by omega) (by omega) (Nat.sub_le N j)
      ⟨A, hA, heA⟩ ⟨C, hC', heC⟩
  have hlink := hC _ _ _ (card_erase_lt_of_mem (hL.subset_of_mem (by omega) hA heA))
    (((hL.shift (s := p) (by omega)).of_le (M := N - q - p) (by omega)).memberSubfamily hmid)
  have hN : (N : ℝ) = p + q + (N - q - p : ℕ) := by
    exact_mod_cast (by omega : N = p + q + (N - q - p))
  linarith

/-- **The Kalai–Kleitman bound.** A connected layer family of rank `d ≥ 1` and length `N` on `n`
points has `N + 1 ≤ n ^ (log₂ d + 1)`. -/
theorem length_add_one_le_rpow (hL : V.IsConnectedLayerFamily d N L) (hd : 1 ≤ d) :
    (N + 1 : ℝ) ≤ (#V : ℝ) ^ (logb 2 d + 1) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, #V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V d N L with
  | _ n ih =>
  subst hn
  obtain ⟨A, hA⟩ := hL.layer_nonempty 0 (Nat.zero_le N)
  have hdV : d ≤ #V := hL.card_eq_of_mem (Nat.zero_le N) hA ▸
    card_le_card (hL.subset_of_mem (Nat.zero_le N) hA)
  obtain rfl | hd₂ := hd.eq_or_lt
  · have := hL.length_add_one_le_choose
    rw [Nat.choose_one_right] at this
    simpa using (by exact_mod_cast this : (N + 1 : ℝ) ≤ #V)
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 + 1 := ⟨d - 2, by omega⟩
  have hexp (s : ℕ) : 0 ≤ logb 2 (s + 1 : ℕ) + 1 := by
    have : 0 ≤ logb 2 (s + 1 : ℕ) := logb_nonneg one_lt_two (by simp)
    linarith
  -- families on fewer points are bounded by induction, monotonically in the number of points
  have hbound (W : Finset α) (M s : ℕ) (L' : ℕ → Finset (Finset α)) (m : ℝ) (hW : #W < #V)
      (hWm : (#W : ℝ) ≤ m) (hL' : W.IsConnectedLayerFamily (s + 1) M L') :
      (M + 1 : ℝ) ≤ m ^ (logb 2 (s + 1 : ℕ) + 1) :=
    (ih _ hW hL' (by omega) rfl).trans (rpow_le_rpow (Nat.cast_nonneg _) hWm (hexp s))
  have hb : ((#V / 2 : ℕ) : ℝ) ≤ #V / 2 := Nat.cast_div_le
  have ha : (((#V - 1) / 2 : ℕ) : ℝ) ≤ #V / 2 :=
    (Nat.cast_le.2 (Nat.div_le_div_right (Nat.sub_le _ _))).trans hb
  refine (hL.length_add_one_le_add_add (a := (#V - 1) / 2) (b := #V / 2) (by omega)
    (by positivity) (by positivity)
    (fun W M L' hW hL' ↦
      hbound W M _ L' ((#V - 1) / 2 : ℕ) (by omega) (by exact_mod_cast hW) hL')
    (fun W M L' hW hL' ↦ hbound W M _ L' (#V / 2 : ℕ) (by omega) (by exact_mod_cast hW) hL')
    (fun W M L' hW hL' ↦ hbound W M _ L' #V hW (by exact_mod_cast hW.le) hL')).trans ?_
  have key := rpow_add_rpow_add_rpow_le (m := #V) (D := ((r + 1 + 1 : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 2 ≤ #V)) (by push_cast; linarith) (Nat.cast_nonneg _) ha
    (Nat.cast_nonneg _) hb
  rwa [show ((r + 1 + 1 : ℕ) : ℝ) - 1 = ((r + 1 : ℕ) : ℝ) by push_cast; ring] at key

end Finset.IsConnectedLayerFamily
