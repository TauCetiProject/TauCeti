/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Kalai–Kleitman bound for connected layer families

`Finset.IsConnectedLayerFamily.length_add_one_le_rpow` bounds the number of layers of a
positive-rank connected layer family on `n` points by `n ^ (log₂ d + 1)`, where `d` is the
rank. This is the form of the quasi-polynomial diameter bound that applies to the distance
layers of a normal pure complex.

The recursion `Finset.IsConnectedLayerFamily.length_add_one_le_of_half_card` uses a bound `t`
on the number of layers on at most half the ground set. If there are more than `2 * t` layers,
the first and last `t + 1` layers must each use more than half the points. A common point gives
a link on the middle `N + 1 - 2 * t` layers. Induction on the ground set handles both ends and
this link without assuming monotonicity in the rank, which fails for families of sets.

## References

* G. Kalai and D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of
  polyhedra*, Bull. Amer. Math. Soc. 26 (1992), 315–316.
* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), arXiv:1307.5900v1, Lemma 3.11, Theorem 3.12 and §3.4.
-/

public section

namespace Finset.IsConnectedLayerFamily

open TauCeti

variable {α : Type*} {V : Finset α} {d N : ℕ} {L : ℕ → Finset (Finset α)}

/-- **Kalai–Kleitman recursion.** Suppose rank `d + 1` families on subsets of at most half
of `V` have at most `t` layers, and rank `d` families on `V` minus one point have at most `u`
layers. Then rank `d + 1` families on `V` have at most `2 * t + u` layers. -/
theorem length_add_one_le_of_half_card [DecidableEq α]
    (hL : V.IsConnectedLayerFamily (d + 1) N L) {t u : ℕ}
    (hhalf : ∀ W ⊆ V, 2 * #W ≤ #V → ∀ {M K}, W.IsConnectedLayerFamily (d + 1) M K → M + 1 ≤ t)
    (hlink : ∀ e ∈ V, ∀ {M K}, (V.erase e).IsConnectedLayerFamily d M K → M + 1 ≤ u) :
    N + 1 ≤ 2 * t + u := by
  by_cases ht : 2 * t ≤ N
  · have htN : t ≤ N := by omega
    have hfirst := hL.of_le htN
    have hlast := hL.shift (Nat.sub_le N t)
    rw [Nat.sub_sub_self htN] at hlast
    have large {K} (hK : V.IsConnectedLayerFamily (d + 1) t K) :
        #V < 2 * #(blockUnion K t) := by
      by_contra! h
      exact Nat.not_succ_le_self t
        (hhalf _ (hK.blockUnion_subset le_rfl) h (hK.of_le_blockUnion le_rfl))
    have hsub := hfirst.blockUnion_subset le_rfl
    obtain ⟨e, he⟩ := inter_nonempty_of_card_lt_card_add_card hsub
      (hlast.blockUnion_subset le_rfl) (by linarith only [large hfirst, large hlast])
    obtain ⟨he₁, he₂⟩ := mem_inter.mp he
    obtain ⟨p, hp, hep⟩ := mem_blockUnion.mp he₁
    obtain ⟨q, hq, heq⟩ := mem_blockUnion.mp he₂
    -- The link at `e` retains every layer from `t` through `N - t`, inclusive.
    have hmid := (hL.of_le (Nat.sub_le N t)).shift (s := t) (by omega)
    have h := hlink e (hsub he₁) (hmid.memberSubfamily fun i hi ↦
      hL.exists_mem_of_le (i := p) (j := t + i) (k := N - t + q)
        (by omega) (by omega) (by omega) hep heq)
    omega
  · omega

/-- The Kalai–Kleitman power bound absorbs the two end blocks and the lower-rank link. -/
private lemma two_mul_half_rpow_add_rpow_le {n d : ℝ} (hn : 2 ≤ n) (hd : 0 < d) :
    2 * (n / 2) ^ (Real.logb 2 (d + 1) + 1) + n ^ (Real.logb 2 d + 1) ≤
      n ^ (Real.logb 2 (d + 1) + 1) := by
  -- At half the base, raising the rank by one increases the scaling factor by exactly two.
  have scale (r : ℝ) (hr : 0 < r) : n ^ (Real.logb 2 r + 1) =
      (n / 2) ^ (Real.logb 2 r + 1) * (r * 2) := by
    rw [Real.div_rpow (zero_le_two.trans hn) zero_le_two, Real.rpow_add_one (x := 2) (by norm_num),
      Real.rpow_logb zero_lt_two (by norm_num) hr, div_mul_cancel₀ _ (by positivity)]
  have hlog := Real.logb_le_logb_of_le one_lt_two hd (le_add_of_nonneg_right zero_le_one)
  have hpow := Real.rpow_le_rpow_of_exponent_le ((one_le_div zero_lt_two).mpr hn)
    (add_le_add_left hlog 1)
  linarith only [scale d hd, scale (d + 1) (by positivity), mul_le_mul_of_nonneg_right hpow hd.le]

/-- **The Kalai–Kleitman bound.** A connected layer family of rank `d ≥ 1` and length `N` on
`n` points has `N + 1 ≤ n ^ (log₂ d + 1)`. -/
theorem length_add_one_le_rpow (hL : V.IsConnectedLayerFamily d N L) (hd : 1 ≤ d) :
    (N : ℝ) + 1 ≤ (#V : ℝ) ^ (Real.logb 2 d + 1) := by
  classical
  induction V using Finset.strongInductionOn generalizing d N L with
  | _ V ih =>
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  by_cases hd₀ : d = 0
  · subst d
    simpa using (Nat.cast_le (α := ℝ)).mpr hL.length_add_one_le_choose
  have hn : 2 ≤ #V := by
    have := powersetCard_nonempty.mp ((hL.layer_nonempty N le_rfl).mono (hL.layer_subset N le_rfl))
    omega
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hd₀)
  have hexp {r : ℝ} (hr : 1 ≤ r) : 0 ≤ Real.logb 2 r + 1 :=
    add_nonneg (Real.logb_nonneg one_lt_two hr) zero_le_one
  have hrec : N + 1 ≤ 2 * ⌊((#V : ℝ) / 2) ^ (Real.logb 2 (d + 1 : ℝ) + 1)⌋₊ +
      ⌊(#V : ℝ) ^ (Real.logb 2 d + 1)⌋₊ := by
    apply hL.length_add_one_le_of_half_card
    · intro W hW hw M K hK
      have hWV : W ⊂ V := ssubset_of_subset_of_ne hW (by rintro rfl; omega)
      apply Nat.le_floor
      push_cast
      refine (ih W hWV hK hd).trans ?_
      rw [Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow (by positivity) (by rw [le_div_iff₀' zero_lt_two]; exact_mod_cast hw)
        (hexp (le_add_of_nonneg_left (Nat.cast_nonneg d)))
    · intro e he M K hK
      apply Nat.le_floor
      push_cast
      exact (ih _ (erase_ssubset he) hK (by omega)).trans (Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (hexp hd'))
  have h := (Nat.cast_le (α := ℝ)).mpr hrec
  push_cast at h ⊢
  refine h.trans (le_trans ?_ (two_mul_half_rpow_add_rpow_le (by exact_mod_cast hn)
    (zero_lt_one.trans_le hd')))
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
    (Nat.floor_le (by positivity))

end Finset.IsConnectedLayerFamily
