/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Probability.Distributions.Binomial.Pascal
import TauCeti.Probability.Distributions.Binomial.ReflectedTail

/-!
# Adapted indicators are dominated by a binomial law

Let `α` be a finite type and let `ω : Fin N → α` be an outcome of `N` draws, with all outcomes
equally likely. For each time `t : Fin N` let `Y t ω` be a Boolean that depends only on the
draws `ω s` with `s ≤ t`, and let `C ω = #{t ∈ S | Y t ω = true}` count the times of a set `S`
at which `Y` is `true`.

* If, for each `t ∈ S` and each outcome, at most a proportion `p` of the values of the draw `t`
  (the other draws fixed) make `Y t` true, then `P(C ≥ k) ≤ P(B ≥ k)` for each `k`, with
  `B ~ Bin(#S, p)`.
* If that proportion is always at least `p`, then `P(C ≤ k) ≤ P(B ≤ k)` for each `k`.

The probabilities are compared as counts: the number of outcomes in the event is at most the
binomial mass times the number `Fintype.card (Fin N → α)` of all outcomes. So the statements
also hold for an empty `α`.

## Main statements

* `TauCeti.Probability.card_card_filter_ge_le_binomial_of_adapted`: the upper tails.
* `TauCeti.Probability.card_card_filter_le_le_binomial_of_adapted`: the lower tails.

## Implementation notes

The upper tail is proved by induction on `N` for the shifted count `c + C`, for all `c` and `k`.
The step fixes the first draw `a` and applies the induction hypothesis to the remaining draws,
with the shift `c + 1` when time `0` is in `S` and `Y 0` is true at `a`, and `c` otherwise.
Averaging over `a` and Pascal's rule `TauCeti.Probability.binomial_add_one_real_apply` close the
step, because the shifted tail of the binomial law grows with the shift. The lower tail follows
from the upper tail for the negated indicators and the probability `1 - p`.

## References

* Y. Azar, A. Z. Broder, A. R. Karlin, E. Upfal, *Balanced allocations*, SIAM J. Comput. 29
  (1999), 180-200, Lemma 3.1.
* M. Mitzenmacher, A. W. Richa, R. Sitaraman, *The power of two random choices: a survey of
  techniques and results*, in Handbook of Randomized Computing, Kluwer, 2001, 255-312, Lemma 2.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Probability

variable {α : Type*} [Fintype α]

/-- Average over one draw: if at most a proportion `p` of the values `a` satisfy `Z a`, and
`g c ≤ g (c + 1)`, then the sum of `g (c + [Z a])` over all `a` is at most
`Fintype.card α * (p * g (c + 1) + (1 - p) * g c)`. -/
private lemma sum_add_ite_le (p : unitInterval) {g : ℕ → ℝ} {c : ℕ} (hg : g c ≤ g (c + 1))
    (Z : α → Prop) [DecidablePred Z] (hZ : (#{a | Z a} : ℝ) ≤ p * Fintype.card α) :
    ∑ a, g (c + if Z a then 1 else 0) ≤ Fintype.card α * (p * g (c + 1) + (1 - p) * g c) := by
  have h (a : α) : g (c + if Z a then 1 else 0) = g c + if Z a then g (c + 1) - g c else 0 := by
    split_ifs <;> simp
  have hsum : ∑ a, g (c + if Z a then 1 else 0) =
      Fintype.card α * g c + #{a | Z a} * (g (c + 1) - g c) := by
    simp [h, sum_add_distrib, sum_ite, mul_sub]
  rw [hsum]
  nlinarith [mul_le_mul_of_nonneg_right hZ (sub_nonneg.2 hg)]

/-- If the shifted upper tail bound holds for `N` draws, then for `N + 1` draws the number of
outcomes with `k ≤ c + C` is at most the sum, over the values `a` of the first draw, of the
bounds for `N` draws with the times `{t | t.succ ∈ S}` and the shift `c + 1` when `0 ∈ S` and
`Y 0` is true on the constant outcome `a`, and the shift `c` otherwise. -/
private lemma card_le_sum_of_succ {N : ℕ} (p : unitInterval) (S : Finset (Fin (N + 1)))
    (Y : Fin (N + 1) → (Fin (N + 1) → α) → Bool)
    (hY : ∀ t ∈ S, ∀ ω ω', (∀ s ≤ t, ω s = ω' s) → Y t ω = Y t ω')
    (hp : ∀ t ∈ S, ∀ ω, (#{a | Y t (Function.update ω t a) = true} : ℝ) ≤ p * Fintype.card α)
    (ih : ∀ (S : Finset (Fin N)) (Y : Fin N → (Fin N → α) → Bool),
      (∀ t ∈ S, ∀ ω ω', (∀ s ≤ t, ω s = ω' s) → Y t ω = Y t ω') →
      (∀ t ∈ S, ∀ ω, (#{a | Y t (Function.update ω t a) = true} : ℝ) ≤ p * Fintype.card α) →
      ∀ c k : ℕ, (#{ω | k ≤ c + #{t ∈ S | Y t ω = true}} : ℝ) ≤
        Bin(#S, p).real {j | k ≤ c + j} * Fintype.card (Fin N → α))
    (c k : ℕ) :
    (#{ω | k ≤ c + #{t ∈ S | Y t ω = true}} : ℝ) ≤
      (∑ a, Bin(#({t | t.succ ∈ S} : Finset (Fin N)), p).real
        {j | k ≤ (c + if 0 ∈ S ∧ Y 0 (fun _ => a) = true then 1 else 0) + j}) *
        Fintype.card (Fin N → α) := by
  have hsplit (P : Fin (N + 1) → Prop) [DecidablePred P] : #{t ∈ S | P t} =
      (if 0 ∈ S ∧ P 0 then 1 else 0) + #{t ∈ ({t | t.succ ∈ S} : Finset (Fin N)) | P t.succ} := by
    conv_lhs => rw [← filter_univ_mem S]
    rw [filter_filter, Fin.card_filter_univ_succ', filter_filter]
  have hZ (a : α) (ω' : Fin N → α) :
      (0 ∈ S ∧ Y 0 (Fin.cons a ω') = true) ↔ (0 ∈ S ∧ Y 0 (fun _ => a) = true) :=
    and_congr_right fun h0 => by
      rw [hY 0 h0 _ (fun _ => a) fun s hs => by rw [Fin.le_zero_iff.1 hs, Fin.cons_zero]]
  -- split the outcome into its first draw `a` and the remaining draws `ω'`
  have hsum : (#{ω | k ≤ c + #{t ∈ S | Y t ω = true}} : ℝ) =
      ∑ a, (#{ω' | k ≤ c + #{t ∈ S | Y t (Fin.cons a ω') = true}} : ℝ) := by
    simp only [natCast_card_filter]
    rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    -- the sides differ only in the `Fintype` instance of `Fin N → α`, which is
    -- `Pi.instFintype` for the family `fun i => (fun _ => α) i.succ` on the left
    rfl
  rw [hsum, sum_mul]
  refine sum_le_sum fun a _ => ?_
  simp_rw [hsplit, hZ, ← add_assoc]
  refine ih _ (fun t ω' => Y t.succ (Fin.cons a ω'))
    (fun t ht ω₁ ω₂ h => hY _ (mem_filter.1 ht).2 _ _ fun s hs => ?_)
    (fun t ht ω' => by simpa only [Fin.cons_update] using hp _ (mem_filter.1 ht).2 _) _ k
  cases s using Fin.cases with
  | zero => simp
  | succ s => simpa using h s (Fin.succ_le_succ_iff.1 hs)

/-- If `Y 0` depends only on the draw `0` and at most a proportion `p` of the values of that
draw make it true, then at most `p * Fintype.card α` values `a` satisfy `0 ∈ S` and make
`Y 0` true on the constant outcome `a`. -/
private lemma card_filter_const_le {N : ℕ} (p : unitInterval) {S : Finset (Fin (N + 1))}
    {Y : Fin (N + 1) → (Fin (N + 1) → α) → Bool}
    (hY : ∀ t ∈ S, ∀ ω ω', (∀ s ≤ t, ω s = ω' s) → Y t ω = Y t ω')
    (hp : ∀ t ∈ S, ∀ ω, (#{a | Y t (Function.update ω t a) = true} : ℝ) ≤ p * Fintype.card α) :
    (#{a | 0 ∈ S ∧ Y 0 (fun _ => a) = true} : ℝ) ≤ p * Fintype.card α := by
  by_cases h0 : 0 ∈ S
  swap
  · simpa [h0] using mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg (Fintype.card α))
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · simp
  refine le_of_eq_of_le ?_ (hp 0 h0 fun _ => a₀)
  congr 2
  refine filter_congr fun a _ => ?_
  rw [and_iff_right h0, hY 0 h0 _ _ fun s hs => ?_]
  simp [Fin.le_zero_iff.1 hs]

/-- The upper tail bound for the count shifted by `c`. The induction on `N` needs the shift. -/
private theorem card_le_add_card_filter_le_binomial (p : unitInterval) : ∀ {N : ℕ}
    (S : Finset (Fin N)) (Y : Fin N → (Fin N → α) → Bool),
    (∀ t ∈ S, ∀ ω ω', (∀ s ≤ t, ω s = ω' s) → Y t ω = Y t ω') →
    (∀ t ∈ S, ∀ ω, (#{a | Y t (Function.update ω t a) = true} : ℝ) ≤ p * Fintype.card α) →
    ∀ c k : ℕ, (#{ω | k ≤ c + #{t ∈ S | Y t ω = true}} : ℝ) ≤
      Bin(#S, p).real {j | k ≤ c + j} * Fintype.card (Fin N → α)
  | 0, S, Y, _, _, c, k => by
    obtain rfl := Finset.eq_empty_of_isEmpty S
    by_cases hkc : k ≤ c <;> simp [hkc, binomial_zero, measureReal_def]
  | N + 1, S, Y, hY, hp, c, k => by
    refine (card_le_sum_of_succ p S Y hY hp
      (fun S' Y' hY' hp' => card_le_add_card_filter_le_binomial p S' Y' hY' hp') c k).trans ?_
    have hcard : (Fintype.card (Fin (N + 1) → α) : ℝ) =
        Fintype.card α * Fintype.card (Fin N → α) := by
      rw [← Fintype.card_congr (Fin.consEquiv fun _ => α), Fintype.card_prod, Nat.cast_mul]
    have hS : #S = (if 0 ∈ S then 1 else 0) + #({t | t.succ ∈ S} : Finset (Fin N)) := by
      conv_lhs => rw [← filter_univ_mem S]
      rw [Fin.card_filter_univ_succ']
    rw [hcard, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    by_cases h0 : 0 ∈ S
    · have hset : (· + 1) ⁻¹' {j | k ≤ c + j} = {j | k ≤ c + 1 + j} := by
        ext j
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        omega
      rw [hS, ite_eq_left h0, add_comm 1, binomial_add_one_real_apply, hset]
      refine (sum_add_ite_le p
        (g := fun x => Bin(#({t | t.succ ∈ S} : Finset (Fin N)), p).real {j | k ≤ x + j})
        (measureReal_mono fun j hj => ?_) _ (card_filter_const_le p hY hp)).trans_eq (by ring)
      simp only [Set.mem_ofPred_eq] at hj ⊢
      omega
    · rw [hS, ite_eq_right h0, zero_add]
      simp [h0, nsmul_eq_mul, mul_comm]

/-- **Domination of adapted indicators by a binomial law, upper tails.** Let `Y t` depend only
on the draws up to time `t`, for each `t ∈ S`. If, for each `t ∈ S` and each outcome `ω`, at
most a proportion `p` of the values `a` of the draw `t` give `Y t (Function.update ω t a) = true`,
then the number of outcomes with at least `k` times `t ∈ S` where `Y t` is true is at most
`P(B ≥ k)` times the number of outcomes, for `B ~ Bin(#S, p)`. -/
theorem card_card_filter_ge_le_binomial_of_adapted {N : ℕ} (S : Finset (Fin N))
    (Y : Fin N → (Fin N → α) → Bool)
    (hY : ∀ t ∈ S, ∀ ω ω', (∀ s ≤ t, ω s = ω' s) → Y t ω = Y t ω') (p : unitInterval)
    (hp : ∀ t ∈ S, ∀ ω, (#{a | Y t (Function.update ω t a) = true} : ℝ) ≤ p * Fintype.card α)
    (k : ℕ) :
    (#{ω | k ≤ #{t ∈ S | Y t ω = true}} : ℝ) ≤
      Bin(#S, p).real {j | k ≤ j} * Fintype.card (Fin N → α) := by
  simpa using card_le_add_card_filter_le_binomial p S Y hY hp 0 k

/-- **Domination of adapted indicators by a binomial law, lower tails.** Let `Y t` depend only
on the draws up to time `t`, for each `t ∈ S`. If, for each `t ∈ S` and each outcome `ω`, at
least a proportion `p` of the values `a` of the draw `t` give `Y t (Function.update ω t a) = true`,
then the number of outcomes with at most `k` times `t ∈ S` where `Y t` is true is at most
`P(B ≤ k)` times the number of outcomes, for `B ~ Bin(#S, p)`. -/
theorem card_card_filter_le_le_binomial_of_adapted {N : ℕ} (S : Finset (Fin N))
    (Y : Fin N → (Fin N → α) → Bool)
    (hY : ∀ t ∈ S, ∀ ω ω', (∀ s ≤ t, ω s = ω' s) → Y t ω = Y t ω') (p : unitInterval)
    (hp : ∀ t ∈ S, ∀ ω, (p : ℝ) * Fintype.card α ≤ #{a | Y t (Function.update ω t a) = true})
    (k : ℕ) :
    (#{ω | #{t ∈ S | Y t ω = true} ≤ k} : ℝ) ≤
      Bin(#S, p).real {j | j ≤ k} * Fintype.card (Fin N → α) := by
  -- at most `k` true values among `#S` means at least `#S - k` false values
  have hset : #{ω | #{t ∈ S | Y t ω = true} ≤ k} =
      #{ω | #S - k ≤ #{t ∈ S | (!Y t ω) = true}} := by
    refine congrArg card (filter_congr fun ω _ => ?_)
    have := card_filter_add_card_filter_not (s := S) fun t : Fin N => Y t ω = true
    simp only [Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this ⊢
    omega
  rw [hset, binomial_real_le_eq_binomial_symm_real_sub_le]
  refine card_card_filter_ge_le_binomial_of_adapted S (fun t ω => !Y t ω)
    (fun t ht ω ω' h => by rw [hY t ht ω ω' h]) (σ p) (fun t ht ω => ?_) _
  have hc := card_filter_add_card_filter_not (s := univ) fun a : α =>
    Y t (Function.update ω t a) = true
  simp only [Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, card_univ] at hc ⊢
  have hc' : (#{a | Y t (Function.update ω t a) = true} : ℝ) +
      #{a | Y t (Function.update ω t a) = false} = Fintype.card α := by
    exact_mod_cast hc
  rw [coe_symm_eq]
  nlinarith [hp t ht ω]

end TauCeti.Probability
