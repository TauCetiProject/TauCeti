/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.MarkovChain.Separation
public import TauCeti.Probability.MarkovChain.StrongStationaryTime
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Prod
import TauCeti.Probability.MarkovChain.CoverTime
import TauCeti.Probability.MarkovChain.Filtered.Path
import TauCeti.Probability.MarkovChain.Filtered.Randomized
import TauCeti.Probability.MarkovChain.Separation.CouponCollector
import TauCeti.Probability.MarkovChain.StrongStationaryTime.Duality

/-!
# The top-to-random shuffle

A deck of `n` cards is described by a permutation `σ` of `Fin n`: the card at position `i` is
`σ i`, and position `0` is the top. One step of the *top-to-random shuffle* takes the top card and
inserts it at a uniform position `k`, so that the cards at positions `1, …, k` move up by one. In
formulas, `σ` becomes `σ * Fin.cycleRange k`. This is a random walk on the symmetric group, and the
uniform law is stationary for `n ≥ 1`.

Follow the card that is at the bottom at time `0`. Cards inserted below it are in uniform random
order among themselves, whatever has been observed so far, so when that card reaches the top and is
itself inserted, the whole deck is in uniform random order. The time one step after the original
bottom card reaches the top is therefore a strong stationary time. When there are `j` cards below
the original bottom card, the next card is inserted below it with probability `(j + 1) / n`. These
are the probabilities of finding a new coupon for a collector of `n` coupons, in reverse order, and
the tail of the strong stationary time has the coupon collector's bound `n (1 - 1/n) ^ t`.

## Main definitions

* `TauCeti.Probability.topToRandom n`: the transition kernel of the shuffle.

## Main statements

* `TauCeti.Probability.topToRandom_apply`: one step from `σ` gives `σ * Fin.cycleRange k` for a
  uniform position `k`.
* `TauCeti.Probability.invariant_topToRandom`: the uniform law is stationary.
* `TauCeti.Probability.isStrongStationaryTime_topToRandom`: one step after the original bottom card
  reaches the top is a strong stationary time.
* `TauCeti.Probability.sepDist_topToRandom_le`: `s_σ(t) ≤ n (1 - 1/n) ^ t`.
* `TauCeti.Probability.tvToStationary_topToRandom_le_exp_neg`: `d(t) ≤ exp (-c)` for
  `t ≥ n log n + c n`.
* `TauCeti.Probability.mixingTime_topToRandom_le`: `t_mix(ε) ≤ ⌈n log n + n log (1/ε)⌉`.

## References

* D. Aldous and P. Diaconis, *Shuffling cards and stopping times*, Amer. Math. Monthly 93 (1986),
  333–348.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 6.1, Proposition 6.1 and
  Section 6.5.3.
-/

public section

open MeasureTheory ProbabilityTheory Function Equiv
open scoped ENNReal

namespace TauCeti.Probability

section Kernel

variable (n : ℕ) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- The top-to-random shuffle: the top card is inserted at a uniform position. -/
noncomputable def topToRandom : Kernel (Perm (Fin n)) (Perm (Fin n)) :=
  Measure.multiplicativeWalk ((uniformOn (Set.univ : Set (Fin n))).map Fin.cycleRange)

omit [MeasurableSingletonClass (Perm (Fin n))] in
/-- The top-to-random shuffle is the random walk whose increment is the cycle of a uniform initial
segment of positions. -/
theorem topToRandom_eq_multiplicativeWalk :
    topToRandom n =
      Measure.multiplicativeWalk ((uniformOn (Set.univ : Set (Fin n))).map Fin.cycleRange) := (rfl)

/-- One step of the top-to-random shuffle from `σ` gives `σ * Fin.cycleRange k` for a uniform
position `k`. -/
theorem topToRandom_apply (σ : Perm (Fin n)) :
    topToRandom n σ =
      (uniformOn (Set.univ : Set (Fin n))).map fun k ↦ σ * Fin.cycleRange k := by
  rw [topToRandom_eq_multiplicativeWalk, Measure.multiplicativeWalk_apply,
    Measure.map_map .of_discrete .of_discrete]
  rfl

instance [NeZero n] : IsMarkovKernel (topToRandom n) :=
  Measure.isMarkovKernel_multiplicativeWalk _

/-- For `n ≥ 1`, the uniform law on the orders of the deck is stationary for the top-to-random
shuffle. -/
theorem invariant_topToRandom [NeZero n] :
    (topToRandom n).Invariant (uniformOn Set.univ) := by
  have : (uniformOn (Set.univ : Set (Perm (Fin n)))).IsMulRightInvariant :=
    ⟨fun σ ↦ (Equiv.mulRight σ).map_uniformOn_univ⟩
  exact Measure.invariant_multiplicativeWalk_of_isMulRightInvariant _ _

end Kernel

/-! ### The order of the cards below the original bottom card -/

section FixBelow

variable {n : ℕ} {r : ℕ} {k p : Fin n}

/-- The permutations that fix the positions smaller than `r`. -/
private def fixBelow (n r : ℕ) : Set (Perm (Fin n)) := {g | ∀ i : Fin n, (i : ℕ) < r → g i = i}

private theorem cycleRange_lt_iff (hk : (k : ℕ) < r) (i : Fin n) :
    (Fin.cycleRange k i : ℕ) < r ↔ (i : ℕ) < r := by
  have : NeZero n := ⟨(Fin.pos k).ne'⟩
  rcases lt_trichotomy i k with h | rfl | h
  · rw [Fin.coe_cycleRange_of_lt h]
    have := Fin.lt_def.1 h
    omega
  · rw [Fin.cycleRange_self]
    simp only [Fin.val_zero]
    omega
  · rw [Fin.cycleRange_of_gt h]

/-- If inserting the top card at position `k` permutes the positions smaller than `r`, then it does
not change the relative order of the cards at the other positions. -/
private theorem bijOn_cycleRange_conj (hk : ∀ i, (Fin.cycleRange k i : ℕ) < r ↔ (i : ℕ) < r) :
    Set.BijOn (fun q : Perm (Fin n) × Fin n ↦ (Fin.cycleRange k)⁻¹ * q.1 * Fin.cycleRange q.2)
      (fixBelow n r ×ˢ {k}) (fixBelow n r) := by
  refine ⟨?_, ?_, fun g hg ↦ ⟨(Fin.cycleRange k * g * (Fin.cycleRange k)⁻¹, k), ⟨?_, rfl⟩, ?_⟩⟩
  · rintro ⟨g, _⟩ ⟨hg, rfl⟩ i hi
    simp only [Perm.mul_apply, hg _ ((hk i).2 hi), Perm.coe_inv, symm_apply_apply]
  · rintro ⟨g, _⟩ ⟨-, rfl⟩ ⟨g', _⟩ ⟨-, rfl⟩ h
    simpa using h
  · intro i hi
    have hj : ((Fin.cycleRange k)⁻¹ i : ℕ) < r := by
      rwa [← hk, Perm.coe_inv, apply_symm_apply]
    rw [Perm.mul_apply, Perm.mul_apply, hg _ hj]
    exact (Fin.cycleRange k).apply_symm_apply i
  · simp [mul_assoc]

/-- **Inserting the top card below the original bottom card.** The cards below position `p` are in
uniform random order, and the top card is inserted at a uniform position `k ≥ p`. Then the cards
below position `p - 1` are in uniform random order: from their order `g` one reads off the inserted
card and its position. -/
private theorem bijOn_cycleRange_insert (p : Fin n) :
    Set.BijOn (fun q : Perm (Fin n) × Fin n ↦ (Fin.cycleRange p)⁻¹ * q.1 * Fin.cycleRange q.2)
      (fixBelow n (p + 1) ×ˢ Set.Ici p) (fixBelow n p) := by
  have : NeZero n := ⟨(Fin.pos p).ne'⟩
  -- The new order sends the insertion position to `p`.
  have hpos {g : Perm (Fin n)} (hg : g ∈ fixBelow n (p + 1)) (k : Fin n) :
      ((Fin.cycleRange p)⁻¹ * g * Fin.cycleRange k) k = p := by
    rw [Perm.mul_apply, Perm.mul_apply, Fin.cycleRange_self, hg 0 (by simp), Perm.inv_def,
      Fin.cycleRange_symm_zero]
  refine ⟨?_, ?_, fun g hg ↦ ?_⟩
  · rintro ⟨g, k⟩ ⟨hg, hk⟩ i hi
    have hik : Fin.cycleRange k i = Fin.cycleRange p i := Fin.ext <| by
      rw [Fin.coe_cycleRange_of_lt (Fin.lt_def.2 hi),
        Fin.coe_cycleRange_of_lt ((Fin.lt_def.2 hi).trans_le hk)]
    have hlt : (Fin.cycleRange p i : ℕ) < p + 1 := by
      rw [Fin.coe_cycleRange_of_lt (Fin.lt_def.2 hi)]
      omega
    simp only [Perm.mul_apply, hik, hg _ hlt, Perm.coe_inv, symm_apply_apply]
  · rintro ⟨g, k⟩ ⟨hg, -⟩ ⟨g', k'⟩ ⟨hg', -⟩ h
    have h' : (Fin.cycleRange p)⁻¹ * g * Fin.cycleRange k =
        (Fin.cycleRange p)⁻¹ * g' * Fin.cycleRange k' := h
    obtain rfl : k = k' := by
      refine ((Fin.cycleRange p)⁻¹ * g * Fin.cycleRange k).injective ((hpos hg k).trans ?_)
      rw [h', hpos hg' k']
    simpa using h
  · -- Conversely, the insertion position is the preimage of `p`.
    set k := g⁻¹ p
    have hgk : g k = p := g.apply_symm_apply p
    have hk : p ≤ k := not_lt.1 fun h ↦ h.ne ((hg k (Fin.lt_def.1 h)).symm.trans hgk)
    refine ⟨(Fin.cycleRange p * g * (Fin.cycleRange k)⁻¹, k), ⟨fun i hi ↦ ?_, hk⟩, ?_⟩
    · obtain ⟨j, rfl⟩ := (Fin.cycleRange k).surjective i
      simp only [Perm.mul_apply, Perm.coe_inv, symm_apply_apply]
      rcases lt_trichotomy j k with hj | rfl | hj
      · rw [Fin.coe_cycleRange_of_lt hj] at hi
        have hjp : j < p := Fin.lt_def.2 (by omega)
        rw [hg j hjp]
        exact Fin.ext (by rw [Fin.coe_cycleRange_of_lt hjp, Fin.coe_cycleRange_of_lt hj])
      · rw [hgk, Fin.cycleRange_self, Fin.cycleRange_self]
      · rw [Fin.cycleRange_of_gt hj] at hi
        have := Fin.lt_def.1 (hk.trans_lt hj)
        omega
    · simp [mul_assoc]

end FixBelow

/-! ### Following the original bottom card -/

section Record

variable {n : ℕ}

/-- The record of the shuffle. Its first component is one plus the position of the original bottom
card, and `0` once that card has been inserted; its second component is a deck that agrees with the
current one above the original bottom card. -/
private def markStep (d : ℕ × Perm (Fin n)) (k : Fin n) : ℕ × Perm (Fin n) :=
  (if (k : ℕ) + 1 < d.1 then d.1 else d.1 - 1,
    d.2 * Fin.cycleRange ⟨min k (d.1 - 1), (min_le_left _ _).trans_lt k.isLt⟩)

private theorem markStep_of_lt {r : ℕ} {k : Fin n} (h : (k : ℕ) + 1 < r) (σ : Perm (Fin n)) :
    markStep (r, σ) k = (r, σ * Fin.cycleRange k) := by
  have hk : min (k : ℕ) (r - 1) = k := min_eq_left (by omega)
  simp only [markStep, h, ite_true, hk]

private theorem markStep_of_le {p k : Fin n} (h : p ≤ k) (σ : Perm (Fin n)) :
    markStep (p + 1, σ) k = ((p : ℕ), σ * Fin.cycleRange p) := by
  have h' := Fin.le_def.1 h
  have hk : min (k : ℕ) p = p := min_eq_right h'
  have hlt : ¬ (k : ℕ) + 1 < p + 1 := by omega
  simp only [markStep, hlt, ite_false, Nat.add_sub_cancel, hk]

private theorem markStep_zero (k : Fin n) (σ : Perm (Fin n)) : (markStep (0, σ) k).1 = 0 := by
  simp [markStep]

/-- **The record and the position of the original bottom card.** Shuffle a deck `σ` by inserting
the top card at the positions `u 1, u 2, …`. Either the original bottom card has been on top at an
earlier time and the record is `0`, or it has not, and the record is one plus its position. -/
private theorem markStep_spec [NeZero n] (σ : Perm (Fin n)) (u : ℕ → Fin n) (t : ℕ) :
    ((randomizedChain (fun _ ↦ (n, σ)) markStep u t).1 = 0 ∧
        ∃ s < t, randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k) u s 0 = σ ⊤) ∨
      ∃ p : Fin n, (randomizedChain (fun _ ↦ (n, σ)) markStep u t).1 = p + 1 ∧
        randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k) u t p = σ ⊤ ∧
        ∀ s < t, randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k) u s 0 ≠ σ ⊤ := by
  set X := randomizedChain (fun _ : Fin n ↦ σ) (fun g k ↦ g * Fin.cycleRange k) u with hX
  set R := randomizedChain (fun _ ↦ (n, σ)) markStep u with hR
  have hXs (t : ℕ) : X (t + 1) = X t * Fin.cycleRange (u (t + 1)) := randomizedChain_succ ..
  have hRs (t : ℕ) : R (t + 1) = markStep (R t) (u (t + 1)) := randomizedChain_succ ..
  induction t with
  | zero =>
    refine .inr ⟨⊤, ?_, ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    · rw [hR, randomizedChain_zero]
      have := NeZero.pos n
      simp only [Fin.val_top]
      omega
    · rw [hX, randomizedChain_zero]
  | succ t ih =>
    rcases ih with ⟨h0, s, hs, hs'⟩ | ⟨p, hp, hXp, hne⟩
    · refine .inl ⟨?_, s, hs.trans t.lt_succ_self, hs'⟩
      rw [hRs, ← Prod.mk.eta (p := R t), h0, markStep_zero]
    · rw [hRs, ← Prod.mk.eta (p := R t), hp, hXs]
      by_cases hp0 : p = 0
      · -- The original bottom card is on top and is inserted now.
        subst hp0
        exact .inl ⟨by rw [markStep_of_le (Fin.zero_le _), Fin.val_zero], t, t.lt_succ_self, hXp⟩
      · have hall : ∀ s < t + 1, X s 0 ≠ σ ⊤ := fun s hs ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
          · exact hne s h
          · exact fun h ↦ hp0 ((X s).injective (hXp.trans h.symm))
        rcases lt_or_ge (u (t + 1)) p with hu | hu
        · -- The top card is inserted above the original bottom card, which does not move.
          refine .inr ⟨p, by rw [markStep_of_lt (by have := Fin.lt_def.1 hu; omega)], ?_, hall⟩
          rw [Perm.mul_apply, Fin.cycleRange_of_gt hu, hXp]
        · -- The top card is inserted below the original bottom card, which moves up.
          have hp1 : 0 < (p : ℕ) := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
          refine .inr ⟨⟨p - 1, by omega⟩, ?_, ?_, hall⟩
          · rw [markStep_of_le hu]
            simp only
            omega
          · have hlt : (⟨p - 1, by omega⟩ : Fin n) < u (t + 1) :=
              Fin.lt_def.2 (by have := Fin.le_def.1 hu; simp only; omega)
            have hcyc : Fin.cycleRange (u (t + 1)) ⟨p - 1, by omega⟩ = p := Fin.ext <| by
              rw [Fin.coe_cycleRange_of_lt hlt]
              simp only
              omega
            rw [Perm.mul_apply, hcyc, hXp]

/-- The record reaches `0` one step after the original bottom card reaches the top. -/
private theorem hittingAfter_markStep_eq [NeZero n] (σ : Perm (Fin n)) (u : ℕ → Fin n) :
    hittingAfter (randomizedChain (fun _ ↦ (n, σ)) markStep u) (Prod.fst ⁻¹' {0}) 0 =
      hittingAfter (fun t ↦ randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k) u t 0)
        {σ ⊤} 0 + 1 := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  cases c with
  | top => simp
  | coe t =>
    rw [← Finset.coverTime_singleton, ← Nat.cast_withTop,
      Finset.natCast_lt_coverTime_add_one_iff (Finset.singleton_nonempty _), ← not_le,
      Nat.cast_withTop, Function.hittingAfter_le_iff]
    simp only [Set.mem_Icc, zero_le, true_and, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton, exists_eq_left, not_exists, not_and]
    refine ⟨fun h s hs hs' ↦ ?_, fun h s hs h0 ↦ ?_⟩
    · rcases markStep_spec σ u t with ⟨h0, -⟩ | ⟨-, -, -, hne⟩
      · exact h t le_rfl h0
      · exact hne s hs hs'
    · rcases markStep_spec σ u s with ⟨-, r, hr, hr'⟩ | ⟨p, hp, -⟩
      · exact h r (hr.trans_le hs) hr'
      · omega

end Record

/-! ### The law of the deck given the record -/

section Link

variable {n : ℕ} [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- The law of the deck when the cards at the positions smaller than `d.1` are those of `d.2`, and
the others are those of `d.2` in uniform random order. -/
private noncomputable def deckLink (n : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] : Kernel (ℕ × Perm (Fin n)) (Perm (Fin n)) where
  toFun d := (uniformOn (fixBelow n d.1)).map (d.2 * ·)
  measurable' := .of_discrete

private theorem deckLink_apply (r : ℕ) (σ : Perm (Fin n)) :
    deckLink n (r, σ) = (uniformOn (fixBelow n r)).map (σ * ·) := rfl

private instance : IsMarkovKernel (deckLink n) where
  isProbabilityMeasure := fun ⟨r, σ⟩ ↦ by
    have := isProbabilityMeasure_uniformOn (Set.toFinite (fixBelow n r)) ⟨1, fun _ _ ↦ rfl⟩
    rw [deckLink_apply]
    infer_instance

private theorem deckLink_zero (σ : Perm (Fin n)) : deckLink n (0, σ) = uniformOn Set.univ := by
  have h : fixBelow n 0 = Set.univ :=
    Set.eq_univ_of_forall fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
  rw [deckLink_apply, h]
  exact (Equiv.mulLeft σ).map_uniformOn_univ

private theorem deckLink_self (σ : Perm (Fin n)) : deckLink n (n, σ) = Measure.dirac σ := by
  have h : fixBelow n n = {1} := by
    ext g
    simp [fixBelow, Perm.ext_iff]
  have h1 : uniformOn ({1} : Set (Perm (Fin n))) = Measure.dirac 1 := by
    classical
    ext t ht
    rw [uniformOn_singleton, Measure.dirac_apply' _ ht, Set.indicator_apply, Pi.one_apply]
  rw [deckLink_apply, h, h1, Measure.map_dirac' .of_discrete, mul_one]

/-- Inserting the top card at a uniform position in `B` moves the link by the permutation `ρ` if
composition with the insertion is a bijection onto the orders that the new link allows. -/
private theorem map_deckLink_prod_uniformOn {r r' : ℕ} {B : Set (Fin n)} {ρ : Perm (Fin n)}
    (h : Set.BijOn (fun q : Perm (Fin n) × Fin n ↦ ρ⁻¹ * q.1 * Fin.cycleRange q.2)
      (fixBelow n r ×ˢ B) (fixBelow n r')) (σ : Perm (Fin n)) :
    ((deckLink n (r, σ)).prod (uniformOn B)).map (fun q ↦ q.1 * Fin.cycleRange q.2) =
      deckLink n (r', σ * ρ) := by
  have hprod : (deckLink n (r, σ)).prod (uniformOn B) =
      (uniformOn (fixBelow n r ×ˢ B)).map (Prod.map (σ * ·) id) := by
    rw [uniformOn_prod, ← Measure.map_prod_map _ _ .of_discrete measurable_id, Measure.map_id,
      deckLink_apply]
  rw [hprod, Measure.map_map .of_discrete .of_discrete, deckLink_apply, ← h.map_uniformOn,
    Measure.map_map .of_discrete .of_discrete]
  congr 1 with q : 1
  simp [mul_assoc]

/-- The link condition of the top-to-random shuffle at the record `d` may be checked on the fibres
of a map `X` of the insertion position on which the new record is a constant `e j`. -/
private theorem map_prod_deckLink_of_fibres {d : ℕ × Perm (Fin n)} (X : Fin n → Fin n)
    (e : Fin n → ℕ × Perm (Fin n)) (he : ∀ k, markStep d k = e (X k))
    (hs : ∀ k, ((deckLink n d).prod (uniformOn (X ⁻¹' {X k}))).map
      (fun q ↦ q.1 * Fin.cycleRange q.2) = deckLink n (e (X k))) :
    ((deckLink n d).prod (uniformOn (Set.univ : Set (Fin n)))).map
        (fun q ↦ (markStep d q.2, q.1 * Fin.cycleRange q.2)) =
      (uniformOn Set.univ).map (markStep d) ⊗ₘ deckLink n := by
  have hcond (j : Fin n) : (uniformOn (Set.univ : Set (Fin n)))[|X ⁻¹' {j}] =
      uniformOn (X ⁻¹' {j}) := by
    rw [uniformOn, cond_cond_eq_cond_inter .univ .of_discrete, Set.univ_inter, uniformOn]
  refine map_prod_eq_map_compProd_of_eq_sum (h := markStep) (e := e)
    (f := fun g k ↦ g * Fin.cycleRange k) .of_discrete .of_discrete
    (sum_meas_smul_cond_fiber (X := X) .of_discrete (uniformOn Set.univ)).symm
    (fun j _ ↦ ?_) fun j _ ↦ ?_
  · refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_cond_mem (Measurable.of_discrete (measurableSet_singleton j))] with k hk
    rw [he, Set.mem_singleton_iff.1 hk]
  · rcases (X ⁻¹' {j}).eq_empty_or_nonempty with hj | ⟨k, rfl⟩
    · simp [hj]
    · have := isProbabilityMeasure_uniformOn (Set.toFinite (X ⁻¹' {X k})) ⟨k, rfl⟩
      rw [hcond, Measure.prod_smul_right, Measure.map_smul _ .of_discrete, smul_apply,
        measure_univ, smul_eq_mul, mul_one, ← hs k]
      rfl

/-- **The link of the top-to-random shuffle.** Insert the top card of a deck of law `deckLink n d`
at a uniform position. Given the new record, the new deck has the law of the link at the new
record. -/
private theorem map_prod_deckLink (d : ℕ × Perm (Fin n)) :
    ((deckLink n d).prod (uniformOn (Set.univ : Set (Fin n)))).map
        (fun q ↦ (markStep d q.2, q.1 * Fin.cycleRange q.2)) =
      (uniformOn Set.univ).map (markStep d) ⊗ₘ deckLink n := by
  obtain ⟨r, σ⟩ := d
  by_cases hr : r = 0 ∨ n < r
  · -- The card is inserted above the original bottom card, or all cards are in random order.
    refine map_prod_deckLink_of_fibres id (markStep (r, σ)) (fun _ ↦ rfl) fun k ↦ ?_
    rcases hr with rfl | hr
    · have h := map_deckLink_prod_uniformOn (r := 0) (bijOn_cycleRange_conj (k := k) (by simp)) σ
      rw [id, Set.preimage_id, h, deckLink_zero, ← Prod.mk.eta (p := markStep (0, σ) k),
        markStep_zero, deckLink_zero]
    · rw [id, markStep_of_lt (by omega), Set.preimage_id]
      exact map_deckLink_prod_uniformOn (bijOn_cycleRange_conj (cycleRange_lt_iff (by omega))) σ
  · obtain ⟨p, rfl⟩ : ∃ p : Fin n, r = p + 1 := ⟨⟨r - 1, by omega⟩, by simp; omega⟩
    refine map_prod_deckLink_of_fibres (min p) (markStep (p + 1, σ)) (fun k ↦ ?_) fun k ↦ ?_
    · rcases le_total p k with h | h
      · rw [min_eq_left h, markStep_of_le h, markStep_of_le le_rfl]
      · rw [min_eq_right h]
    · rcases le_or_gt p k with h | h
      · have hfib : min p ⁻¹' {min p k} = Set.Ici p := by
          ext j
          simp [min_eq_left h]
        rw [hfib, min_eq_left h, markStep_of_le le_rfl]
        exact map_deckLink_prod_uniformOn (bijOn_cycleRange_insert p) σ
      · have hfib : min p ⁻¹' {min p k} = {k} := by
          ext j
          simp only [min_eq_right h.le, Set.mem_preimage, Set.mem_singleton_iff]
          refine ⟨fun hj ↦ ?_, by rintro rfl; exact min_eq_right h.le⟩
          rcases min_choice p j with h' | h'
          · exact absurd (h'.symm.trans hj) h.ne'
          · exact h'.symm.trans hj
        rw [hfib, min_eq_right h.le, markStep_of_lt (Nat.succ_lt_succ (Fin.lt_def.1 h))]
        exact map_deckLink_prod_uniformOn
          (bijOn_cycleRange_conj (cycleRange_lt_iff (Nat.lt_succ_of_lt (Fin.lt_def.1 h)))) σ

end Link

section StrongStationaryTime

variable {n : ℕ} [NeZero n] [MeasurableSpace (Perm (Fin n))]
  [MeasurableSingletonClass (Perm (Fin n))] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {U : ℕ → Ω → Fin n} {P : Measure Ω}

/-- **The top-to-random shuffle is in order one step after the original bottom card reaches the
top** (Aldous–Diaconis). Drive the shuffle, started at `σ`, by independent uniform insertion
positions `U 1, U 2, …`. One plus the first time when the card `σ ⊤`, which is at the bottom at
time `0`, is at position `0` is a strong stationary time for the uniform law. -/
theorem isStrongStationaryTime_topToRandom (hU : ∀ t, Measurable (U t)) (hindep : iIndepFun U P)
    (hlaw : ∀ t, HasLaw (U (t + 1)) (uniformOn Set.univ) P) (σ : Perm (Fin n)) :
    IsStrongStationaryTime (Filtration.naturalOfMeasurable U hU)
      (fun t ω ↦ randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k) (fun i ↦ U i ω) t)
      (uniformOn Set.univ)
      (fun ω ↦ hittingAfter (fun t ↦ randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k)
        (fun i ↦ U i ω) t 0) {σ ⊤} 0 + 1) P := by
  have h := isStrongStationaryTime_hittingAfter_randomizedChain (h := markStep)
    (f := fun g k ↦ g * Fin.cycleRange k) (Λ := deckLink n) (x := σ) (d₀ := (n, σ))
    (A := Prod.fst ⁻¹' {0}) (π := uniformOn Set.univ) hU hindep hlaw .of_discrete .of_discrete
    map_prod_deckLink (deckLink_self σ) .of_discrete
    (by rintro ⟨_, σ'⟩ rfl; exact deckLink_zero σ')
  simpa only [hittingAfter_markStep_eq] using h

omit [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] in
/-- One step of the record: it stays above `v` if it was above `v + 1`, or if it was `v + 1` and the
top card is inserted at one of the first `v` positions. -/
private theorem uniformOn_lt_markStep_le (v : ℕ) (d : ℕ × Perm (Fin n)) :
    uniformOn (Set.univ : Set (Fin n)) {k | v < (markStep d k).1} ≤
      v * (n : ℝ≥0∞)⁻¹ * {d : ℕ × Perm (Fin n) | v < d.1}.indicator 1 d +
        (n - v : ℕ) * (n : ℝ≥0∞)⁻¹ * {d : ℕ × Perm (Fin n) | v + 1 < d.1}.indicator 1 d := by
  obtain ⟨r, σ⟩ := d
  have hn : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rcases lt_trichotomy r (v + 1) with hr | rfl | hr
  · have : {k : Fin n | v < (markStep (r, σ) k).1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun k hk ↦ ?_
      simp only [markStep, Set.mem_ofPred_eq] at hk
      split_ifs at hk <;> omega
    rw [this, measure_empty]
    exact zero_le
  · have hsub : {k : Fin n | v < (markStep (v + 1, σ) k).1} ⊆
        (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < v : Finset (Fin n)) := fun k hk ↦ by
      simp only [markStep, Set.mem_ofPred_eq] at hk
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      split_ifs at hk <;> omega
    have hcard : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < v).card ≤ v := by
      simpa using Finset.card_le_card_of_injOn (t := Finset.range v) Fin.val (by simp [Set.MapsTo])
        Fin.val_injective.injOn
    refine (measure_mono hsub).trans ?_
    rw [uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin, ENNReal.div_eq_inv_mul]
    simp only [lt_add_one, ite_true, mul_one, lt_irrefl, ite_false, mul_zero, add_zero]
    rw [mul_comm]
    gcongr
  · rw [ite_eq_left (by omega), ite_eq_left hr, mul_one, mul_one, ← add_mul, ← Nat.cast_add]
    calc uniformOn Set.univ {k : Fin n | v < (markStep (r, σ) k).1} ≤ 1 := prob_le_one
      _ = n * (n : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top n)).symm
      _ ≤ (v + (n - v) : ℕ) * (n : ℝ≥0∞)⁻¹ := by
        gcongr
        omega

/-- The recursion for the tail of the record: if it exceeds `v` at time `t + 1`, then at time `t` it
exceeded `v + 1`, or it was `v + 1` and the next insertion was at one of the first `v` positions. -/
private theorem measure_lt_markStep_succ_le (hU : ∀ t, Measurable (U t)) (hindep : iIndepFun U P)
    (hlaw : ∀ t, HasLaw (U (t + 1)) (uniformOn Set.univ) P) (σ : Perm (Fin n)) (t v : ℕ) :
    P {ω | v < (randomizedChain (fun _ ↦ (n, σ)) markStep (fun i ↦ U i ω) (t + 1)).1} ≤
      v * (n : ℝ≥0∞)⁻¹ *
          P {ω | v < (randomizedChain (fun _ ↦ (n, σ)) markStep (fun i ↦ U i ω) t).1} +
        (n - v : ℕ) * (n : ℝ≥0∞)⁻¹ *
          P {ω | v + 1 < (randomizedChain (fun _ ↦ (n, σ)) markStep (fun i ↦ U i ω) t).1} := by
  have := hindep.isProbabilityMeasure
  set R := fun (t : ℕ) ω ↦ randomizedChain (fun _ ↦ (n, σ)) markStep (fun i ↦ U i ω) t
  -- The record is a Markov chain.
  let κ : Kernel (ℕ × Perm (Fin n)) (ℕ × Perm (Fin n)) :=
    (Kernel.id ×ₖ Kernel.const _ (uniformOn (Set.univ : Set (Fin n)))).map (uncurry markStep)
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ .of_discrete
  have hκ (d : ℕ × Perm (Fin n)) : κ d = (uniformOn Set.univ).map (markStep d) :=
    Kernel.map_id_prod_const_apply _ _ .of_discrete d
  have hR : IsMarkovChain (Filtration.naturalOfMeasurable U hU) R κ P :=
    isMarkovChain_randomizedChain measurable_const .of_discrete hU hindep hlaw fun d ↦ (hκ d).symm
  have hmap (t v : ℕ) : P {ω | v < (R t ω).1} = P.map (R t) {d | v < d.1} := by
    rw [Measure.map_apply hR.adapted.measurable .of_discrete]
    rfl
  have hstep : P.map (R (t + 1)) = κ ∘ₘ P.map (R t) := by
    simpa using hR.map_restrict_add t 1 MeasurableSet.univ
  calc P {ω | v < (R (t + 1) ω).1}
      = ∫⁻ d, uniformOn (Set.univ : Set (Fin n)) {k | v < (markStep d k).1} ∂P.map (R t) := by
        rw [hmap, hstep, Measure.bind_apply .of_discrete (Kernel.aemeasurable _)]
        refine lintegral_congr fun d ↦ ?_
        rw [hκ, Measure.map_apply .of_discrete .of_discrete]
        rfl
    _ ≤ v * (n : ℝ≥0∞)⁻¹ * P {ω | v < (R t ω).1} +
          (n - v : ℕ) * (n : ℝ≥0∞)⁻¹ * P {ω | v + 1 < (R t ω).1} := by
        refine (lintegral_mono (uniformOn_lt_markStep_le v)).trans_eq ?_
        rw [lintegral_add_left .of_discrete, lintegral_const_mul _ .of_discrete,
          lintegral_const_mul _ .of_discrete, lintegral_indicator_one .of_discrete,
          lintegral_indicator_one .of_discrete, hmap, hmap]

/-- **The tail of the record.** After `t` steps the record exceeds `v` with probability at most
`(n - v) (1 - 1/n) ^ t`. For `v = 0` this is the bound for the tail of the strong stationary time,
and the values `v > 0` make the induction close. -/
private theorem measure_lt_markStep_le (hU : ∀ t, Measurable (U t)) (hindep : iIndepFun U P)
    (hlaw : ∀ t, HasLaw (U (t + 1)) (uniformOn Set.univ) P) (σ : Perm (Fin n)) (t v : ℕ) :
    P {ω | v < (randomizedChain (fun _ ↦ (n, σ)) markStep (fun i ↦ U i ω) t).1} ≤
      (n - v : ℕ) * ((n - 1 : ℕ) * (n : ℝ≥0∞)⁻¹) ^ t := by
  have := hindep.isProbabilityMeasure
  induction t generalizing v with
  | zero =>
    rcases le_or_gt n v with hv | hv
    · simp [randomizedChain_zero, hv.not_gt]
    · rw [pow_zero, mul_one]
      exact prob_le_one.trans (Nat.one_le_cast.2 (by omega))
  | succ t ih =>
    refine (measure_lt_markStep_succ_le hU hindep hlaw σ t v).trans
      ((add_le_add (mul_le_mul_right (ih v) _) (mul_le_mul_right (ih (v + 1)) _)).trans_eq ?_)
    rcases le_or_gt n v with hv | hv
    · simp [Nat.sub_eq_zero_of_le hv]
    have h : ((n - 1 : ℕ) : ℝ≥0∞) = v + (n - (v + 1) : ℕ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [pow_succ, h]
    ring

omit [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] in
/-- **The tail of the strong stationary time.** The probability that the original bottom card has
not been on top at any time before `t`, so that the strong stationary time exceeds `t`, is at most
`n (1 - 1/n) ^ t`. -/
theorem measureReal_lt_hittingAfter_topToRandom_le (hU : ∀ t, Measurable (U t))
    (hindep : iIndepFun U P) (hlaw : ∀ t, HasLaw (U (t + 1)) (uniformOn Set.univ) P)
    (σ : Perm (Fin n)) (t : ℕ) :
    P.real {ω | (t : WithTop ℕ) <
        hittingAfter (fun t ↦ randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k)
          (fun i ↦ U i ω) t 0) {σ ⊤} 0 + 1} ≤ n * (1 - 1 / (n : ℝ)) ^ t := by
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hsub : {ω | (t : WithTop ℕ) <
      hittingAfter (fun t ↦ randomizedChain (fun _ ↦ σ) (fun g k ↦ g * Fin.cycleRange k)
        (fun i ↦ U i ω) t 0) {σ ⊤} 0 + 1} ⊆
      {ω | 0 < (randomizedChain (fun _ ↦ (n, σ)) markStep (fun i ↦ U i ω) t).1} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, ← hittingAfter_markStep_eq, Nat.cast_withTop] at hω
    exact Nat.pos_of_ne_zero (Function.notMem_of_lt_hittingAfter (Nat.zero_le t) hω)
  have hq : 1 - 1 / (n : ℝ) = (n - 1 : ℕ) / n := by
    rw [Nat.cast_pred (NeZero.pos n), sub_div, div_self hn]
  rw [hq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (((measure_mono hsub).trans (measure_lt_markStep_le hU hindep hlaw σ t 0)).trans_eq ?_)
  rw [Nat.sub_zero, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (NeZero.pos n)), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- **Separation distance of the top-to-random shuffle.** For `n ≥ 1` and every initial order of the
deck, the separation distance to the uniform law after `t` shuffles is at most
`n (1 - 1/n) ^ t`. -/
theorem sepDist_topToRandom_le (n : ℕ) [NeZero n] [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (σ : Perm (Fin n)) (t : ℕ) :
    (topToRandom n).sepDist (uniformOn Set.univ) σ t ≤ n * (1 - 1 / (n : ℝ)) ^ t := by
  -- Realize the shuffle on the space of sequences of independent uniform insertion positions.
  have hU (t : ℕ) : Measurable fun ω : ℕ → Fin n ↦ ω t := measurable_pi_apply t
  have hindep : iIndepFun (fun t (ω : ℕ → Fin n) ↦ ω t)
      (Measure.infinitePi fun _ ↦ uniformOn (Set.univ : Set (Fin n))) :=
    iIndepFun_infinitePi (X := fun _ k ↦ k) fun _ ↦ measurable_id
  have hlaw (t : ℕ) : HasLaw (fun ω : ℕ → Fin n ↦ ω (t + 1)) (uniformOn Set.univ)
      (Measure.infinitePi fun _ ↦ uniformOn (Set.univ : Set (Fin n))) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin n)))
      (t + 1)).hasLaw
  have hX := isMarkovChain_randomizedChain (g := fun _ ↦ σ) (f := fun g k ↦ g * Fin.cycleRange k)
    measurable_const .of_discrete hU hindep hlaw fun σ ↦ (topToRandom_apply n σ).symm
  exact ((isStrongStationaryTime_topToRandom hU hindep hlaw σ).sepDist_le hX
    (invariant_topToRandom n) (fun g ↦ by rw [uniformOn_univ]; simp)
    (.of_forall fun ω ↦ by rw [randomizedChain_zero]) t).trans
    (measureReal_lt_hittingAfter_topToRandom_le hU hindep hlaw σ t)

/-- For `n ≥ 1` and `t ≥ n log n + c n`, the distance to stationarity of the top-to-random shuffle
at time `t` is at most `exp (-c)`. -/
theorem tvToStationary_topToRandom_le_exp_neg (n : ℕ) [NeZero n] [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] {t : ℕ} {c : ℝ} (ht : n * Real.log n + c * n ≤ t) :
    (topToRandom n).tvToStationary (uniformOn Set.univ) t ≤ Real.exp (-c) :=
  Kernel.tvToStationary_le_exp_neg_of_sepDist_le (sepDist_topToRandom_le n · t) ht

/-- **Mixing time of the top-to-random shuffle.** For `n ≥ 1` and `ε > 0`, the mixing time is at
most `⌈n log n + n log (1/ε)⌉₊`. -/
theorem mixingTime_topToRandom_le (n : ℕ) [NeZero n] [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] {ε : ℝ} (hε : 0 < ε) :
    (topToRandom n).mixingTime (uniformOn Set.univ) ε ≤
      ⌈n * Real.log n + n * Real.log (1 / ε)⌉₊ :=
  Kernel.mixingTime_le_ceil_mul_log_of_sepDist_le hε (sepDist_topToRandom_le n)

end StrongStationaryTime

end TauCeti.Probability
