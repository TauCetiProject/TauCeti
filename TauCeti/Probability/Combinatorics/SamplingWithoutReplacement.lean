/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Combinatorics.Enumerative.FixedSizeSampling
import TauCeti.Probability.McDiarmid.Basic

/-!
# Sampling without replacement

A uniformly random `s`-subset of a finite set `P` concentrates like an independent sample: if at
most `η · #P` elements of `P` lie in `E`, then for `γ ≥ 0` few `s`-subsets meet `E` in at least
`(η + γ) s` elements. Precisely, for `n = #P`, `r ∣ n` and `s = n / r`, at most
`(n + 1) exp (-2 γ² n / r²) C(n, s)` of the `s`-subsets do.

Independent sampling of `P` at rate `p` is the product measure `bernoulliPi P p` on `P → Bool`, of
Bernoulli measures each giving `true` probability `p`. A point `x` selects the subset of the
elements set to `true`, and its mass is the weight `p ^ #T (1 - p) ^ (#P - #T)` of that subset `T`,
so `TauCeti.card_filter_powersetCard_le_mul_sum_pow_mul_pow` compares fixed-size sampling with
events about the selected subset. Changing one
coordinate changes the number of selected elements of `E` by at most one, so Tau Ceti's
bounded-differences inequality bounds the probability that the count exceeds its mean
`p · #(P ∩ E)` by `t` by `exp (-2 t² / n)`. At rate `1 / r` the mean size of the sample is `s`, a
mode of the binomial law, and conditioning on size `s` costs the factor `n + 1`.

The product is taken over the elements of `P`, so the ambient type needs no countability and the
bounded-differences inequality applies directly. Mathlib's `ProbabilityTheory.setBernoulli` is the
same law on `Set α`, but its singleton masses are available only for countable index types.

## Main definitions

* `TauCeti.bernoulliPi P p`: independent sampling of `P` at rate `p`.
* `TauCeti.selected P x`: the subset of `P` selected by `x`.
* `TauCeti.countIn P E x`: the number of selected elements of `E`.

## Main results

* `TauCeti.bernoulliPi_real_singleton` and `TauCeti.bernoulliPi_real_setOf`: the mass
  of a point, and the probability of an event about the selected subset as a sum of these masses.
* `TauCeti.bernoulliPi_real_le_countIn_le`: the count exceeds its mean by `t` with probability at
  most `exp (-2 t² / #P)`.
* `TauCeti.card_filter_powersetCard_le_exp`: sampling without replacement.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti

variable {α : Type*}

/-- **Independent sampling of `P` at rate `p`**: the product over the elements of `P` of Bernoulli
measures on `Bool`, each giving `true` probability `p`. -/
noncomputable def bernoulliPi (P : Finset α) (p : I) : Measure (P → Bool) :=
  Measure.pi fun _ => Ber(true, false, p)

/-- Independent sampling is the product of the Bernoulli measures. -/
theorem bernoulliPi_def (P : Finset α) (p : I) :
    bernoulliPi P p = Measure.pi fun _ => Ber(true, false, p) :=
  (rfl)

instance isProbabilityMeasure_bernoulliPi (P : Finset α) (p : I) :
    IsProbabilityMeasure (bernoulliPi P p) := by
  rw [bernoulliPi_def]
  infer_instance

/-- The subset of `P` selected by `x`: the elements `i` with `x i = true`. -/
def selected (P : Finset α) (x : P → Bool) : Finset α :=
  (P.attach.filter fun i => x i).map (Function.Embedding.subtype _)

/-- The selected subset lies in `P`. -/
theorem selected_subset (P : Finset α) (x : P → Bool) : selected P x ⊆ P := by
  intro a ha
  simp only [selected, mem_map, mem_filter, mem_attach, true_and,
    Function.Embedding.coe_subtype] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact i.property

/-- The selected subset has one element for each coordinate set to `true`. -/
theorem card_selected (P : Finset α) (x : P → Bool) :
    #(selected P x) = #(univ.filter fun i : P => x i = true) := by
  simp [selected, card_map]

/-- **Singleton masses.** Independent sampling gives a point that selects a subset `T` the mass
`p ^ #T (1 - p) ^ (#P - #T)`. -/
theorem bernoulliPi_real_singleton (P : Finset α) (p : I) (x : P → Bool) :
    (bernoulliPi P p).real {x} =
      (p : ℝ) ^ #(selected P x) * (1 - p) ^ (#P - #(selected P x)) := by
  have hb (b : Bool) : (Ber(true, false, p) {b}).toReal = if b then (p : ℝ) else 1 - p := by
    cases b
    · rw [← measureReal_def, bernoulliMeasure_real_apply_singleton_right p (by decide)]
      simp
    · rw [← measureReal_def, bernoulliMeasure_real_apply_singleton_left p (by decide)]
      simp
  rw [bernoulliPi_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [hb]
  rw [Finset.prod_ite, prod_const, prod_const, card_selected]
  congr 2
  have h := card_filter_add_card_filter_not (s := (univ : Finset P)) fun i => x i = true
  rw [card_univ, Fintype.card_coe] at h
  simp only [Bool.not_eq_true] at h ⊢
  omega

/-- Membership in the selected subset. -/
theorem mem_selected {P : Finset α} {x : P → Bool} {a : α} :
    a ∈ selected P x ↔ ∃ h : a ∈ P, x ⟨a, h⟩ = true := by
  simp [selected]

/-- Selecting by the indicator of `T ⊆ P` gives `T`. -/
theorem selected_indicator [DecidableEq α] {P T : Finset α} (hT : T ⊆ P) :
    selected P (fun i => decide ((i : α) ∈ T)) = T := by
  ext a
  simp only [mem_selected, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hT h, h⟩⟩

/-- The indicator of the selected subset is the selecting point. -/
theorem indicator_selected [DecidableEq α] (P : Finset α) (x : P → Bool) :
    (fun i : P => decide ((i : α) ∈ selected P x)) = x := by
  funext i
  simp [mem_selected]

/-- **Events about the selected subset.** The probability that the selected subset has a property is
the sum of `p ^ #T (1 - p) ^ (#P - #T)` over the subsets `T` of `P` with the property. -/
theorem bernoulliPi_real_setOf (P : Finset α) (p : I) (Q : Finset α → Prop) [DecidablePred Q] :
    (bernoulliPi P p).real {x | Q (selected P x)} =
      ∑ T ∈ P.powerset.filter Q, (p : ℝ) ^ #T * (1 - p) ^ (#P - #T) := by
  classical
  have hset : {x | Q (selected P x)} = ↑(univ.filter fun x : P → Bool => Q (selected P x)) := by
    ext x; simp
  rw [hset, ← sum_measureReal_singleton]
  simp only [bernoulliPi_real_singleton]
  refine sum_bij' (fun x _ => selected P x) (fun T _ => fun i => decide ((i : α) ∈ T))
    (fun x hx => ?_) (fun T hT => ?_) (fun x _ => indicator_selected P x)
    (fun T hT => selected_indicator (mem_powerset.1 (mem_filter.1 hT).1)) (fun _ _ => rfl)
  · exact mem_filter.2 ⟨mem_powerset.2 (selected_subset P x), (mem_filter.1 hx).2⟩
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [selected_indicator (mem_powerset.1 (mem_filter.1 hT).1)]
    exact (mem_filter.1 hT).2

variable [DecidableEq α]

/-- The number of selected elements of `E`, as a sum over the coordinates. -/
noncomputable def countIn (P E : Finset α) (x : P → Bool) : ℝ :=
  ∑ i : P, if x i = true ∧ (i : α) ∈ E then 1 else 0

/-- The count, unfolded. -/
theorem countIn_def (P E : Finset α) (x : P → Bool) :
    countIn P E x = ∑ i : P, if x i = true ∧ (i : α) ∈ E then 1 else 0 :=
  (rfl)

/-- The count is the number of selected elements of `E`. -/
theorem countIn_eq_card (P E : Finset α) (x : P → Bool) :
    countIn P E x = #(selected P x ∩ E) := by
  rw [countIn_def, ← natCast_card_filter]
  congr 1
  refine card_bij (fun i _ => (i : α)) (fun i hi => ?_) (fun i _ j _ h => Subtype.ext h)
    (fun a ha => ?_)
  · obtain ⟨hx, hE⟩ := (mem_filter.1 hi).2
    exact mem_inter.2 ⟨mem_selected.2 ⟨i.property, hx⟩, hE⟩
  · obtain ⟨ha1, ha2⟩ := mem_inter.1 ha
    obtain ⟨h, hx⟩ := mem_selected.1 ha1
    exact ⟨⟨a, h⟩, mem_filter.2 ⟨mem_univ _, hx, ha2⟩, rfl⟩

/-- Changing one coordinate changes the count by at most one. -/
theorem abs_countIn_sub_le (P E : Finset α) (i : P) (x x' : P → Bool)
    (h : ∀ l, l ≠ i → x l = x' l) : |countIn P E x - countIn P E x'| ≤ 1 := by
  rw [countIn_def, countIn_def, ← sum_sub_distrib,
    sum_eq_single i (fun j _ hj => by rw [h j hj, sub_self])
    (fun hi => absurd (mem_univ i) hi)]
  split_ifs <;> norm_num

omit [DecidableEq α] in
/-- Each element is selected with probability `p`. -/
theorem bernoulliPi_real_eval (P : Finset α) (p : I) (i : P) :
    (bernoulliPi P p).real {x | x i = true} = p := by
  have h := (measurePreserving_eval (fun _ : P => Ber(true, false, p)) i).measureReal_preimage
    (s := {true}) (measurableSet_singleton _).nullMeasurableSet
  simpa [bernoulliPi_def, Set.preimage] using h

/-- The mean count is `p` times the number of elements of `P` in `E`. -/
theorem integral_countIn (P E : Finset α) (p : I) :
    ∫ x, countIn P E x ∂bernoulliPi P p = #(univ.filter fun i : P => (i : α) ∈ E) * p := by
  simp only [countIn_def]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  have hi (i : P) : ∫ x, (if x i = true ∧ (i : α) ∈ E then (1 : ℝ) else 0) ∂bernoulliPi P p =
      if (i : α) ∈ E then (p : ℝ) else 0 := by
    split_ifs with hE
    · simp only [hE, and_true]
      rw [← bernoulliPi_real_eval P p i, ← integral_indicator_one]
      · congr 1; ext x; simp [Set.indicator]
      · exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
    · simp [hE]
  simp only [hi, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]

/-- **Concentration of the count.** Under independent sampling of `P` at rate `p`, the number of
selected elements of `E` exceeds its mean by `t ≥ 0` with probability at most `exp (-2 t² / #P)`. -/
theorem bernoulliPi_real_le_countIn_le (P E : Finset α) (p : I) {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliPi P p).real {x | (∫ y, countIn P E y ∂bernoulliPi P p) + t ≤ countIn P E x} ≤
      Real.exp (-2 * t ^ 2 / #P) := by
  have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : P => Ber(true, false, p)) (countIn P E) (measurable_of_countable _) (fun _ => 1)
    (fun i x x' h => abs_countIn_sub_le P E i x x' h)
  have h := hsub.measure_ge_le ht
  have hset : {x | (∫ y, countIn P E y ∂bernoulliPi P p) + t ≤ countIn P E x} =
      {x | t ≤ countIn P E x -
        ∫ y, countIn P E y ∂Measure.pi fun _ : P => Ber(true, false, p)} := by
    ext x; simp only [Set.mem_ofPred_eq, bernoulliPi_def]; constructor <;> intro h <;> linarith
  rw [hset]
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [Real.toNNReal_one, one_pow, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rcases eq_or_ne (#P : ℝ) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp
    ring

/-- The coordinates in `E` are the elements of `P ∩ E`. -/
private theorem card_filter_coe_mem (P E : Finset α) :
    #(univ.filter fun i : P => (i : α) ∈ E) = #(P ∩ E) :=
  card_bij (fun i _ => (i : α)) (fun i hi => mem_inter.2 ⟨i.property, (mem_filter.1 hi).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (mem_inter.1 ha).1⟩, mem_filter.2 ⟨mem_univ _, (mem_inter.1 ha).2⟩, rfl⟩)

/-- The exponent of the tail at the deviation `γ n / r`. -/
private theorem neg_two_mul_sq_div_eq (n r γ : ℝ) :
    -2 * (γ * (n / r)) ^ 2 / n = -2 * γ ^ 2 * n / r ^ 2 := by
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · field_simp

/-- **Sampling without replacement.** For `n = #P`, `r ∣ n`, `s = n / r`, a set `E` with at most
`η n` elements in `P`, and `γ ≥ 0`, at most `(n + 1) exp (-2 γ² n / r²) C(n, s)` of the
`s`-subsets of `P` meet `E` in at least `(η + γ) s` elements. -/
theorem card_filter_powersetCard_le_exp {P E : Finset α} {r : ℕ} (hrn : r ∣ #P) {η γ : ℝ}
    (hγ : 0 ≤ γ) (hEη : (#(P ∩ E) : ℝ) ≤ η * #P) :
    (#((P.powersetCard (#P / r)).filter fun S => (η + γ) * (#P / r : ℕ) ≤ #(S ∩ E)) : ℝ) ≤
      (#P + 1) * Real.exp (-2 * γ ^ 2 * #P / r ^ 2) * (#P).choose (#P / r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- `0 ∣ #P` forces `P = ∅`, whose only subset is `∅`
    obtain rfl := card_eq_zero.1 (Nat.eq_zero_of_zero_dvd hrn)
    have h1 : #((∅ : Finset α).powersetCard 0) = 1 := by simp
    simp only [card_empty, Nat.zero_div, CharP.cast_eq_zero, zero_add, mul_zero, zero_div,
      Real.exp_zero, mul_one, Nat.choose_self, Nat.cast_one]
    exact_mod_cast (card_filter_le _ _).trans h1.le
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- sample at rate `1 / r`, whose mean size is `s = #P / r`
  set p : I := ⟨1 / r, by positivity, by rw [div_le_one hr']; exact_mod_cast hr⟩
  have hp : (p : ℝ) = 1 / r := rfl
  set s := #P / r
  have hs : (s : ℝ) = #P * p := by
    rw [hp, Nat.cast_div hrn hr'.ne', mul_one_div]
  set Q : Finset α → Prop := fun S => (η + γ) * s ≤ #(S ∩ E)
  -- the integral mean `s` is a mode: `(#P + 1) p = s + p ∈ [s, s + 1]`
  have hmode : ((#P : ℝ) + 1) * p ∈ Set.Icc (s : ℝ) (s + 1) := by
    have hp0 : (0 : ℝ) ≤ p := p.property.1
    have hp1 : (p : ℝ) ≤ 1 := p.property.2
    constructor <;> nlinarith
  have hcmp := card_filter_powersetCard_le_mul_sum_pow_mul_pow hmode Q
  rw [← bernoulliPi_real_setOf] at hcmp
  -- the mean count is `#(P ∩ E) · p ≤ η s`, so the event needs a deviation of at least `γ s`
  have hmean : ∫ y, countIn P E y ∂bernoulliPi P p = #(P ∩ E) * p := by
    rw [integral_countIn, card_filter_coe_mem]
  have hsub : {x | Q (selected P x)} ⊆
      {x | (∫ y, countIn P E y ∂bernoulliPi P p) + γ * s ≤ countIn P E x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Q] at hx ⊢
    rw [hmean, countIn_eq_card]
    have : (#(P ∩ E) : ℝ) * p ≤ η * s := by
      rw [hs, hp]; nlinarith [hEη, (by positivity : (0 : ℝ) ≤ 1 / r)]
    linarith
  have htail := (measureReal_mono hsub).trans
    (bernoulliPi_real_le_countIn_le P E p (by positivity : 0 ≤ γ * s))
  have hexp : Real.exp (-2 * (γ * s) ^ 2 / #P) ≤ Real.exp (-2 * γ ^ 2 * #P / r ^ 2) := by
    have hs' : (s : ℝ) = #P / r := by rw [hs, hp]; ring
    rw [hs', neg_two_mul_sq_div_eq]
  have hC : (0 : ℝ) ≤ (#P + 1) * (#P).choose s := by positivity
  calc (#((P.powersetCard s).filter Q) : ℝ)
      ≤ (#P + 1) * (#P).choose s * (bernoulliPi P p).real {x | Q (selected P x)} := hcmp
    _ ≤ (#P + 1) * (#P).choose s * Real.exp (-2 * γ ^ 2 * #P / r ^ 2) :=
        mul_le_mul_of_nonneg_left (htail.trans hexp) hC
    _ = _ := by ring

end TauCeti
