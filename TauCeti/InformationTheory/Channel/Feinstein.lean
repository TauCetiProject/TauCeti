/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Channel.Code

/-!
# Feinstein's lemma

For a channel `V` from a finite alphabet `X` to a finite alphabet `Y`, an input law `p`, a number
`M ≥ 1` of messages and `γ > 0`, there is a code with `M` messages each of whose error
probabilities is at most `P[i(X; Y) < log γ] + M / γ`, where `i` is the information density and
the probability is taken under the joint law of input and output.

## Main statements

* `TauCeti.exists_errorProb_le_sum`: the bound with `P[i(X; Y) < log γ]` written as the sum of
  the masses `p x * V x y` over the pairs with `i(x; y) < log γ`.
* `TauCeti.exists_errorProb_le`: Feinstein's lemma, with the probability under
  `TauCeti.jointMeasure p V`.

## Implementation notes

The codewords are chosen greedily. Let `E x` be the set of outputs `y` with `V x y > 0` and
`i(x; y) ≥ log γ`; its output mass is at most `1 / γ`. Write `P` for the mass of the pairs with
`i(x; y) < log γ`. A maximal family of codewords `x` with disjoint decoding sets inside `E x`,
each of mass at least `1 - (P + M / γ)` under `V x`, has at least `M` members, by an average of
the stopping condition over `p`.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, prepublication
  version of 16 August 2024, Theorem 18.7 and Remark 18.4.
* The lemma is due to Amiel Feinstein.
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The outputs `y` with `V x y > 0` and `log γ ≤ i(x; y)`. -/
private noncomputable def goodOutputs (p : X → ℝ) (V : X → Y → ℝ) (γ : ℝ) (x : X) : Finset Y :=
  {y | 0 < V x y ∧ Real.log γ ≤ informationDensity p V x y}

private theorem mem_goodOutputs {p : X → ℝ} {V : X → Y → ℝ} {γ : ℝ} {x : X} {y : Y} :
    y ∈ goodOutputs p V γ x ↔ 0 < V x y ∧ Real.log γ ≤ informationDensity p V x y := by
  simp [goodOutputs]

/-- The output law gives mass at most `γ⁻¹` to the outputs of `goodOutputs p V γ x`. -/
private theorem sum_outputLaw_goodOutputs_le {p : X → ℝ} {V : X → Y → ℝ} (hV : IsChannel V)
    {γ : ℝ} (hγ : 0 < γ) (x : X) : ∑ y ∈ goodOutputs p V γ x, outputLaw p V y ≤ γ⁻¹ := by
  calc ∑ y ∈ goodOutputs p V γ x, outputLaw p V y ≤ ∑ y ∈ goodOutputs p V γ x, γ⁻¹ * V x y :=
        sum_le_sum fun y hy => by
          obtain ⟨hpos, hle⟩ := mem_goodOutputs.1 hy
          rw [inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]
          exact mul_outputLaw_le_of_log_le_informationDensity hpos hle
    _ ≤ ∑ y, γ⁻¹ * V x y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg (inv_nonneg.2 hγ.le) (hV.nonneg x y)
    _ = γ⁻¹ := by rw [← mul_sum, hV.sum_eq_one, mul_one]

/-- A family of decoding sets given by a set `U` of used outputs and a map `d` from `U` to the
codewords is valid when each used output `y` lies in `E (d y)` and each codeword `d y` gives
mass at least `θ` to its decoding set. -/
private def IsDecodingFamily [DecidableEq X] (V : X → Y → ℝ) (E : X → Finset Y) (θ : ℝ)
    (U : Finset Y) (d : Y → X) : Prop :=
  ∀ y ∈ U, y ∈ E (d y) ∧ θ ≤ ∑ y' ∈ U with d y' = d y, V (d y) y'

omit [Fintype X] [Fintype Y] in
/-- In the extension of a decoding family by the unused part of `E x`, the decoding set of `z` is
the old one, together with the unused part of `E x` if `z = x`. -/
private theorem sum_filter_union_sdiff [DecidableEq X] [DecidableEq Y] (V : X → Y → ℝ)
    (E : X → Finset Y) (U : Finset Y) (d : Y → X) (x z : X) :
    ∑ y ∈ U ∪ E x with (if y ∈ U then d y else x) = z, V z y =
      ∑ y ∈ U with d y = z, V z y + if x = z then ∑ y ∈ E x \ U, V z y else 0 := by
  rw [← union_sdiff_self_eq_union, filter_union,
    sum_union (disjoint_filter_filter disjoint_sdiff),
    filter_congr (q := fun y => d y = z) fun y hy => by simp [hy]]
  congr 1
  split_ifs with hxz
  · exact sum_congr (filter_true_of_mem fun y hy => by simp [(mem_sdiff.1 hy).2, hxz])
      fun _ _ => rfl
  · rw [filter_false_of_mem fun y hy => by simp [(mem_sdiff.1 hy).2, hxz], sum_empty]

omit [Fintype X] [Fintype Y] in
/-- If some `x` still gives mass at least `θ > 0` to the unused part of `E x`, a valid family
extends to a valid family with more used outputs. -/
private theorem IsDecodingFamily.exists_card_lt [DecidableEq X] [DecidableEq Y] {V : X → Y → ℝ}
    {E : X → Finset Y} {θ : ℝ} (hθ : 0 < θ) {U : Finset Y} {d : Y → X}
    (hU : IsDecodingFamily V E θ U d) {x : X} (hx : θ ≤ ∑ y ∈ E x \ U, V x y) :
    ∃ U' d', IsDecodingFamily V E θ U' d' ∧ U.card < U'.card := by
  have hne : (E x \ U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hx
    exact hθ.not_ge hx
  refine ⟨U ∪ E x, fun y => if y ∈ U then d y else x, fun y hy => ?_, ?_⟩
  · by_cases hyU : y ∈ U
    · obtain ⟨hyE, hmass⟩ := hU y hyU
      refine ⟨by simpa [hyU] using hyE, ?_⟩
      simp only [hyU, ite_true]
      rw [sum_filter_union_sdiff]
      have : 0 ≤ if x = d y then ∑ y' ∈ E x \ U, V (d y) y' else 0 := by
        split_ifs with h
        · subst h
          linarith
        · exact le_rfl
      linarith
    · have hyE : y ∈ E x := (mem_union.1 hy).resolve_left hyU
      refine ⟨by simpa [hyU] using hyE, ?_⟩
      simp only [hyU, ite_false]
      rw [sum_filter_union_sdiff, ite_eq_left (rfl : x = x)]
      have : 0 ≤ ∑ y' ∈ U with d y' = x, V x y' := by
        rcases (U.filter fun y' => d y' = x).eq_empty_or_nonempty with h | ⟨y'', hy''⟩
        · rw [h, sum_empty]
        · obtain ⟨hy''U, rfl⟩ := mem_filter.1 hy''
          exact hθ.le.trans (hU y'' hy''U).2
      linarith
  · obtain ⟨y, hy⟩ := hne
    exact card_lt_card ⟨subset_union_left, fun h => (mem_sdiff.1 hy).2 (h (mem_union_right _
      (mem_sdiff.1 hy).1))⟩

omit [Fintype X] [Fintype Y] in
/-- A valid family that no codeword extends: every `x` gives mass less than `θ` to the unused
part of `E x`. -/
private theorem exists_isDecodingFamily [Finite X] [Nonempty X] [DecidableEq X]
    [DecidableEq Y] (V : X → Y → ℝ) (E : X → Finset Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ U d, IsDecodingFamily V E θ U d ∧ ∀ x, ∑ y ∈ E x \ U, V x y < θ := by
  classical
  have := Fintype.ofFinite X
  let P n := ∃ U d, IsDecodingFamily V E θ U d ∧ U.card = n
  have hP {n : ℕ} (hn : P n) : n ≤ (univ.biUnion E).card := by
    obtain ⟨U, d, hU, rfl⟩ := hn
    exact card_le_card fun y hy => mem_biUnion.2 ⟨d y, mem_univ _, (hU y hy).1⟩
  obtain ⟨U, d, hU, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (univ.biUnion E).card)
    ⟨∅, fun _ => Classical.arbitrary X, fun y hy => absurd hy (notMem_empty y), rfl⟩
  refine ⟨U, d, hU, fun x => lt_of_not_ge fun hx => ?_⟩
  obtain ⟨U', d', hU', hlt⟩ := hU.exists_card_lt hθ hx
  have hU'P : P U'.card := ⟨U', d', hU', rfl⟩
  have hle := Nat.le_findGreatest (hP hU'P) hU'P
  omega

/-- Each output of the row `V x` has a small information density, or lies in the unused part
of `goodOutputs p V γ x`, or is used. -/
private theorem one_le_sum_add_sum_add_sum [DecidableEq Y] {p : X → ℝ} {V : X → Y → ℝ}
    (hV : IsChannel V) (γ : ℝ) (U : Finset Y) (x : X) :
    1 ≤ ∑ y with informationDensity p V x y < Real.log γ, V x y +
      ∑ y ∈ goodOutputs p V γ x \ U, V x y + ∑ y ∈ U, V x y := by
  calc (1 : ℝ) = ∑ y, V x y := (hV.sum_eq_one x).symm
    _ ≤ ∑ y, ((if informationDensity p V x y < Real.log γ then V x y else 0) +
        (if y ∈ goodOutputs p V γ x \ U then V x y else 0) + (if y ∈ U then V x y else 0)) :=
      sum_le_sum fun y _ => ?_
    _ = _ := by simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have h0 := hV.nonneg x y
  have n1 : 0 ≤ if informationDensity p V x y < Real.log γ then V x y else 0 :=
    ite_nonneg h0 le_rfl
  have n2 : 0 ≤ if y ∈ goodOutputs p V γ x \ U then V x y else 0 := ite_nonneg h0 le_rfl
  have n3 : 0 ≤ if y ∈ U then V x y else 0 := ite_nonneg h0 le_rfl
  by_cases h3 : y ∈ U
  · rw [ite_eq_left h3]
    linarith
  by_cases h2 : y ∈ goodOutputs p V γ x
  · rw [ite_eq_left (mem_sdiff.2 ⟨h2, h3⟩)]
    linarith
  rw [mem_goodOutputs, not_and_or, not_lt, not_le] at h2
  rcases h2 with h2 | h2
  · linarith
  · rw [ite_eq_left h2]
    linarith

/-- For a valid family that no codeword extends, averaging the stopping condition over `p`
bounds the number of codewords from below. -/
private theorem one_le_of_isDecodingFamily [DecidableEq X] [DecidableEq Y] {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {V : X → Y → ℝ} (hV : IsChannel V) {γ θ : ℝ}
    (hγ : 0 < γ) {U : Finset Y} {d : Y → X} (hU : IsDecodingFamily V (goodOutputs p V γ) θ U d)
    (hstop : ∀ x, ∑ y ∈ goodOutputs p V γ x \ U, V x y < θ) :
    1 ≤ ∑ x, ∑ y with informationDensity p V x y < Real.log γ, p x * V x y + θ +
      (U.image d).card * γ⁻¹ := by
  have hsum : (1 : ℝ) ≤ ∑ x, p x * ∑ y with informationDensity p V x y < Real.log γ, V x y +
      ∑ x, p x * ∑ y ∈ goodOutputs p V γ x \ U, V x y + ∑ x, p x * ∑ y ∈ U, V x y := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← hp1]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add, ← mul_add]
    exact le_mul_of_one_le_right (hp x) (one_le_sum_add_sum_add_sum hV γ U x)
  have ha : ∑ x, p x * ∑ y with informationDensity p V x y < Real.log γ, V x y =
      ∑ x, ∑ y with informationDensity p V x y < Real.log γ, p x * V x y := by
    simp only [mul_sum]
  have hb : ∑ x, p x * ∑ y ∈ goodOutputs p V γ x \ U, V x y ≤ θ :=
    calc _ ≤ ∑ x, p x * θ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstop x).le (hp x)
      _ = θ := by rw [← sum_mul, hp1, one_mul]
  have hc : ∑ x, p x * ∑ y ∈ U, V x y ≤ (U.image d).card * γ⁻¹ :=
    calc _ = ∑ y ∈ U, outputLaw p V y := by
          simp only [outputLaw_apply, mul_sum]
          exact sum_comm
      _ = ∑ x ∈ U.image d, ∑ y ∈ U with d y = x, outputLaw p V y :=
          (sum_fiberwise_of_maps_to (fun y hy => mem_image_of_mem d hy) _).symm
      _ ≤ ∑ x ∈ U.image d, ∑ y ∈ goodOutputs p V γ x, outputLaw p V y :=
          sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (fun y hy => by
            obtain ⟨hyU, rfl⟩ := mem_filter.1 hy
            exact (hU y hyU).1) fun y _ _ => outputLaw_nonneg hp hV.nonneg y
      _ ≤ ∑ _x ∈ U.image d, γ⁻¹ := sum_le_sum fun x _ => sum_outputLaw_goodOutputs_le hV hγ x
      _ = (U.image d).card * γ⁻¹ := by rw [sum_const, nsmul_eq_mul]
  linarith

/-- Feinstein's lemma with the probability of a small information density written as a sum:
for an input law `p`, a channel `V`, `M ≥ 1` and `γ > 0` there is a code with `M` messages each
of whose error probabilities is at most
`∑ x, ∑ y with i(x; y) < log γ, p x * V x y + M / γ`. -/
theorem exists_errorProb_le_sum {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {V : X → Y → ℝ} (hV : IsChannel V) {M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ChannelCode M X Y, ∀ m, c.errorProb V m ≤
      ∑ x, ∑ y with informationDensity p V x y < Real.log γ, p x * V x y + M / γ := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have : Nonempty X := ⟨x₀⟩
  set P := ∑ x, ∑ y with informationDensity p V x y < Real.log γ, p x * V x y with hP
  rcases le_or_gt (1 - (P + M / γ)) 0 with hθ | hθ
  · exact ⟨⟨fun _ => x₀, fun _ => ⟨0, hM⟩⟩, fun m => (ChannelCode.errorProb_le_one hV _ m).trans
      (by linarith)⟩
  obtain ⟨U, d, hU, hstop⟩ := exists_isDecodingFamily V (goodOutputs p V γ) hθ
  have hcount := one_le_of_isDecodingFamily hp hp1 hV hγ hU hstop
  rw [← hP, div_eq_mul_inv] at hcount
  have hcard : M ≤ (U.image d).card := by
    have : (M : ℝ) * γ⁻¹ ≤ (U.image d).card * γ⁻¹ := by
      linarith
    exact_mod_cast le_of_mul_le_mul_right this (inv_pos.2 hγ)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin M) (β := U.image d)
    (by rwa [Fintype.card_coe, Fintype.card_fin])
  obtain ⟨enc, henc, hencU⟩ : ∃ enc : Fin M → X, Function.Injective enc ∧
      ∀ m, enc m ∈ U.image d :=
    ⟨fun m => e m, Subtype.val_injective.comp e.injective, fun m => (e m).property⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨⟨enc, fun y => Function.invFun enc (d y)⟩, fun m => ?_⟩
  obtain ⟨y, hyU, hyd⟩ := mem_image.1 (hencU m)
  have hmass := (hU y hyU).2
  rw [hyd] at hmass
  have hsub : ∑ y' ∈ U with d y' = enc m, V (enc m) y' ≤
      ∑ y' with Function.invFun enc (d y') = m, V (enc m) y' := by
    refine sum_le_sum_of_subset_of_nonneg (fun y' hy' => ?_) fun _ _ _ => hV.nonneg _ _
    obtain ⟨-, hy'd⟩ := mem_filter.1 hy'
    exact mem_filter.2 ⟨mem_univ _, by simp [hy'd, Function.leftInverse_invFun henc m]⟩
  have hsplit := sum_filter_add_sum_filter_not univ
    (fun y' => Function.invFun enc (d y') = m) (V (enc m))
  rw [hV.sum_eq_one] at hsplit
  rw [ChannelCode.errorProb_def]
  dsimp only
  simp only [ne_eq] at hsplit ⊢
  linarith

/-- **Feinstein's lemma.** For an input law `p`, a channel `V`, `M ≥ 1` and `γ > 0` there is a
code with `M` messages each of whose error probabilities is at most
`P[i(X; Y) < log γ] + M / γ`, the probability taken under the joint law `jointMeasure p V`. -/
theorem exists_errorProb_le [MeasurableSpace X] [MeasurableSpace Y] {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {V : X → Y → ℝ} (hV : IsChannel V) {M : ℕ}
    (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ChannelCode M X Y, ∀ m, c.errorProb V m ≤
      (jointMeasure p V).real {xy | informationDensity p V xy.1 xy.2 < Real.log γ} + M / γ := by
  obtain ⟨c, hc⟩ := exists_errorProb_le_sum hp hp1 hV hM hγ
  refine ⟨c, fun m => (hc m).trans ?_⟩
  gcongr
  refine le_of_eq_of_le ?_ (sum_indicator_le_jointMeasure_real p V _)
  simp [Fintype.sum_prod_type, sum_filter, Set.indicator_apply]

end TauCeti
