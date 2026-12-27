/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.Hall.Finite
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.Order.Group.Finset
import TauCeti.Analysis.MeanInequalities.LogSum

/-!
# Soft maxima of families in `ℝ ∪ {-∞}`

For `w > 0` and a finite family `c` in `WithBot ℝ`, the soft maximum `TauCeti.softMax w c` is
`w * logb 2 (∑ i, 2 ^ (c i / w))`, where an entry `⊥` contributes `0` to the sum and the value is
`⊥` when every entry is `⊥`. For `w ≤ 0` it is the maximum `Finset.univ.sup c`. On a nonempty
family of reals and for `w > 0` it is the log-sum-exp `TauCeti.softMaximum` at the scale
`log 2 / w` (`TauCeti.softMax_coe_eq_softMaximum`), so it interpolates between the maximum and
the maximum plus `w * logb 2` of the number of entries. These are the soft maxima of the direct-sum
law of local prices of tensors over a valued field, written with logarithms to base `2`.

## Main results

* `TauCeti.softMax_of_nonpos`, `TauCeti.softMax_of_pos`: the two cases of the definition, with
  `TauCeti.softMax_zero` for `w = 0`; `TauCeti.softMax_coe_of_nonpos`,
  `TauCeti.softMax_coe_of_pos` are their forms for nonempty families of reals.
* `TauCeti.softMax_eq_bot_iff`: the soft maximum is `⊥` exactly when every entry is.
* `TauCeti.softMax_comp_of_injective`: reindexing along an injective map that misses only entries
  `⊥`. In particular the soft maximum does not depend on the indexing
  (`TauCeti.softMax_comp_equiv`), and entries `⊥` may be dropped (`TauCeti.softMax_subtype`,
  `TauCeti.softMax_coe_unbot`). Along any injective map the soft maximum can only decrease
  (`TauCeti.softMax_comp_le_of_injective`).
* `TauCeti.sup_le_softMax`, `TauCeti.softMax_le_sup_add_mul_logb_card`: the maximum is at most the
  soft maximum, which for `w ≥ 0` is at most the maximum plus `w * logb 2 (Fintype.card ι)`. For
  `w ≥ 0` the second bound is attained by constant nonempty families
  (`TauCeti.softMax_const`). For `w > 0` and nonempty families of reals the two bounds are
  `TauCeti.sup'_le_softMaximum` and `TauCeti.softMaximum_le_sup'_add_log_card_div`.
* `TauCeti.softMax_add_const`: adding `t` to every entry adds `t`.
* `TauCeti.softMax_eq_sup_of_subsingleton`: with at most one entry different from `⊥`, the soft
  maximum is the maximum.
* `TauCeti.softMax_mono_right`, `TauCeti.softMax_mono_left`: the soft maximum is monotone in the
  family and in `w`; `TauCeti.softMax_le_softMax` is the joint form, for `gcongr`.
* `TauCeti.softMax_le_softMax_of_card_lt_le`: if, above every threshold, a family has at most as
  many entries as another, its soft maximum is at most that of the other; so the soft maximum
  depends only on these counts (`TauCeti.softMax_eq_softMax_of_card_lt_eq`).
* `TauCeti.softMax_add_prod`: the soft maximum of all sums `c i + c' j` is the sum of the soft
  maxima.
* `TauCeti.softMax_mul_map`: homogeneity, `soft_(l w)(l c) = l soft_w(c)` for `l ≥ 0`.
* `TauCeti.softMax_sigma`, `TauCeti.softMax_sumElim`: associativity.
* `TauCeti.mul_logb_card_add_sum_div_card_le_softMax`: the soft maximum of `r` reals is at least
  their mean plus `w * logb 2 r`.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations* (December 2026), Section A1, where
  soft maxima are written with natural logarithms.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The soft maximum `soft_w(c)` of a finite family `c` in `ℝ ∪ {-∞}`: for `w > 0` it is
`w * logb 2 (∑ i, 2 ^ (c i / w))`, an entry `⊥` contributing `0` to the sum, and `⊥` when every
entry is `⊥`; for `w ≤ 0` it is the maximum `Finset.univ.sup c`, which is `⊥` for the empty
family. Not to be confused with `TauCeti.softmax`, the vector of normalized exponentials. -/
def softMax (w : ℝ) (c : ι → WithBot ℝ) : WithBot ℝ :=
  if 0 < w then
    if ∑ i, ((c i).map fun a => (2 : ℝ) ^ (a / w)).unbotD 0 = 0 then ⊥
    else ((w * Real.logb 2 (∑ i, ((c i).map fun a => (2 : ℝ) ^ (a / w)).unbotD 0) : ℝ) :
      WithBot ℝ)
  else Finset.univ.sup c

/-- `2 ^ (a / w)` for `a ∈ ℝ ∪ {-∞}`, with the value `0` at `⊥`: the summand of `softMax`. -/
private def twoPow (w : ℝ) (a : WithBot ℝ) : ℝ :=
  (a.map fun x => (2 : ℝ) ^ (x / w)).unbotD 0

@[simp] private lemma twoPow_bot (w : ℝ) : twoPow w ⊥ = 0 := by
  simp [twoPow]

@[simp] private lemma twoPow_coe (w x : ℝ) : twoPow w x = 2 ^ (x / w) := by
  simp [twoPow]

private lemma twoPow_nonneg (w : ℝ) (a : WithBot ℝ) : 0 ≤ twoPow w a := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe x => simp only [twoPow_coe]; positivity

private lemma twoPow_eq_zero_iff {w : ℝ} {a : WithBot ℝ} : twoPow w a = 0 ↔ a = ⊥ := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe x => simp [(Real.rpow_pos_of_pos two_pos _).ne']

private lemma twoPow_mono {w : ℝ} (hw : 0 < w) : Monotone (twoPow w) := by
  intro a b hab
  induction a using WithBot.recBotCoe with
  | bot => simpa using twoPow_nonneg w b
  | coe x =>
    induction b using WithBot.recBotCoe with
    | bot => simp at hab
    | coe y =>
      simp only [twoPow_coe]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_div_of_nonneg_right (WithBot.coe_le_coe.1 hab) hw.le)

private lemma twoPow_add_coe (w : ℝ) (a : WithBot ℝ) (t : ℝ) :
    twoPow w (a + t) = twoPow w a * 2 ^ (t / w) := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe x => rw [← WithBot.coe_add, twoPow_coe, twoPow_coe, add_div, Real.rpow_add two_pos]

private lemma twoPow_rpow_div {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') (a : WithBot ℝ) :
    twoPow w a ^ (w / w') = twoPow w' a := by
  induction a using WithBot.recBotCoe with
  | bot => simp [Real.zero_rpow (div_pos hw hw').ne']
  | coe x =>
    rw [twoPow_coe, twoPow_coe, ← Real.rpow_mul zero_le_two]
    congr 1
    field_simp

private lemma twoPow_map_mul {l w : ℝ} (hl : 0 < l) (a : WithBot ℝ) :
    twoPow (l * w) (a.map (l * ·)) = twoPow w a := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe x => rw [WithBot.map_coe, twoPow_coe, twoPow_coe, mul_div_mul_left _ _ hl.ne']

variable {w : ℝ}

/-- For `w > 0` the soft maximum is `w * logb 2 (∑ i, 2 ^ (c i / w))`, an entry `⊥` contributing
`0` to the sum, and `⊥` when the sum is `0`. -/
theorem softMax_of_pos (hw : 0 < w) (c : ι → WithBot ℝ) :
    softMax w c = if ∑ i, ((c i).map fun a => (2 : ℝ) ^ (a / w)).unbotD 0 = 0 then ⊥
      else ((w * Real.logb 2 (∑ i, ((c i).map fun a => (2 : ℝ) ^ (a / w)).unbotD 0) : ℝ) :
        WithBot ℝ) := by
  rw [softMax, ite_eq_left hw]

private lemma softMax_of_pos' (hw : 0 < w) (c : ι → WithBot ℝ) :
    softMax w c = if ∑ i, twoPow w (c i) = 0 then ⊥
      else ((w * Real.logb 2 (∑ i, twoPow w (c i)) : ℝ) : WithBot ℝ) := by
  unfold twoPow
  exact softMax_of_pos hw c

private lemma sum_twoPow_nonneg (w : ℝ) (c : ι → WithBot ℝ) : 0 ≤ ∑ i, twoPow w (c i) :=
  sum_nonneg fun i _ => twoPow_nonneg w (c i)

private lemma sum_twoPow_eq_zero_iff {c : ι → WithBot ℝ} :
    ∑ i, twoPow w (c i) = 0 ↔ ∀ i, c i = ⊥ := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => twoPow_nonneg w (c i)]
  simp [twoPow_eq_zero_iff]

private lemma twoPow_softMax (hw : 0 < w) (c : ι → WithBot ℝ) :
    twoPow w (softMax w c) = ∑ i, twoPow w (c i) := by
  rw [softMax_of_pos' hw]
  split_ifs with h
  · rw [twoPow_bot, h]
  · rw [twoPow_coe, mul_div_cancel_left₀ _ hw.ne', Real.rpow_logb two_pos (by norm_num)
      ((sum_twoPow_nonneg w c).lt_of_ne' h)]

/-- For `w ≤ 0` the soft maximum is the maximum. -/
theorem softMax_of_nonpos (hw : w ≤ 0) (c : ι → WithBot ℝ) : softMax w c = univ.sup c := by
  rw [softMax, ite_eq_right hw.not_gt]

/-- For `w = 0` the soft maximum is the maximum. -/
@[simp] theorem softMax_zero (c : ι → WithBot ℝ) : softMax 0 c = univ.sup c :=
  softMax_of_nonpos le_rfl c

/-- For `w ≤ 0` the soft maximum of a nonempty family of reals is its maximum. -/
theorem softMax_coe_of_nonpos [Nonempty ι] (hw : w ≤ 0) (c : ι → ℝ) :
    softMax w (fun i => (c i : WithBot ℝ)) = ((univ.sup' univ_nonempty c : ℝ) : WithBot ℝ) := by
  rw [softMax_of_nonpos hw, coe_sup', Function.comp_def]

/-- For `w > 0` the soft maximum of a nonempty family of reals is
`w * logb 2 (∑ i, 2 ^ (c i / w))`. -/
theorem softMax_coe_of_pos [Nonempty ι] (hw : 0 < w) (c : ι → ℝ) :
    softMax w (fun i => (c i : WithBot ℝ)) =
      ((w * Real.logb 2 (∑ i, (2 : ℝ) ^ (c i / w)) : ℝ) : WithBot ℝ) := by
  have hS : ∑ i, twoPow w (c i : WithBot ℝ) = ∑ i, (2 : ℝ) ^ (c i / w) := by simp
  rw [softMax_of_pos' hw, hS, ite_eq_right (sum_pos (fun i _ => by positivity) univ_nonempty).ne']

/-- For `w > 0` the soft maximum of a nonempty family of reals is the log-sum-exp
`TauCeti.softMaximum` at the scale `log 2 / w`. -/
theorem softMax_coe_eq_softMaximum [Nonempty ι] (hw : 0 < w) (c : ι → ℝ) :
    softMax w (fun i => (c i : WithBot ℝ)) =
      ((softMaximum (Real.log 2 / w) (WithLp.toLp 2 c) : ℝ) : WithBot ℝ) := by
  rw [softMax_coe_of_pos hw, softMaximum_def, expPartition_def, WithBot.coe_inj]
  have h (i : ι) : Real.exp (Real.log 2 / w * (WithLp.toLp 2 c) i) = 2 ^ (c i / w) := by
    rw [Real.rpow_def_of_pos two_pos, PiLp.toLp_apply]
    ring_nf
  simp_rw [h, Real.logb]
  field_simp

/-- The soft maximum is `⊥` exactly when every entry is `⊥`. -/
@[simp] theorem softMax_eq_bot_iff {c : ι → WithBot ℝ} : softMax w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  rcases le_or_gt w 0 with hw | hw
  · simp [softMax_of_nonpos hw]
  · rw [softMax_of_pos' hw]
    split_ifs with h
    · exact iff_of_true rfl (sum_twoPow_eq_zero_iff.1 h)
    · exact iff_of_false WithBot.coe_ne_bot fun h' => h (sum_twoPow_eq_zero_iff.2 h')

/-- The soft maximum of the empty family is `⊥`. -/
@[simp] theorem softMax_of_isEmpty [IsEmpty ι] (w : ℝ) (c : ι → WithBot ℝ) : softMax w c = ⊥ :=
  softMax_eq_bot_iff.2 isEmptyElim

/-- The soft maximum of a family does not change when it is reindexed along an injective map `e`
that misses only entries `⊥`. -/
theorem softMax_comp_of_injective {κ : Type*} [Fintype κ] {e : κ → ι} (he : Function.Injective e)
    {c : ι → WithBot ℝ} (hc : ∀ i ∉ Set.range e, c i = ⊥) : softMax w (c ∘ e) = softMax w c := by
  rcases le_or_gt w 0 with hw | hw
  · rw [softMax_of_nonpos hw, softMax_of_nonpos hw]
    refine le_antisymm (Finset.sup_le fun k _ => le_sup (f := c) (mem_univ (e k)))
      (Finset.sup_le fun i _ => ?_)
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      exact le_sup (f := c ∘ e) (mem_univ k)
    · simp [hc i hi]
  · rw [softMax_of_pos' hw, softMax_of_pos' hw, Fintype.sum_of_injective e he
      (fun k => twoPow w ((c ∘ e) k)) (fun i => twoPow w (c i)) (fun i hi => by simp [hc i hi])
      fun _ => rfl]

/-- The soft maximum does not depend on the indexing of the family. -/
theorem softMax_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (c : ι → WithBot ℝ) :
    softMax w (c ∘ e) = softMax w c :=
  softMax_comp_of_injective e.injective fun i hi => absurd (e.surjective i) hi

/-- Entries `⊥` may be dropped: if `c i = ⊥` whenever `¬ p i`, the soft maximum of `c` is that of
its restriction to `p`. -/
theorem softMax_subtype (p : ι → Prop) [DecidablePred p] {c : ι → WithBot ℝ}
    (hc : ∀ i, ¬ p i → c i = ⊥) : softMax w (fun i : Subtype p => c i) = softMax w c :=
  softMax_comp_of_injective Subtype.val_injective fun i hi => hc i (by simpa using hi)

/-- The soft maximum is that of the family of the finite entries, viewed as reals. -/
theorem softMax_coe_unbot (w : ℝ) (c : ι → WithBot ℝ) :
    softMax w (fun i : {i // c i ≠ ⊥} => (((c i).unbot i.property : ℝ) : WithBot ℝ)) =
      softMax w c := by
  simpa only [WithBot.coe_unbot] using softMax_subtype (fun i => c i ≠ ⊥) fun i h => not_not.1 h

/-- Reduction to the finite entries, for `w > 0` and a family `c` with a finite entry: some real
family `x`, indexed by the finite entries of `c`, has the same maximum as `c`, and its log-sum-exp
at the scale `log 2 / w` is the soft maximum of `c`. -/
private lemma exists_sup_eq_and_softMax_eq_softMaximum (hw : 0 < w) (c : ι → WithBot ℝ)
    [Nonempty {i // c i ≠ ⊥}] :
    ∃ x : EuclideanSpace ℝ {i // c i ≠ ⊥},
      univ.sup c = ((univ.sup' univ_nonempty x : ℝ) : WithBot ℝ) ∧
        softMax w c = ((softMaximum (Real.log 2 / w) x : ℝ) : WithBot ℝ) := by
  refine ⟨WithLp.toLp 2 fun i => (c i).unbot i.property, ?_, ?_⟩
  · -- The maximum is the soft maximum for `w = 0`, so entries `⊥` may be dropped from it.
    rw [← softMax_zero c, ← softMax_coe_unbot 0 c, softMax_coe_of_nonpos le_rfl,
      WithLp.ofLp_toLp]
  · rw [← softMax_coe_unbot w c, softMax_coe_eq_softMaximum hw]

/-- The maximum is at most the soft maximum. -/
theorem sup_le_softMax (w : ℝ) (c : ι → WithBot ℝ) : univ.sup c ≤ softMax w c := by
  rcases le_or_gt w 0 with hw | hw
  · rw [softMax_of_nonpos hw]
  rcases isEmpty_or_nonempty {i // c i ≠ ⊥} with hc | _
  · simp [show ∀ i, c i = ⊥ by simpa [isEmpty_subtype] using hc]
  obtain ⟨x, hsup, hsoft⟩ := exists_sup_eq_and_softMax_eq_softMaximum hw c
  rw [hsup, hsoft, WithBot.coe_le_coe]
  exact sup'_le_softMaximum (by positivity) x

/-- Every entry is at most the soft maximum. -/
theorem le_softMax (w : ℝ) (c : ι → WithBot ℝ) (i : ι) : c i ≤ softMax w c :=
  (le_sup (mem_univ i)).trans (sup_le_softMax w c)

/-- For `w ≥ 0` the soft maximum is at most the maximum plus `w * logb 2` of the number of
entries. -/
theorem softMax_le_sup_add_mul_logb_card (hw : 0 ≤ w) (c : ι → WithBot ℝ) :
    softMax w c ≤ univ.sup c + ((w * Real.logb 2 (Fintype.card ι) : ℝ) : WithBot ℝ) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp
  rcases isEmpty_or_nonempty {i // c i ≠ ⊥} with hc | _
  · rw [softMax_eq_bot_iff.2 (by simpa [isEmpty_subtype] using hc)]
    exact bot_le
  obtain ⟨x, hsup, hsoft⟩ := exists_sup_eq_and_softMax_eq_softMaximum hw c
  rw [hsup, hsoft, ← WithBot.coe_add, WithBot.coe_le_coe]
  refine (softMaximum_le_sup'_add_log_card_div (by positivity) x).trans ?_
  have hcard : (Fintype.card {i // c i ≠ ⊥} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le _
  have hlog : Real.log (Fintype.card {i // c i ≠ ⊥}) / (Real.log 2 / w) =
      w * Real.logb 2 (Fintype.card {i // c i ≠ ⊥}) := by
    rw [Real.logb]; field_simp
  simp only [hlog]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
    (by exact_mod_cast Fintype.card_pos) hcard) hw.le)

/-- Adding `t` to every entry adds `t` to the soft maximum. -/
@[simp] theorem softMax_add_const (w : ℝ) (c : ι → WithBot ℝ) (t : WithBot ℝ) :
    softMax w (fun i => c i + t) = softMax w c + t := by
  rcases le_or_gt w 0 with hw | hw
  · rw [softMax_of_nonpos hw, softMax_of_nonpos hw, WithBot.finset_sup_add]
  induction t using WithBot.recBotCoe with
  | bot => simp
  | coe t =>
    rw [softMax_of_pos' hw, softMax_of_pos' hw]
    simp_rw [twoPow_add_coe, ← Finset.sum_mul]
    have h2 : (0 : ℝ) < 2 ^ (t / w) := by positivity
    by_cases h : ∑ i, twoPow w (c i) = 0
    · simp [h]
    rw [ite_eq_right (mul_ne_zero h h2.ne'), ite_eq_right h, ← WithBot.coe_add,
      Real.logb_mul h h2.ne', Real.logb_rpow two_pos (by norm_num), WithBot.coe_inj]
    field_simp

/-- The soft maximum is monotone in the family. -/
theorem softMax_mono_right (w : ℝ) : Monotone (softMax (ι := ι) w) := by
  intro c c' h
  rcases le_or_gt w 0 with hw | hw
  · rw [softMax_of_nonpos hw, softMax_of_nonpos hw]
    exact Finset.sup_mono_fun fun i _ => h i
  rw [softMax_of_pos' hw, softMax_of_pos' hw]
  have hle : ∑ i, twoPow w (c i) ≤ ∑ i, twoPow w (c' i) :=
    sum_le_sum fun i _ => twoPow_mono hw (h i)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact bot_le
  · exact absurd (le_antisymm (h2 ▸ hle) (sum_twoPow_nonneg w c)) h1
  · exact WithBot.coe_le_coe.2 (mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le one_lt_two
        ((sum_twoPow_nonneg w c).lt_of_ne' h1) hle) hw.le)

/-- The soft maximum of a family reindexed along an injective map is at most that of the family:
the entries that are missed can only add to it. -/
theorem softMax_comp_le_of_injective {κ : Type*} [Fintype κ] {e : κ → ι}
    (he : Function.Injective e) (c : ι → WithBot ℝ) : softMax w (c ∘ e) ≤ softMax w c := by
  classical
  -- Replace the entries outside the range of `e` by `⊥`.
  let c' : ι → WithBot ℝ := fun i => if i ∈ Set.range e then c i else ⊥
  have h : c ∘ e = c' ∘ e := funext fun k => by simp [c']
  rw [h, softMax_comp_of_injective he fun i hi => by simp only [c', hi, ite_false]]
  exact softMax_mono_right w fun i => by
    dsimp only [c']
    split_ifs <;> simp

/-- Below a real `r`, a finite family has a threshold `t < r` such that an entry exceeds `t`
exactly when it is at least `r`. -/
private lemma exists_lt_forall_lt_iff_le {α : Type*} [Finite α] (c : α → WithBot ℝ) (r : ℝ) :
    ∃ t < r, ∀ a, (t : WithBot ℝ) < c a ↔ (r : WithBot ℝ) ≤ c a := by
  classical
  have := Fintype.ofFinite α
  -- `t` is the largest real entry below `r`, or `r - 1` if there is none.
  let s : Finset ℝ := insert (r - 1)
    ((univ.filter fun a => c a < r).image fun a => (c a).unbotD (r - 1))
  have hs : ∀ x ∈ s, x < r := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · linarith
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    have ha := (mem_filter.1 ha).2
    induction h : c a using WithBot.recBotCoe with
    | bot => simp only [WithBot.unbotD_bot]; linarith
    | coe y => rw [h] at ha; simpa using ha
  refine ⟨s.max' (insert_nonempty _ _), hs _ (max'_mem _ _), fun a => ?_⟩
  induction h : c a using WithBot.recBotCoe with
  | bot => simp
  | coe y =>
    simp only [WithBot.coe_lt_coe, WithBot.coe_le_coe]
    refine ⟨fun hy => le_of_not_gt fun hyr => absurd (le_max' s y ?_) (not_le.2 hy),
      fun hy => (hs _ (max'_mem _ _)).trans_le hy⟩
    exact mem_insert_of_mem (mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ a, by simp [h, hyr]⟩,
      by simp [h]⟩)

/-- **Comparison by counting.** If, above every real threshold `t`, the family `c'` has at most as
many entries as `c`, then the soft maximum of `c'` is at most that of `c`. Entries `⊥` are never
counted, and the two families may have different index types. -/
theorem softMax_le_softMax_of_card_lt_le {κ : Type*} [Fintype κ] {c : ι → WithBot ℝ}
    {c' : κ → WithBot ℝ}
    (h : ∀ t : ℝ, #{k | (t : WithBot ℝ) < c' k} ≤ #{i | (t : WithBot ℝ) < c i}) :
    softMax w c' ≤ softMax w c := by
  classical
  -- The same comparison for the counts of entries at least `r`.
  have hle (r : ℝ) : #{k | (r : WithBot ℝ) ≤ c' k} ≤ #{i | (r : WithBot ℝ) ≤ c i} := by
    obtain ⟨t, -, ht⟩ := exists_lt_forall_lt_iff_le (Sum.elim c' c) r
    have h₁ : #{k | (r : WithBot ℝ) ≤ c' k} = #{k | (t : WithBot ℝ) < c' k} :=
      congrArg card (filter_congr fun k _ => (ht (Sum.inl k)).symm)
    have h₂ : #{i | (r : WithBot ℝ) ≤ c i} = #{i | (t : WithBot ℝ) < c i} :=
      congrArg card (filter_congr fun i _ => (ht (Sum.inr i)).symm)
    exact h₁ ▸ h₂ ▸ h t
  -- Hall's theorem matches every finite entry of `c'` to a larger entry of `c`.
  obtain ⟨f, hf, hfc⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    fun k : {k // c' k ≠ ⊥} => univ.filter fun i => c' k ≤ c i).1 fun s => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      obtain ⟨k₀, hk₀, hmin⟩ := s.exists_min_image (fun k => c' k) hs
      obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 k₀.property
      calc #s ≤ #{k | (r : WithBot ℝ) ≤ c' k} := by
            refine card_le_card_of_injOn Subtype.val (fun k hk => ?_) Subtype.val_injective.injOn
            simpa [hr] using hmin k hk
        _ ≤ #{i | (r : WithBot ℝ) ≤ c i} := hle r
        _ ≤ #(s.biUnion fun k : {k // c' k ≠ ⊥} => univ.filter fun i => c' k ≤ c i) :=
            card_le_card fun i hi => mem_biUnion.2 ⟨k₀, hk₀, by simpa [← hr] using hi⟩
  rw [← softMax_subtype (fun k => c' k ≠ ⊥) fun k hk => not_not.1 hk]
  exact (softMax_mono_right w fun k => (mem_filter.1 (hfc k)).2).trans
    (softMax_comp_le_of_injective hf c)

/-- **The soft maximum depends only on the counts above thresholds.** If, above every real
threshold, two finite families have equally many entries, they have the same soft maximum. -/
theorem softMax_eq_softMax_of_card_lt_eq {κ : Type*} [Fintype κ] {c : ι → WithBot ℝ}
    {c' : κ → WithBot ℝ}
    (h : ∀ t : ℝ, #{k | (t : WithBot ℝ) < c' k} = #{i | (t : WithBot ℝ) < c i}) :
    softMax w c' = softMax w c :=
  le_antisymm (softMax_le_softMax_of_card_lt_le fun t => (h t).le)
    (softMax_le_softMax_of_card_lt_le fun t => (h t).ge)

private lemma twoPow_add (w : ℝ) (a b : WithBot ℝ) :
    twoPow w (a + b) = twoPow w a * twoPow w b := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    induction b using WithBot.recBotCoe with
    | bot => simp
    | coe y =>
      rw [← WithBot.coe_add, twoPow_coe, twoPow_coe, twoPow_coe, add_div, Real.rpow_add two_pos]

/-- **Soft maxima of sums.** The soft maximum of the family of all sums `c i + c' j` is the sum of
the soft maxima of `c` and `c'`. -/
theorem softMax_add_prod {κ : Type*} [Fintype κ] (w : ℝ) (c : ι → WithBot ℝ)
    (c' : κ → WithBot ℝ) :
    softMax w (fun p : ι × κ => c p.1 + c' p.2) = softMax w c + softMax w c' := by
  rcases le_or_gt w 0 with hw | hw
  · simp only [softMax_of_nonpos hw]
    rw [← univ_product_univ, sup_product_left, WithBot.finset_sup_add]
    exact Finset.sup_congr rfl fun i _ => (WithBot.add_finset_sup univ c' (c i)).symm
  rw [softMax_of_pos' hw, softMax_of_pos' hw, softMax_of_pos' hw]
  simp_rw [twoPow_add, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  by_cases h : ∑ i, twoPow w (c i) = 0
  · simp [h]
  by_cases h' : ∑ j, twoPow w (c' j) = 0
  · simp [h']
  rw [ite_eq_right (mul_ne_zero h h'), ite_eq_right h, ite_eq_right h', ← WithBot.coe_add,
    Real.logb_mul h h', mul_add]

/-- The soft maximum is monotone in `w`. -/
theorem softMax_mono_left (c : ι → WithBot ℝ) : Monotone fun w => softMax w c := by
  intro w w' hww'
  dsimp only
  rcases le_or_gt w' 0 with hw' | hw'
  · rw [softMax_of_nonpos (hww'.trans hw'), softMax_of_nonpos hw']
  rcases le_or_gt w 0 with hw | hw
  · rw [softMax_of_nonpos hw]
    exact sup_le_softMax w' c
  by_cases hc : ∀ i, c i = ⊥
  · simp [softMax_eq_bot_iff.2 hc]
  have hS : ∑ i, twoPow w (c i) ≠ 0 := fun h => hc (sum_twoPow_eq_zero_iff.1 h)
  have hS' : ∑ i, twoPow w' (c i) ≠ 0 := fun h => hc (sum_twoPow_eq_zero_iff.1 h)
  have hpos := (sum_twoPow_nonneg w c).lt_of_ne' hS
  rw [softMax_of_pos' hw, softMax_of_pos' hw', ite_eq_right hS, ite_eq_right hS',
    WithBot.coe_le_coe]
  -- The `ℓ^p` sum of the `2 ^ (c i / w)` with `p = w / w' ≤ 1` dominates their sum to the `p`.
  have hp : (∑ i, twoPow w (c i)) ^ (w / w') ≤ ∑ i, twoPow w' (c i) := by
    simp_rw [← twoPow_rpow_div hw hw']
    exact Real.rpow_sum_le_sum_rpow univ (fun i _ => twoPow_nonneg w (c i)) (div_pos hw hw')
      ((div_le_one hw').2 hww')
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos] at hlog
  calc w * Real.logb 2 (∑ i, twoPow w (c i))
      = w' * (w / w' * Real.logb 2 (∑ i, twoPow w (c i))) := by field_simp
    _ ≤ w' * Real.logb 2 (∑ i, twoPow w' (c i)) := by gcongr

/-- The soft maximum is monotone in `w` and in the family together. -/
@[gcongr] theorem softMax_le_softMax {w w' : ℝ} {c c' : ι → WithBot ℝ} (hw : w ≤ w')
    (h : ∀ i, c i ≤ c' i) : softMax w c ≤ softMax w' c' :=
  (softMax_mono_right w h).trans (softMax_mono_left c' hw)

/-- Homogeneity: for `l ≥ 0`, scaling `w` and every entry by `l` scales the soft maximum by `l`. -/
theorem softMax_mul_map {l : ℝ} (hl : 0 ≤ l) (w : ℝ) (c : ι → WithBot ℝ) :
    softMax (l * w) (fun i => (c i).map (l * ·)) = (softMax w c).map (l * ·) := by
  have hsup : univ.sup (fun i => (c i).map (l * ·)) = (univ.sup c).map (l * ·) :=
    (Finset.apply_sup_eq_sup_comp_of_linearOrder (WithBot.map (l * ·))
      (WithBot.monotone_map_iff.2 (monotone_mul_left_of_nonneg hl)) (WithBot.map_bot _)).symm
  rcases le_or_gt w 0 with hw | hw
  · rw [softMax_of_nonpos hw, softMax_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hl hw), hsup]
  rcases hl.eq_or_lt with rfl | hl
  · -- For `l = 0` both sides are `⊥` if every entry is `⊥`, and `0` otherwise.
    rw [zero_mul, softMax_zero, hsup, ← softMax_zero c]
    by_cases hc : ∀ i, c i = ⊥
    · rw [softMax_eq_bot_iff.2 hc, softMax_eq_bot_iff.2 hc]
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1 (mt (softMax_eq_bot_iff (w := 0)).1 hc)
    obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 (mt (softMax_eq_bot_iff (w := w)).1 hc)
    rw [← hx, ← hy, WithBot.map_coe, WithBot.map_coe, zero_mul, zero_mul]
  rw [softMax_of_pos' (mul_pos hl hw), softMax_of_pos' hw]
  simp_rw [twoPow_map_mul hl]
  split_ifs
  · rfl
  · rw [WithBot.map_coe, mul_assoc]

/-- Associativity: the soft maximum of a family indexed by a sigma type is the soft maximum of the
soft maxima over the fibres. -/
theorem softMax_sigma {κ : ι → Type*} [∀ i, Fintype (κ i)] (w : ℝ)
    (c : (Σ i, κ i) → WithBot ℝ) :
    softMax w c = softMax w (fun i => softMax w (fun k => c ⟨i, k⟩)) := by
  rcases le_or_gt w 0 with hw | hw
  · simp only [softMax_of_nonpos hw]
    rw [← Finset.univ_sigma_univ, Finset.sup_sigma]
  · rw [softMax_of_pos' hw, softMax_of_pos' hw]
    simp_rw [twoPow_softMax hw, Fintype.sum_sigma]

/-- Associativity for two families: `soft_w(c, c') = soft_w(soft_w(c), soft_w(c'))`. -/
theorem softMax_sumElim {κ : Type*} [Fintype κ] (w : ℝ) (c : ι → WithBot ℝ)
    (c' : κ → WithBot ℝ) :
    softMax w (Sum.elim c c') = softMax w ![softMax w c, softMax w c'] := by
  rcases le_or_gt w 0 with hw | hw
  · simp only [softMax_of_nonpos hw]
    rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
    simp [Fin.univ_succ]
  · rw [softMax_of_pos' hw (Sum.elim c c'), softMax_of_pos' hw ![_, _]]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, twoPow_softMax hw,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The soft maximum of a constant nonempty family with entries `a` is `a + w * logb 2` of the
number of entries, for `w ≥ 0`. -/
theorem softMax_const [Nonempty ι] (hw : 0 ≤ w) (a : WithBot ℝ) :
    softMax w (fun _ : ι => a) = a + ((w * Real.logb 2 (Fintype.card ι) : ℝ) : WithBot ℝ) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [sup_const univ_nonempty]
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [softMax_coe_of_pos hw, ← WithBot.coe_add, WithBot.coe_inj, sum_const, card_univ,
      nsmul_eq_mul, Real.logb_mul hcard.ne' (by positivity), Real.logb_rpow two_pos (by norm_num)]
    field_simp
    ring

/-- The soft maximum of a family with one entry is that entry. -/
@[simp] theorem softMax_of_unique [Unique ι] (w : ℝ) (c : ι → WithBot ℝ) :
    softMax w c = c default := by
  rcases le_or_gt w 0 with hw | hw
  · simp [softMax_of_nonpos hw]
  · have hc : c = fun _ => c default := eq_const_of_unique c
    rw [hc, softMax_const hw.le]
    simp

/-- A family with at most one entry different from `⊥` has its maximum as soft maximum. -/
theorem softMax_eq_sup_of_subsingleton {c : ι → WithBot ℝ} (h : {i | c i ≠ ⊥}.Subsingleton)
    (w : ℝ) : softMax w c = univ.sup c := by
  by_cases hc : ∃ i, c i ≠ ⊥
  · obtain ⟨i, hi⟩ := hc
    have hj (j : ι) (hj : j ≠ i) : c j = ⊥ := not_not.1 fun hcj => hj (h hcj hi)
    rw [← softMax_comp_of_injective (e := fun _ : Unit => i) (fun a b _ => Subsingleton.elim a b)
      fun j hj' => hj j fun hji => hj' ⟨(), hji.symm⟩, softMax_of_unique]
    refine le_antisymm (le_sup (f := c) (mem_univ i)) (Finset.sup_le fun j _ => ?_)
    by_cases hji : j = i
    · rw [hji]; rfl
    · simp [hj j hji]
  · simp only [not_exists, not_not] at hc
    rw [softMax_eq_bot_iff.2 hc]
    exact ((Finset.sup_eq_bot_iff _ _).2 fun i _ => hc i).symm

/-- The mean bound: the soft maximum of a nonempty family of reals is at least their mean plus
`w * logb 2` of the number of entries. For `w = 0` this says that the maximum is at least the
mean. -/
theorem mul_logb_card_add_sum_div_card_le_softMax [Nonempty ι] (w : ℝ) (c : ι → ℝ) :
    ((w * Real.logb 2 (Fintype.card ι) + (∑ i, c i) / Fintype.card ι : ℝ) : WithBot ℝ) ≤
      softMax w (fun i => (c i : WithBot ℝ)) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ Real.logb 2 (Fintype.card ι) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  rcases le_or_gt w 0 with hw | hw
  · rw [softMax_coe_of_nonpos hw, WithBot.coe_le_coe]
    have hmean : (∑ i, c i) / Fintype.card ι ≤ univ.sup' univ_nonempty c := by
      simpa only [Fintype.expect_eq_sum_div_card] using expect_le_sup' univ univ_nonempty c
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hw hlog]
  rw [softMax_coe_of_pos hw, WithBot.coe_le_coe]
  have hS : 0 < ∑ i, (2 : ℝ) ^ (c i / w) := sum_pos (fun i _ => by positivity) univ_nonempty
  -- Jensen's inequality for `exp` at the points `log 2 * (c i / w)` with equal weights.
  have h := sum_mul_le_log_sum_mul_exp const_inv_card_mem_simplex
    fun i => Real.log 2 * (c i / w)
  simp_rw [← Real.rpow_def_of_pos two_pos, ← mul_sum, ← sum_div] at h
  rw [Real.log_mul (inv_ne_zero hcard.ne') hS.ne', Real.log_inv] at h
  calc w * Real.logb 2 (Fintype.card ι) + (∑ i, c i) / Fintype.card ι
      = w / Real.log 2 * (Real.log (Fintype.card ι) +
          (Fintype.card ι : ℝ)⁻¹ * (Real.log 2 * ((∑ i, c i) / w))) := by
        rw [Real.logb]; field_simp
    _ ≤ w / Real.log 2 * Real.log (∑ i, (2 : ℝ) ^ (c i / w)) := by gcongr; linarith
    _ = w * Real.logb 2 (∑ i, (2 : ℝ) ^ (c i / w)) := by rw [Real.logb]; ring

end TauCeti
