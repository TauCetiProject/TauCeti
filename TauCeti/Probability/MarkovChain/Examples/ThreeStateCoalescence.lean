/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.MeanCoalescence
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Order.KrullDimension
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.OfFunOfCountable
import TauCeti.Topology.UnitInterval.Half

/-!
# Coalescence for a three-state walk

The clamped walk driven by fair coin flips coalesces at the first adjacent repeat, so
`lintegral_threeStateMono_eq_three` gives mean three. A permutation update with the same
transition kernel never coalesces. These examples also test the distance threshold in the
integer-step estimate.
-/

public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped ENNReal

namespace TauCeti.Probability.ThreeStateCoalescence

/-- The monotone update for the walk on `Fin 3` (`{0, 1, 2}`): `true` moves up by `1` (clamped at
`2`) and `false` moves down by `1` (clamped at `0`). -/
def threeStateMono (x : Fin 3) (b : Bool) : Fin 3 :=
  if b then ⟨min (x.val + 1) 2, by omega⟩ else ⟨x.val - 1, by omega⟩

/-- A permutation update for the same kernel on `Fin 3`: `true` swaps `0` and `1`, while `false`
swaps `1` and `2`. -/
private def threeStatePerm (x : Fin 3) (b : Bool) : Fin 3 :=
  if b then ![1, 0, 2] x else ![0, 2, 1] x

/-- The fair-coin probability measure on `Bool`. -/
noncomputable abbrev fairCoin : Measure Bool :=
  bernoulliMeasure true false unitInterval.half

/-- The Markov kernel on `Fin 3` represented by both `threeStateMono` and `threeStatePerm`. -/
private noncomputable def threeStateKernel : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x => fairCoin.map (threeStateMono x)

private theorem threeStateKernel_apply (x : Fin 3) :
    threeStateKernel x = fairCoin.map (threeStateMono x) :=
  Kernel.ofFunOfCountable_apply _ _

private theorem fairCoin_singleton (b : Bool) : fairCoin {b} = (1 / 2 : ℝ≥0∞) := by
  cases b
  · rw [fairCoin, bernoulliMeasure_apply_singleton_right _ (by decide), unitInterval.symm_half]
    simp [unitInterval.toNNReal_half, ENNReal.coe_inv]
  · rw [fairCoin, bernoulliMeasure_apply_singleton_left _ (by decide)]
    simp [unitInterval.toNNReal_half, ENNReal.coe_inv]

private instance : IsMarkovKernel threeStateKernel := by
  refine ⟨fun x ↦ ?_⟩
  rw [threeStateKernel_apply, fairCoin, map_bernoulliMeasure]
  infer_instance

private theorem monotone_threeStateMono (b : Bool) : Monotone fun x => threeStateMono x b := by
  intro x y hxy
  cases b <;> fin_cases x <;> fin_cases y <;> simp [threeStateMono] at hxy ⊢

private theorem threeStatePerm_injective (b : Bool) :
    Function.Injective fun x => threeStatePerm x b := by
  intro x y hxy
  cases b <;> fin_cases x <;> fin_cases y <;> simp [threeStatePerm] at hxy ⊢

private theorem map_threeStatePerm_eq_kernel (x : Fin 3) :
    fairCoin.map (threeStatePerm x) = threeStateKernel x := by
  rw [threeStateKernel_apply]
  fin_cases x
  · have h : threeStatePerm 0 = threeStateMono 0 := by
      funext b
      cases b <;> rfl
    simp only [Fin.mk_zero, h]
  · rw [fairCoin, map_bernoulliMeasure, map_bernoulliMeasure]
    have ht : threeStatePerm 1 true = threeStateMono 1 false := by decide
    have hf : threeStatePerm 1 false = threeStateMono 1 true := by decide
    rw [Fin.mk_one, ht, hf, bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_half,
      add_comm]
  · have h : threeStatePerm 2 = threeStateMono 2 := by
      funext b
      cases b <;> rfl
    exact congrArg (fun f ↦ fairCoin.map f) h

private theorem height_top_fin3 : (Order.height (⊤ : Fin 3)).toNat = 2 := by
  have h : Order.krullDim (Fin 3) = ((2 : ℕ) : WithBot ℕ∞) :=
    Order.krullDim_eq_natCast_iff_natCard_eq.mpr (by simp)
  rw [← Order.height_top_eq_krullDim, ← WithBot.coe_natCast, WithBot.coe_inj] at h
  rw [h, ENat.toNat_natCast]

private theorem threeStateKernel_real_apply (x : Fin 3) (A : Set (Fin 3)) :
    (threeStateKernel x).real A =
      (have := Classical.propDecidable; if threeStateMono x false ∈ A then (1 / 2 : ℝ) else 0) +
      (have := Classical.propDecidable; if threeStateMono x true ∈ A then (1 / 2 : ℝ) else 0) := by
  classical
  rw [threeStateKernel_apply, fairCoin, map_bernoulliMeasure,
    bernoulliMeasure_real_apply _ MeasurableSet.of_discrete]
  split_ifs <;> norm_num

private theorem threeStateKernel_tvBetweenStarts_one :
    threeStateKernel.tvBetweenStarts 1 = 1 / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Kernel.tvBetweenStarts_le_iff]
    intro x y
    rw [pow_one, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    refine (tvDist_le_two_mul_iff (by simp)).mpr fun A _ => ?_
    rw [threeStateKernel_real_apply x A, threeStateKernel_real_apply y A]
    have h0f : threeStateMono 0 false = 0 := rfl
    have h0t : threeStateMono 0 true = 1 := rfl
    have h1f : threeStateMono 1 false = 0 := rfl
    have h1t : threeStateMono 1 true = 2 := rfl
    have h2f : threeStateMono 2 false = 1 := rfl
    have h2t : threeStateMono 2 true = 2 := rfl
    fin_cases x <;> fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0f, h0t, h1f, h1t, h2f, h2t] <;>
      split_ifs <;> linarith
  · have hpair := threeStateKernel.tvDist_pow_apply_div_two_le_tvBetweenStarts (t := 1) 0 2
    rw [pow_one] at hpair
    have habs := abs_measureReal_sub_le_tvDist_div_two
      (μ := threeStateKernel 0) (ν := threeStateKernel 2) (by simp) ({0} : Set (Fin 3))
    have h0 : (threeStateKernel 0).real {0} = 1 / 2 := by
      rw [threeStateKernel_real_apply]
      norm_num [threeStateMono]
    have h2 : (threeStateKernel 2).real {0} = 0 := by
      rw [threeStateKernel_real_apply]
      norm_num [threeStateMono]
    rw [h0, h2] at habs
    norm_num at habs
    exact habs.trans hpair

private theorem forwardMap_threeStateMono_alt (u : ℕ → Bool) :
    ∀ m : ℕ, (∀ k < m, u (k + 1) = !(u k)) →
      forwardMap threeStateMono u (m + 1) 0 = (if u m then 1 else 0) ∧
      forwardMap threeStateMono u (m + 1) 2 = (if u m then 2 else 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [forwardMap_one, forwardMap_one]
    cases u 0 <;> simp [threeStateMono]
  | succ m ih =>
    intro h
    obtain ⟨h0, h2⟩ := ih fun k hk => h k (hk.trans m.lt_succ_self)
    have hstep : u (m + 1) = !(u m) := h m m.lt_succ_self
    rw [forwardMap_succ _ _ (m + 1), forwardMap_succ _ _ (m + 1), h0, h2, hstep]
    cases u m <;> simp [threeStateMono]

private theorem forwardMap_threeStateMono_eq_of_repeat (u : ℕ → Bool) :
    ∀ m : ℕ, (∃ k < m, u (k + 1) = u k) →
      forwardMap threeStateMono u (m + 1) 0 = forwardMap threeStateMono u (m + 1) 2 := by
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk, _⟩
    exact (Nat.not_lt_zero k hk).elim
  | succ m ih =>
    rintro ⟨k, hk, hku⟩
    rw [forwardMap_succ _ _ (m + 1), forwardMap_succ _ _ (m + 1)]
    by_cases hlt : k < m
    · rw [ih ⟨k, hlt, hku⟩]
    · have hkm : k = m := by omega
      rw [hkm] at hku
      by_cases halt : ∀ j < m, u (j + 1) = !(u j)
      · obtain ⟨h0, h2⟩ := forwardMap_threeStateMono_alt u m halt
        rw [h0, h2, hku]
        cases u m <;> rfl
      · push Not at halt
        obtain ⟨j, hj, hju⟩ := halt
        have heq : u (j + 1) = u j := by
          cases h1 : u (j + 1) <;> cases h2 : u j <;> simp_all
        rw [ih ⟨j, hj, heq⟩]

private theorem lt_forwardCoalescenceTime_threeStateMono_iff (u : ℕ → Bool) (m : ℕ) :
    ((m + 1 : ℕ) : ℕ∞) < forwardCoalescenceTime threeStateMono u ↔
      ∀ k < m, u (k + 1) = !(u k) := by
  have hbot : (⊥ : Fin 3) = 0 := by decide
  have htop : (⊤ : Fin 3) = 2 := by decide
  rw [lt_forwardCoalescenceTime_iff_bot_ne_top monotone_threeStateMono, hbot, htop]
  constructor
  · intro hne k hk
    by_contra h
    have heq : u (k + 1) = u k := by cases h1 : u (k + 1) <;> cases h2 : u k <;> simp_all
    exact hne (forwardMap_threeStateMono_eq_of_repeat u m ⟨k, hk, heq⟩)
  · intro halt heq
    obtain ⟨h0, h2⟩ := forwardMap_threeStateMono_alt u m halt
    rw [h0, h2] at heq
    cases h : u m <;> simp [h] at heq

private theorem infinitePi_fairCoin_alt (m : ℕ) :
    Measure.infinitePi (fun _ : ℕ => fairCoin) {u : ℕ → Bool | ∀ k < m, u (k + 1) = !(u k)} =
      (1 / 2 : ℝ≥0∞) ^ m := by
  let pat (b : Bool) (k : ℕ) : Bool := if k % 2 = 0 then b else !b
  let cyl (b : Bool) : Set (ℕ → Bool) :=
    Set.pi (range (m + 1) : Set ℕ) fun k => {pat b k}
  have hpat_step (b : Bool) (k : ℕ) : pat b (k + 1) = !(pat b k) := by
    have hpar : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
    by_cases h : k % 2 = 0 <;> simp [pat, h, hpar]
  have hmem (u : ℕ → Bool) (b : Bool) :
      u ∈ cyl b ↔ u 0 = b ∧ ∀ k < m, u (k + 1) = !(u k) := by
    simp only [cyl, Set.mem_pi, mem_coe, mem_range, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨by simpa [pat] using h 0 m.zero_lt_succ, fun k hk => ?_⟩
      rw [h (k + 1) (by omega), h k (by omega), hpat_step]
    · rintro ⟨h0, halt⟩ k hk
      induction k with
      | zero => simpa [pat] using h0
      | succ k ih => rw [halt k (by omega), ih (by omega), hpat_step]
  have hunion : {u : ℕ → Bool | ∀ k < m, u (k + 1) = !(u k)} = cyl false ∪ cyl true := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, hmem]
    cases u 0 <;> simp
  have hdisj : Disjoint (cyl false) (cyl true) := Set.disjoint_left.mpr fun u h0 h1 => by
    obtain ⟨hf, _⟩ := (hmem u false).mp h0
    obtain ⟨ht, _⟩ := (hmem u true).mp h1
    exact Bool.false_ne_true (hf.symm.trans ht)
  have hcyl (b : Bool) : Measure.infinitePi (fun _ : ℕ => fairCoin) (cyl b) =
      (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    simp [fairCoin_singleton]
  have hm_true : MeasurableSet (cyl true) :=
    MeasurableSet.pi (range (m + 1)).countable_toSet fun _ _ => MeasurableSet.of_discrete
  rw [hunion, measure_union hdisj hm_true, hcyl false, hcyl true, pow_succ, ← mul_two,
    mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- The mean backward coalescence time of the clamped three-state walk is three. -/
theorem lintegral_threeStateMono_eq_three :
    ∫⁻ u, (backwardCoalescenceTime threeStateMono u : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => fairCoin) = 3 := by
  let P := Measure.infinitePi (fun _ : ℕ => fairCoin)
  have hlaw (i : ℕ) : HasLaw (fun u : ℕ → Bool => u i) fairCoin P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  rw [← lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime
    Measurable.of_discrete (iIndepFun_eval_infinitePi _) hlaw,
    lintegral_enat_eq_tsum P fun t =>
      (measurable_forwardCoalescenceTime Measurable.of_discrete)
        (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (t : ℕ∞)))]
  let g (t : ℕ) : ℝ≥0∞ := P {u | (t : ℕ∞) < forwardCoalescenceTime threeStateMono u}
  have h0 : g 0 = 1 := by
    have hset : {u | (0 : ℕ∞) < forwardCoalescenceTime threeStateMono u} = Set.univ := by
      ext u
      simp [pos_iff_ne_zero, not_subsingleton (Fin 3)]
    simp only [g, Nat.cast_zero, hset, measure_univ]
  have htail : ∑' m : ℕ, g (m + 1) = 2 := by
    have hterm (m : ℕ) : g (m + 1) = (1 / 2 : ℝ≥0∞) ^ m := by
      simpa only [g, lt_forwardCoalescenceTime_threeStateMono_iff] using infinitePi_fairCoin_alt m
    simp_rw [hterm, ENNReal.tsum_geometric]
    rw [one_div, ENNReal.one_sub_inv_two, inv_inv]
  have hsum : HasSum g (g 0 + ∑' m : ℕ, g (m + 1)) :=
    (CompleteLattice.summable (α := ℝ≥0∞) (f := fun m => g (m + 1))).hasSum.zero_add
  have hg : ∑' t : ℕ, g t = 3 := by
    rw [hsum.tsum_eq, h0, htail]
    norm_num
  simpa only [g] using hg

private theorem threeStateKernel_tvBetweenStarts_two_le :
    threeStateKernel.tvBetweenStarts 2 ≤ Real.exp (-1) := by
  have h2 : threeStateKernel.tvBetweenStarts 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [mul_one, threeStateKernel_tvBetweenStarts_one] using
      Kernel.tvBetweenStarts_mul_le (κ := threeStateKernel) (t := 1) 2
  linarith [Real.exp_neg_one_gt_d9]

/-- **Edge check (`t = 0` / one-state space):** on `PUnit`, `κ.tvBetweenStarts 0 = 0 ≤ exp (-1)`
and `Order.height (⊤ : PUnit) = 0`, and both sides of `lintegral_backwardCoalescenceTime_le` equal
`0`. -/
example (κ : Kernel PUnit PUnit) [IsMarkovKernel κ] :
    κ.tvBetweenStarts 0 ≤ Real.exp (-1) ∧
    (Order.height (⊤ : PUnit)).toNat = 0 ∧
    ∫⁻ u, (backwardCoalescenceTime (fun (_ : PUnit) (_ : Bool) => PUnit.unit) u : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => fairCoin) =
    (0 : ℕ) * ENNReal.ofReal (Real.log ((Order.height (⊤ : PUnit)).toNat : ℝ) +
      Real.exp 1 / (Real.exp 1 - 1)) := by
  refine ⟨by rw [Kernel.tvBetweenStarts_of_subsingleton]; exact (Real.exp_pos _).le, ?_, ?_⟩
  · rw [Order.height_eq_zero.mpr (fun _ _ ↦ (Subsingleton.elim _ _).le), ENat.toNat_zero]
  · simp [backwardCoalescenceTime_eq_zero_iff.mpr inferInstance]

/-- **Concrete check (3-state monotone walk at `t = 2`):** for `threeStateMono` on `Fin 3`,
`ℓ = 2`, `E T = 3`, `κ.tvBetweenStarts 2 ≤ 1 / 4 ≤ exp (-1)`, and
`lintegral_backwardCoalescenceTime_le` gives `3 ≤ 2 * (log 2 + e / (e - 1))`. -/
example :
    ∫⁻ u, (backwardCoalescenceTime threeStateMono u : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => fairCoin) = 3 ∧
    (3 : ℝ≥0∞) ≤ (2 : ℕ) * ENNReal.ofReal (Real.log 2 + Real.exp 1 / (Real.exp 1 - 1)) := by
  let P := Measure.infinitePi (fun _ : ℕ => fairCoin)
  have hlaw (i : ℕ) : HasLaw (fun u : ℕ → Bool => u i) fairCoin P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hbound := lintegral_backwardCoalescenceTime_le (P := P) (U := fun i u => u i)
    (ρ := fairCoin) (κ := threeStateKernel) Measurable.of_discrete monotone_threeStateMono
    (iIndepFun_eval_infinitePi _) hlaw
      (fun x => (threeStateKernel_apply x).symm) threeStateKernel_tvBetweenStarts_two_le
  refine ⟨lintegral_threeStateMono_eq_three, ?_⟩
  rw [← lintegral_threeStateMono_eq_three]
  simpa only [P, height_top_fin3, Nat.cast_ofNat] using hbound

/-- **Counterexample to relaxing the distance threshold to one half.** For the monotone
three-state
walk at `t = 1`, `κ.tvBetweenStarts 1 = 1 / 2 > exp (-1)`, all other hypotheses of
`lintegral_backwardCoalescenceTime_le` hold, and the bound fails because
`log 2 + e / (e - 1) < 3 = E T`. -/
example :
    Real.exp (-1) < threeStateKernel.tvBetweenStarts 1 ∧
    ¬ (∫⁻ u, (backwardCoalescenceTime threeStateMono u : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => fairCoin) ≤
      (1 : ℕ) * ENNReal.ofReal (Real.log ((Order.height (⊤ : Fin 3)).toNat : ℝ) +
        Real.exp 1 / (Real.exp 1 - 1))) := by
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  refine ⟨?_, ?_⟩
  · rw [threeStateKernel_tvBetweenStarts_one]
    exact Real.exp_neg_one_lt_half
  · rw [lintegral_threeStateMono_eq_three, height_top_fin3, Nat.cast_one, one_mul]
    have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) he2
    have hfrac : Real.exp 1 / (Real.exp 1 - 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hlt : Real.log (2 : ℕ) + Real.exp 1 / (Real.exp 1 - 1) < 3 := by
      norm_num
      linarith
    exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt |>.trans_eq
      (by norm_num))

/-- **Counterexample without monotonicity.** `threeStatePerm` represents the same
kernel `threeStateKernel`, which satisfies `κ.tvBetweenStarts 2 ≤ exp (-1)`, yet every composition
is a permutation so `T = ⊤` everywhere and `E T = ⊤`, violating the finite upper bound at
`t = 2`. -/
example :
    (∀ x, fairCoin.map (threeStatePerm x) = threeStateKernel x) ∧
    threeStateKernel.tvBetweenStarts 2 ≤ Real.exp (-1) ∧
    ¬ (∫⁻ u, (backwardCoalescenceTime threeStatePerm u : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => fairCoin) ≤
      (2 : ℕ) * ENNReal.ofReal (Real.log ((Order.height (⊤ : Fin 3)).toNat : ℝ) +
        Real.exp 1 / (Real.exp 1 - 1))) := by
  refine ⟨map_threeStatePerm_eq_kernel, threeStateKernel_tvBetweenStarts_two_le, ?_⟩
  have hinj (u : ℕ → Bool) (t : ℕ) : Function.Injective (backwardMap threeStatePerm u t) := by
    induction t with
    | zero =>
      rw [backwardMap_zero]
      exact Function.injective_id
    | succ t ih =>
      rw [funext (backwardMap_succ _ _ t)]
      exact ih.comp (threeStatePerm_injective (u t))
  have htop (u : ℕ → Bool) : backwardCoalescenceTime threeStatePerm u = ⊤ :=
    backwardCoalescenceTime_eq_top_iff.mpr fun t h =>
      (by decide : (0 : Fin 3) ≠ 1) (hinj u t (h 0 1))
  simp only [htop, ENat.toENNReal_top, lintegral_const, measure_univ, mul_one]
  exact not_le_of_gt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)

end TauCeti.Probability.ThreeStateCoalescence
