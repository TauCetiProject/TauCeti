/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Probability.Ergodic.Bernoulli.TwoSided
import TauCeti.Probability.ProductMeasure

/-!
# Block Bernoulli measures on `ℤ → Bool`

For `s ∈ [0, 1]`, the block measure `β` on `ℤ → Bool` (`TauCeti.blockBernoulli s`) makes the pairs
`(ε_{2k}, ε_{2k+1})` independent, each equal to `(1, 1)` with probability `s` and to `(0, 0)`
otherwise: it is the image of the Bernoulli measure on `ℤ → Bool × Bool` with law
`Ber((1, 1), (0, 0), s)` under `TauCeti.interleavePairs`, which writes the pair at `k` in the
positions `2k`, `2k + 1`. The phase-randomised block measure is `β_s = (β + σ_*β)/2`
(`TauCeti.phaseBlockBernoulli s`), for the shift `σ ε = (x ↦ ε (x − 1))`, which is
`SymbolicDynamics.FullShift.shift (-1)`.

* `interleavePairs` turns the shift by `1` of pairs into the shift by `2`
  (`TauCeti.interleavePairs_shift_one`), so `β` is invariant and ergodic under the shift by `2`
  (`TauCeti.ergodic_shift_two_blockBernoulli`), as a factor of the two-sided Bernoulli shift.
* `β_s` is invariant and ergodic under `σ` (`TauCeti.ergodic_shift_neg_one_phaseBlockBernoulli`):
  a `σ`-invariant event is invariant under the shift by `2`, so it has `β`-mass `0` or `1`, and
  `σ_*β` gives it the same mass as `β`. The Bernoulli measure `Bern(s)^{⊗ℤ}` is ergodic under `σ`
  too (`MeasureTheory.Measure.ergodic_shift_neg_one_infinitePi_const`).
* Under `β`, each block `(ε_{2k}, ε_{2k+1})` has law `Ber((1, 1), (0, 0), s)` and each coordinate
  has law `Ber(1, 0, s)` (`TauCeti.measurePreserving_block_blockBernoulli`,
  `TauCeti.measurePreserving_eval_blockBernoulli`).
* Both `β_s` and `Bern(s)^{⊗ℤ}` have density `s`: the event `{ε x = 1}` has mass `s`
  (`TauCeti.phaseBlockBernoulli_real_apply_eq_true`,
  `TauCeti.Probability.measureReal_infinitePi_bernoulliMeasure_eval_eq_true`). They are distinct
  for `0 < s < 1` (`TauCeti.phaseBlockBernoulli_ne_infinitePi_bernoulli`): the event
  `{ε 0 = ε 1 = 1}` has mass `s²` under `Bern(s)^{⊗ℤ}` and `(s + s²)/2` under `β_s`
  (`TauCeti.infinitePi_bernoulli_real_apply_zero_one`,
  `TauCeti.phaseBlockBernoulli_real_apply_zero_one`).

So `β_s` and `Bern(s)^{⊗ℤ}` are two distinct ergodic `σ`-invariant measures of the same density `s`.

## References

* S. Sheffield, *Random surfaces*, Astérisque 304 (2005), Theorem 9.5.1, and R. Kenyon,
  *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Exercise 13: non-uniqueness of the
  ergodic Gibbs measures of lozenge tilings at the slopes on the edges of the slope triangle, which
  these two measures exhibit.
-/

public section

open MeasureTheory Set SymbolicDynamics.FullShift ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti

/-! ### The block measure -/

/-- Write a sequence of pairs as a sequence of symbols: the pair at `k` fills the positions `2k`
and `2k + 1`. -/
def interleavePairs {A : Type*} (p : ℤ → A × A) (x : ℤ) : A :=
  if Even x then (p (x / 2)).1 else (p (x / 2)).2

theorem interleavePairs_apply {A : Type*} (p : ℤ → A × A) (x : ℤ) :
    interleavePairs p x = if Even x then (p (x / 2)).1 else (p (x / 2)).2 :=
  (rfl)

@[simp]
theorem interleavePairs_two_mul {A : Type*} (p : ℤ → A × A) (k : ℤ) :
    interleavePairs p (2 * k) = (p k).1 := by
  simp [interleavePairs]

@[simp]
theorem interleavePairs_two_mul_add_one {A : Type*} (p : ℤ → A × A) (k : ℤ) :
    interleavePairs p (2 * k + 1) = (p k).2 := by
  have h : (2 * k + 1) / 2 = k := by omega
  simp [interleavePairs, h]

@[fun_prop]
theorem measurable_interleavePairs {A : Type*} [MeasurableSpace A] :
    Measurable (interleavePairs (A := A)) :=
  measurable_pi_iff.2 fun x => by
    unfold interleavePairs
    split_ifs
    · exact measurable_fst.comp (measurable_pi_apply _)
    · exact measurable_snd.comp (measurable_pi_apply _)

/-- `interleavePairs` turns the shift by `1` of pairs into the shift by `2` of symbols. -/
theorem interleavePairs_shift_one {A : Type*} (p : ℤ → A × A) :
    interleavePairs (shift 1 p) = shift 2 (interleavePairs p) := by
  funext x
  have h : (2 + x) / 2 = 1 + x / 2 := by omega
  simp only [interleavePairs, shift_apply, h, Int.even_add, even_two, true_iff]

variable (s : I)

/-- The law of a pair `(1, 1)` with probability `s` and `(0, 0)` otherwise. -/
noncomputable def pairBernoulli : Measure (Bool × Bool) :=
  Ber((true, true), (false, false), s)

theorem pairBernoulli_def : pairBernoulli s = Ber((true, true), (false, false), s) :=
  (rfl)

instance : IsProbabilityMeasure (pairBernoulli s) := by
  unfold pairBernoulli
  infer_instance

/-- **The block measure** `β`: the pairs `(ε_{2k}, ε_{2k+1})` are independent, equal to `(1, 1)`
with probability `s` and to `(0, 0)` otherwise. -/
noncomputable def blockBernoulli : Measure (ℤ → Bool) :=
  (Measure.infinitePi fun _ : ℤ => pairBernoulli s).map interleavePairs

theorem blockBernoulli_def :
    blockBernoulli s = (Measure.infinitePi fun _ : ℤ => pairBernoulli s).map interleavePairs :=
  (rfl)

instance : IsProbabilityMeasure (blockBernoulli s) := by
  unfold blockBernoulli
  infer_instance

/-- Under `β`, the block `(ε_{2k}, ε_{2k+1})` has law `Ber((1, 1), (0, 0), s)`. -/
theorem measurePreserving_block_blockBernoulli (k : ℤ) :
    MeasurePreserving (fun ε : ℤ → Bool => (ε (2 * k), ε (2 * k + 1))) (blockBernoulli s)
      (pairBernoulli s) := by
  have h : (fun ε : ℤ → Bool => (ε (2 * k), ε (2 * k + 1))) ∘ interleavePairs =
      fun p => p k := by
    funext p
    simp
  refine ⟨by fun_prop, ?_⟩
  rw [blockBernoulli, Measure.map_map (by fun_prop) measurable_interleavePairs, h,
    Measure.infinitePi_map_eval]

/-- Under `β`, each coordinate has law `Ber(1, 0, s)`. -/
theorem measurePreserving_eval_blockBernoulli (x : ℤ) :
    MeasurePreserving (fun ε : ℤ → Bool => ε x) (blockBernoulli s) Ber(true, false, s) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' x
  · have h := (measurable_fst.measurePreserving (pairBernoulli s)).comp
      (measurePreserving_block_blockBernoulli s k)
    simpa [pairBernoulli, Function.comp_def] using h
  · have h := (measurable_snd.measurePreserving (pairBernoulli s)).comp
      (measurePreserving_block_blockBernoulli s k)
    simpa [pairBernoulli, Function.comp_def] using h

/-- **The block measure is ergodic for the shift by `2`.** -/
theorem ergodic_shift_two_blockBernoulli : Ergodic (shift (A := Bool) 2) (blockBernoulli s) :=
  (measurable_interleavePairs.measurePreserving _).ergodic_of_ergodic_semiconj
    (Measure.ergodic_shift_one_infinitePi_const (pairBernoulli s)) (measurable_shift _)
    fun p => interleavePairs_shift_one p

theorem ergodic_shift_neg_two_blockBernoulli :
    Ergodic (shift (A := Bool) (-2)) (blockBernoulli s) :=
  (ergodic_shift_two_blockBernoulli s).shift_neg

/-! ### The phase-randomised block measure -/

/-- **The phase-randomised block measure** `β_s = (β + σ_*β)/2`, for the shift
`σ ε = (x ↦ ε (x − 1))`. -/
noncomputable def phaseBlockBernoulli : Measure (ℤ → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (blockBernoulli s + (blockBernoulli s).map (shift (-1)))

theorem phaseBlockBernoulli_def :
    phaseBlockBernoulli s =
      (2 : ℝ≥0∞)⁻¹ • (blockBernoulli s + (blockBernoulli s).map (shift (-1))) :=
  (rfl)

theorem phaseBlockBernoulli_apply {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    phaseBlockBernoulli s E = 2⁻¹ * (blockBernoulli s E + blockBernoulli s (shift (-1) ⁻¹' E)) := by
  rw [phaseBlockBernoulli, smul_apply, add_apply, Measure.map_apply (measurable_shift _) hE,
    smul_eq_mul]

theorem phaseBlockBernoulli_real_apply {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    (phaseBlockBernoulli s).real E =
      ((blockBernoulli s).real E + (blockBernoulli s).real (shift (-1) ⁻¹' E)) / 2 := by
  rw [phaseBlockBernoulli, measureReal_ennreal_smul_apply, measureReal_add_apply,
    map_measureReal_apply (measurable_shift _) hE, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    inv_mul_eq_div]

/-- `β_s` and `β` agree on `σ`-invariant measurable events. -/
theorem phaseBlockBernoulli_apply_of_preimage_shift_eq {E : Set (ℤ → Bool)}
    (hE : MeasurableSet E) (h : shift (-1) ⁻¹' E = E) :
    phaseBlockBernoulli s E = blockBernoulli s E := by
  rw [phaseBlockBernoulli_apply s hE, h, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

instance : IsProbabilityMeasure (phaseBlockBernoulli s) :=
  ⟨by rw [phaseBlockBernoulli_apply_of_preimage_shift_eq s .univ preimage_univ, measure_univ]⟩

/-- **`β_s` is invariant under `σ`.** -/
theorem measurePreserving_shift_neg_one_phaseBlockBernoulli :
    MeasurePreserving (shift (A := Bool) (-1)) (phaseBlockBernoulli s) (phaseBlockBernoulli s) := by
  refine ⟨measurable_shift _, ?_⟩
  -- `σ_*β_s = (σ_*β + σ²_*β)/2`, and `σ² = shift (-2)` preserves `β`.
  have h2 : shift (A := Bool) (-1) ∘ shift (-1) = shift (-2) := by
    funext x
    rw [Function.comp_apply, ← shift_add]
    norm_num
  rw [phaseBlockBernoulli, Measure.map_smul, Measure.map_add _ _ (measurable_shift _),
    Measure.map_map (measurable_shift _) (measurable_shift _), h2,
    (ergodic_shift_neg_two_blockBernoulli s).toMeasurePreserving.map_eq, add_comm]
  exact (measurable_shift _).aemeasurable

/-- **`β_s` is ergodic for `σ`.** -/
theorem ergodic_shift_neg_one_phaseBlockBernoulli :
    Ergodic (shift (A := Bool) (-1)) (phaseBlockBernoulli s) := by
  have hmp := measurePreserving_shift_neg_one_phaseBlockBernoulli s
  refine ⟨hmp, PreErgodic.of_preimage_eq_of_measurable (measurable_shift _)
    hmp.quasiMeasurePreserving fun A hA hinv => ?_⟩
  -- A `σ`-invariant event is invariant under `σ² = shift (-2)`, so it has `β`-mass `0` or `1`,
  -- and `β_s` gives it the same mass as `β`.
  have hinv2 : shift (A := Bool) (-2) ⁻¹' A = A := by
    simpa using preimage_shift_zsmul_eq_of_preimage_shift_eq hinv 2
  have hβ := (ergodic_shift_neg_two_blockBernoulli s).prob_eq_zero_or_one hA.nullMeasurableSet
    (by rw [hinv2])
  have heq := phaseBlockBernoulli_apply_of_preimage_shift_eq s hA hinv
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases hβ with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 (heq.trans h0))
  · exact Or.inl (ae_iff.2 ((prob_compl_eq_zero_iff hA).2 (heq.trans h1)))

/-! ### Densities -/

/-- The block measure has density `s`. -/
theorem blockBernoulli_real_apply_eq_true (x : ℤ) :
    (blockBernoulli s).real {ε | ε x = true} = s := by
  rw [← preimage_ofPred_eq (p := (· = true)) (f := fun ε : ℤ → Bool => ε x),
    (measurePreserving_eval_blockBernoulli s x).measureReal_preimage
      (MeasurableSet.of_discrete).nullMeasurableSet]
  simp

/-- `β_s` has density `s`. -/
theorem phaseBlockBernoulli_real_apply_eq_true (x : ℤ) :
    (phaseBlockBernoulli s).real {ε | ε x = true} = s := by
  have hσ : shift (A := Bool) (-1) ⁻¹' {ε | ε x = true} = {ε | ε (-1 + x) = true} := by
    ext ε
    simp
  rw [phaseBlockBernoulli_real_apply s (measurableSet_eq_fun (measurable_pi_apply x)
    measurable_const), hσ, blockBernoulli_real_apply_eq_true, blockBernoulli_real_apply_eq_true,
    add_self_div_two]

/-! ### Distinctness -/

private theorem measurableSet_setOf_and (i j : ℤ) :
    MeasurableSet {ε : ℤ → Bool | ε i = true ∧ ε j = true} :=
  (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)

/-- Under `Bern(s)^{⊗ℤ}`, `{ε 0 = ε 1 = 1}` has mass `s²`. -/
theorem infinitePi_bernoulli_real_apply_zero_one :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).real {ε | ε 0 = true ∧ ε 1 = true} =
      (s : ℝ) ^ 2 := by
  have h := infinitePi_real_setOf_mem_and_mem (fun _ : ℤ => Ber(true, false, s)) (i := 0) (j := 1)
    (by decide) (MeasurableSet.of_discrete (s := {true})) (MeasurableSet.of_discrete (s := {true}))
  simp only [mem_singleton_iff] at h
  rw [h]
  simp [sq]

/-- Under the block measure `β`, `{ε 0 = ε 1 = 1}` has mass `s`: positions `0` and `1` form one
block. -/
theorem blockBernoulli_real_apply_zero_one :
    (blockBernoulli s).real {ε | ε 0 = true ∧ ε 1 = true} = s := by
  have hpre : {ε : ℤ → Bool | ε 0 = true ∧ ε 1 = true} =
      (fun ε : ℤ → Bool => (ε (2 * 0), ε (2 * 0 + 1))) ⁻¹' {(true, true)} := by
    ext ε
    simp
  rw [hpre, (measurePreserving_block_blockBernoulli s 0).measureReal_preimage
    (MeasurableSet.of_discrete).nullMeasurableSet, pairBernoulli_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp)]

/-- Under `β`, `{ε (-1) = ε 0 = 1}` has mass `s²`: positions `-1` and `0` lie in different
blocks. -/
theorem blockBernoulli_real_apply_neg_one_zero :
    (blockBernoulli s).real {ε | ε (-1) = true ∧ ε 0 = true} = (s : ℝ) ^ 2 := by
  have hpre : interleavePairs ⁻¹' {ε : ℤ → Bool | ε (-1) = true ∧ ε 0 = true} =
      {p : ℤ → Bool × Bool | p (-1) ∈ {q | q.2 = true} ∧ p 0 ∈ {q | q.1 = true}} := by
    ext p
    have h1 := interleavePairs_two_mul_add_one p (-1)
    have h0 := interleavePairs_two_mul p 0
    norm_num at h0 h1
    simp [h0, h1]
  rw [blockBernoulli_def,
    map_measureReal_apply measurable_interleavePairs (measurableSet_setOf_and (-1) 0), hpre,
    infinitePi_real_setOf_mem_and_mem _ (by decide) MeasurableSet.of_discrete
      MeasurableSet.of_discrete, pairBernoulli_def, sq]
  congr 1 <;>
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp)
      (by simp)

/-- Under `β_s`, `{ε 0 = ε 1 = 1}` has mass `(s + s²)/2`. -/
theorem phaseBlockBernoulli_real_apply_zero_one :
    (phaseBlockBernoulli s).real {ε | ε 0 = true ∧ ε 1 = true} = (s + (s : ℝ) ^ 2) / 2 := by
  have hσ : shift (-1) ⁻¹' {ε : ℤ → Bool | ε 0 = true ∧ ε 1 = true} =
      {ε | ε (-1) = true ∧ ε 0 = true} := by
    ext ε
    simp
  rw [phaseBlockBernoulli_real_apply s (measurableSet_setOf_and 0 1), hσ,
    blockBernoulli_real_apply_zero_one, blockBernoulli_real_apply_neg_one_zero]

/-- **`β_s` and `Bern(s)^{⊗ℤ}` are distinct for `0 < s < 1`**: they give `{ε 0 = ε 1 = 1}` the
masses `(s + s²)/2` and `s²`. -/
theorem phaseBlockBernoulli_ne_infinitePi_bernoulli (h0 : (s : ℝ) ≠ 0) (h1 : (s : ℝ) ≠ 1) :
    phaseBlockBernoulli s ≠ Measure.infinitePi fun _ : ℤ => Ber(true, false, s) := fun h => by
  have := phaseBlockBernoulli_real_apply_zero_one s
  rw [h, infinitePi_bernoulli_real_apply_zero_one] at this
  have : (s : ℝ) * (s - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h0 h
  · exact h1 (by linarith)

end TauCeti
