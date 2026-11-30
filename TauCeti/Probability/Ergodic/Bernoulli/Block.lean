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
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Probability.Ergodic.Bernoulli.TwoSided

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
  too (`TauCeti.ergodic_shift_neg_one_infinitePi_const`).
* Both have density `s`: the event `{ε x = 1}` has mass `s`
  (`TauCeti.phaseBlockBernoulli_real_apply_eq_true`,
  `TauCeti.infinitePi_bernoulli_real_apply_eq_true`). They are distinct for `0 < s < 1`: the
  event `{ε 0 = ε 1 = 1}` has mass `s²` under `Bern(s)^{⊗ℤ}` and `(s + s²)/2` under `β_s` (Checks
  in `TauCeti.Examples.Probability.Ergodic.Bernoulli.Block`).

These are the two ergodic shift-invariant measures of density `s` on the row codes of the plane
tilings without lozenges of type 2, in the lozenge-tiling roadmap's construction of two ergodic
Gibbs measures of every slope `(s, 0)` with `0 < s < 1`.
-/

public section

open MeasureTheory Set SymbolicDynamics.FullShift ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti

/-! ### Ergodicity of the inverse shift -/

/-- If the shift by `k` is ergodic, so is the shift by `-k`, its inverse (Mathlib's
`Ergodic.symm`). -/
theorem ergodic_shift_neg_of_ergodic_shift {A : Type*} [MeasurableSpace A] {μ : Measure (ℤ → A)}
    {k : ℤ} (h : Ergodic (shift k) μ) : Ergodic (shift (-k)) μ := by
  have h1 : Ergodic (shiftEquiv (A := A) k) μ := by
    rw [coe_shiftEquiv]
    exact h
  have := h1.symm
  rwa [coe_shiftEquiv_symm] at this

/-- **The two-sided Bernoulli shift is ergodic for the inverse shift** `σ ε = (x ↦ ε (x − 1))`. -/
theorem ergodic_shift_neg_one_infinitePi_const {A : Type*} [MeasurableSpace A] (p : Measure A)
    [IsProbabilityMeasure p] :
    Ergodic (shift (A := A) (-1 : ℤ)) (Measure.infinitePi fun _ : ℤ ↦ p) :=
  ergodic_shift_neg_of_ergodic_shift (Measure.ergodic_shift_one_infinitePi_const p)

/-! ### The block measure -/

/-- Write a sequence of pairs as a sequence of symbols: the pair at `k` fills the positions `2k`
and `2k + 1`. -/
def interleavePairs {A : Type*} (p : ℤ → A × A) (x : ℤ) : A :=
  if Even x then (p (x / 2)).1 else (p (x / 2)).2

theorem interleavePairs_two_mul {A : Type*} (p : ℤ → A × A) (k : ℤ) :
    interleavePairs p (2 * k) = (p k).1 := by
  simp [interleavePairs]

theorem interleavePairs_two_mul_add_one {A : Type*} (p : ℤ → A × A) (k : ℤ) :
    interleavePairs p (2 * k + 1) = (p k).2 := by
  have h : (2 * k + 1) / 2 = k := by omega
  simp [interleavePairs, h]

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

/-- **The block measure is ergodic for the shift by `2`**, as a factor of the two-sided Bernoulli
shift on pairs. -/
theorem ergodic_shift_two_blockBernoulli : Ergodic (shift (A := Bool) 2) (blockBernoulli s) :=
  (measurable_interleavePairs.measurePreserving _).ergodic_of_ergodic_semiconj
    (Measure.ergodic_shift_one_infinitePi_const (pairBernoulli s)) (measurable_shift _)
    fun p => interleavePairs_shift_one p

theorem ergodic_shift_neg_two_blockBernoulli :
    Ergodic (shift (A := Bool) (-2)) (blockBernoulli s) :=
  ergodic_shift_neg_of_ergodic_shift (ergodic_shift_two_blockBernoulli s)

/-- **The phase-randomised block measure** `β_s = (β + σ_*β)/2`, for the shift
`σ ε = (x ↦ ε (x − 1))`. -/
noncomputable def phaseBlockBernoulli : Measure (ℤ → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (blockBernoulli s + (blockBernoulli s).map (shift (-1)))

theorem phaseBlockBernoulli_def :
    phaseBlockBernoulli s =
      (2 : ℝ≥0∞)⁻¹ • (blockBernoulli s + (blockBernoulli s).map (shift (-1))) :=
  (rfl)

instance : IsProbabilityMeasure (phaseBlockBernoulli s) := by
  constructor
  rw [phaseBlockBernoulli, smul_apply, add_apply,
    Measure.map_apply (measurable_shift _) MeasurableSet.univ, preimage_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem shift_neg_one_comp_shift_neg_one :
    shift (A := Bool) (-1) ∘ shift (-1) = shift (-2) := by
  funext x
  simp [← shift_add]

/-- **`β_s` is invariant under `σ`**: `σ_*β_s = (σ_*β + σ²_*β)/2` and `σ² = shift (-2)` preserves
`β`. -/
theorem measurePreserving_shift_neg_one_phaseBlockBernoulli :
    MeasurePreserving (shift (A := Bool) (-1)) (phaseBlockBernoulli s) (phaseBlockBernoulli s) := by
  refine ⟨measurable_shift _, ?_⟩
  rw [phaseBlockBernoulli, Measure.map_smul, Measure.map_add _ _ (measurable_shift _),
    Measure.map_map (measurable_shift _) (measurable_shift _), shift_neg_one_comp_shift_neg_one,
    (ergodic_shift_neg_two_blockBernoulli s).toMeasurePreserving.map_eq, add_comm]
  exact (measurable_shift _).aemeasurable

/-- **`β_s` is ergodic for `σ`**: a `σ`-invariant event is invariant under `σ² = shift (-2)`, so
it has `β`-mass `0` or `1`, and `σ_*β` gives it the same mass as `β`. -/
theorem ergodic_shift_neg_one_phaseBlockBernoulli :
    Ergodic (shift (A := Bool) (-1)) (phaseBlockBernoulli s) := by
  have hmp := measurePreserving_shift_neg_one_phaseBlockBernoulli s
  refine ⟨hmp, PreErgodic.of_preimage_eq_of_measurable (measurable_shift _)
    hmp.quasiMeasurePreserving fun A hA hinv => ?_⟩
  have hinv2 : shift (A := Bool) (-2) ⁻¹' A = A := by
    rw [← shift_neg_one_comp_shift_neg_one, preimage_comp, hinv, hinv]
  have hβ := (ergodic_shift_neg_two_blockBernoulli s).prob_eq_zero_or_one hA.nullMeasurableSet
    (by rw [hinv2])
  have heq : phaseBlockBernoulli s A = blockBernoulli s A := by
    rw [phaseBlockBernoulli, smul_apply, add_apply,
      Measure.map_apply (measurable_shift _) hA, hinv, ← two_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases hβ with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 (heq.trans h0))
  · exact Or.inl (ae_iff.2 ((prob_compl_eq_zero_iff hA).2 (heq.trans h1)))

/-! ### Densities -/

/-- Under a Bernoulli measure, the mass of the configurations whose coordinate `x` lies in `B` is
the mass of `B`. -/
theorem infinitePi_const_real_preimage_eval {A : Type*} [MeasurableSpace A] (p : Measure A)
    [IsProbabilityMeasure p] (x : ℤ) {B : Set A} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℤ => p).real ((fun ε : ℤ → A => ε x) ⁻¹' B) = p.real B := by
  have h0 := map_measureReal_apply (μ := Measure.infinitePi fun _ : ℤ => p)
    (measurable_pi_apply x) hB
  rwa [Measure.infinitePi_map_eval, eq_comm] at h0

/-- `Bern(s)^{⊗ℤ}` has density `s`. -/
theorem infinitePi_bernoulli_real_apply_eq_true (x : ℤ) :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).real {ε | ε x = true} = s := by
  have h := infinitePi_const_real_preimage_eval (Ber(true, false, s)) x
    (MeasurableSet.of_discrete (s := {true}))
  rw [show (fun ε : ℤ → Bool => ε x) ⁻¹' {true} = {ε | ε x = true} by ext; simp] at h
  rw [h]
  simp

/-- The block measure has density `s`. -/
theorem blockBernoulli_real_apply_eq_true (x : ℤ) :
    (blockBernoulli s).real {ε | ε x = true} = s := by
  have hpre : interleavePairs ⁻¹' {ε : ℤ → Bool | ε x = true} =
      (fun p : ℤ → Bool × Bool => p (x / 2)) ⁻¹'
      {q : Bool × Bool | (if Even x then q.1 else q.2) = true} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, interleavePairs]
  rw [blockBernoulli, map_measureReal_apply measurable_interleavePairs
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const), hpre,
    infinitePi_const_real_preimage_eval _ _ MeasurableSet.of_discrete, pairBernoulli]
  by_cases hx : Even x <;> simp only [hx, ite_true, ite_false] <;>
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp)
      (by simp)

/-- `β_s` has density `s`. -/
theorem phaseBlockBernoulli_real_apply_eq_true (x : ℤ) :
    (phaseBlockBernoulli s).real {ε | ε x = true} = s := by
  have hσ : shift (A := Bool) (-1) ⁻¹' {ε | ε x = true} = {ε | ε (-1 + x) = true} := by
    ext ε
    simp
  rw [phaseBlockBernoulli, measureReal_ennreal_smul_apply, measureReal_add_apply,
    map_measureReal_apply (measurable_shift _)
      (measurableSet_eq_fun (measurable_pi_apply x) measurable_const), hσ,
    blockBernoulli_real_apply_eq_true, blockBernoulli_real_apply_eq_true]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

end TauCeti
