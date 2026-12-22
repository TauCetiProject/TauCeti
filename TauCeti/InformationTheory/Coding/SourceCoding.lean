/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.InformationTheory.Coding.PrefixCode
public import TauCeti.InformationTheory.LabelEntropy
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Source coding bounds for prefix codes

Let `X : Ω → ι` be a label into a finite type on a probability space and let `α` be a code
alphabet. The expected length of a code `c : ι → List α` for `X` is `∑ a, μ (X = a) * |c a|`, and
the optimal expected length `L*` is the infimum of the expected lengths of the prefix codes.

The source coding bounds are for a finite alphabet with `D ≥ 2` letters and a measurable label
`X` into a finite type with measurable singletons. In this setting the file proves
`H(X) ≤ L* log D ≤ H(X) + log D` and, when every value of `X` has positive probability, the strict
upper bound `L* log D < H(X) + log D`. Some of the results need less: the two lower bounds hold
for each label, measurable or not, the lower bound for one prefix code and the upper bound for
`L*` hold for each finite alphabet, and the attainment of `L*` holds for each measure, each label
and each alphabet with at least two letters, finite or infinite.

## Main definitions

* `MeasureTheory.Measure.expectedLength μ X c`: the expected length `∑ a, μ (X = a) * |c a|` of
  the code `c`.
* `MeasureTheory.Measure.minExpectedLength μ X α`: the infimum of the expected lengths of the
  prefix codes for `X` over the alphabet `α`. If the set of these expected lengths is empty, the
  value is the junk value `sInf ∅ = 0`. The set is never unbounded below, since each expected
  length is nonnegative, and it is nonempty when `α` has at least two letters
  (`TauCeti.exists_isPrefixCode`).

## Main statements

For each measure and each label:

* `MeasureTheory.Measure.expectedLength_mono`, `MeasureTheory.Measure.expectedLength_congr`:
  comparison of the expected lengths of two codes by their codeword lengths.
* `TauCeti.IsPrefixCode.minExpectedLength_le_expectedLength`,
  `MeasureTheory.Measure.le_minExpectedLength`: `L*` is a lower bound for the expected lengths of
  the prefix codes and, if a prefix code exists, the greatest one.
* `MeasureTheory.Measure.exists_isPrefixCode_expectedLength_eq_minExpectedLength`: over an
  alphabet with at least two letters, some prefix code has expected length `L*`.

For a probability measure and each label:

* `TauCeti.IsPrefixCode.labelEntropy_le_log_mul_expectedLength`: over a finite alphabet, each
  prefix code `c` satisfies `H(X) ≤ log D * μ.expectedLength X c`.
* `MeasureTheory.Measure.labelEntropy_le_log_card_mul_minExpectedLength`: `H(X) ≤ log D * L*` for
  `D ≥ 2`.

For a probability measure and a measurable label into a type with measurable singletons:

* `Measurable.exists_isPrefixCode_log_mul_expectedLength_le`: for `D ≥ 2`, some prefix code `c`
  satisfies `log D * μ.expectedLength X c ≤ H(X) + log D`.
* `MeasureTheory.Measure.log_card_mul_minExpectedLength_le`: `log D * L* ≤ H(X) + log D` for each
  finite alphabet.
* `MeasureTheory.Measure.labelEntropy_le_log_mul_minExpectedLength`: for `D ≥ 2`, the two bounds
  `H(X) ≤ log D * L* ≤ H(X) + log D` together.
* `Measurable.exists_isPrefixCode_log_mul_expectedLength_lt`: for `D ≥ 2`, if every value of `X`
  has positive probability, some prefix code `c` satisfies
  `log D * μ.expectedLength X c < H(X) + log D`.
* `MeasureTheory.Measure.log_mul_minExpectedLength_lt`: for `D ≥ 2`, if every value of `X` has
  positive probability, then `log D * L* < H(X) + log D`.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, prepublication
  version of 16 August 2024; Theorem 10.10, p. 209, states `H(X) ≤ L* log D ≤ H(X) + log D`
  for `D = 2`.
* Robert G. Gallager, *Principles of Digital Communication I*, course notes for MIT 6.450,
  Fall 2006, Chapter 2, Coding for discrete sources, MIT OpenCourseWare; Theorem 2.5.1, p. 28,
  states the strict upper bound for `D = 2`.
-/

public section

open MeasureTheory Real Finset TauCeti

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expected length `∑ a, μ (X = a) * |c a|` of a code `c` for the source `X`. -/
noncomputable def expectedLength {ι α : Type*} [Fintype ι] (μ : Measure Ω) (X : Ω → ι)
    (c : ι → List α) : ℝ :=
  ∑ a, μ.real (X ⁻¹' {a}) * (c a).length

/-- The optimal expected length `L*` of a prefix code over the alphabet `α` for the source `X`:
the infimum of the expected lengths of the prefix codes. It is `sInf ∅ = 0` when there is no
prefix code. -/
noncomputable def minExpectedLength {ι : Type*} [Fintype ι] (μ : Measure Ω) (X : Ω → ι)
    (α : Type*) : ℝ :=
  sInf {L | ∃ c : ι → List α, IsPrefixCode c ∧ μ.expectedLength X c = L}

variable {ι α : Type*} [Fintype ι]

theorem expectedLength_def (μ : Measure Ω) (X : Ω → ι) (c : ι → List α) :
    μ.expectedLength X c = ∑ a, μ.real (X ⁻¹' {a}) * (c a).length :=
  (rfl)

theorem minExpectedLength_def (μ : Measure Ω) (X : Ω → ι) (α : Type*) :
    μ.minExpectedLength X α =
      sInf {L | ∃ c : ι → List α, IsPrefixCode c ∧ μ.expectedLength X c = L} :=
  (rfl)

/-- The expected length of a code is nonnegative. -/
theorem expectedLength_nonneg (μ : Measure Ω) (X : Ω → ι) (c : ι → List α) :
    0 ≤ μ.expectedLength X c :=
  sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)

/-- The optimal expected length is nonnegative. -/
theorem minExpectedLength_nonneg (μ : Measure Ω) (X : Ω → ι) (α : Type*) :
    0 ≤ μ.minExpectedLength X α :=
  Real.sInf_nonneg fun _ ⟨c, _, hc⟩ ↦ hc ▸ expectedLength_nonneg μ X c

/-- A code with codewords that are pointwise at most as long has at most the same expected length.
The two codes can have different alphabets. -/
theorem expectedLength_mono {β : Type*} (μ : Measure Ω) (X : Ω → ι) {c : ι → List α}
    {c' : ι → List β} (h : ∀ a, (c a).length ≤ (c' a).length) :
    μ.expectedLength X c ≤ μ.expectedLength X c' :=
  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.2 (h a)) measureReal_nonneg

/-- Two codes with the same codeword lengths have the same expected length. The two codes can
have different alphabets. -/
theorem expectedLength_congr {β : Type*} (μ : Measure Ω) (X : Ω → ι) {c : ι → List α}
    {c' : ι → List β} (h : ∀ a, (c a).length = (c' a).length) :
    μ.expectedLength X c = μ.expectedLength X c' :=
  Finset.sum_congr rfl fun a _ ↦ by rw [h a]

/-- If a prefix code exists, a lower bound for the expected length of each prefix code is a lower
bound for the optimal expected length. -/
theorem le_minExpectedLength (μ : Measure Ω) (X : Ω → ι) {L : ℝ}
    (hne : ∃ c : ι → List α, IsPrefixCode c)
    (h : ∀ c : ι → List α, IsPrefixCode c → L ≤ μ.expectedLength X c) :
    L ≤ μ.minExpectedLength X α := by
  obtain ⟨c₀, hc₀⟩ := hne
  exact le_csInf ⟨_, c₀, hc₀, rfl⟩ fun _ ⟨c, hc, hL⟩ ↦ hL ▸ h c hc

/-- **The optimal expected length is attained.** Over an alphabet with at least two letters,
some prefix code `c` has `μ.expectedLength X c = μ.minExpectedLength X α`. -/
theorem exists_isPrefixCode_expectedLength_eq_minExpectedLength [Nontrivial α] (μ : Measure Ω)
    (X : Ω → ι) :
    ∃ c : ι → List α, IsPrefixCode c ∧ μ.expectedLength X c = μ.minExpectedLength X α := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_isPrefixCode ι α
  set S := {L | ∃ c : ι → List α, IsPrefixCode c ∧ μ.expectedLength X c = L} with hS
  set T := S ∩ Set.Iic (μ.expectedLength X c₀)
  -- Only finitely many expected lengths are at most that of `c₀`.
  have hTfin : T.Finite := by
    refine ((Set.Finite.pi fun a ↦ Set.finite_Iic
      ⌊μ.expectedLength X c₀ / μ.real (X ⁻¹' {a})⌋₊).image
      fun n : ι → ℕ ↦ ∑ a, μ.real (X ⁻¹' {a}) * n a).subset ?_
    rintro _ ⟨⟨c, -, rfl⟩, hle⟩
    refine ⟨fun a ↦ if μ.real (X ⁻¹' {a}) = 0 then 0 else (c a).length, fun a _ ↦ ?_, ?_⟩
    · by_cases ha : μ.real (X ⁻¹' {a}) = 0
      · simp [ha]
      simp only [ha, ite_false, Set.mem_Iic]
      refine Nat.le_floor ((le_div_iff₀ (measureReal_nonneg.lt_of_ne' ha)).2 ?_)
      refine le_trans ?_ (Set.mem_Iic.1 hle)
      rw [mul_comm, expectedLength_def]
      exact single_le_sum (f := fun b ↦ μ.real (X ⁻¹' {b}) * (c b).length)
        (fun b _ ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)) (mem_univ a)
    · rw [expectedLength_def]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : μ.real (X ⁻¹' {a}) = 0 <;> simp [ha]
  obtain ⟨⟨c, hc, hcT⟩, hcle⟩ : sInf T ∈ T :=
    Set.Nonempty.csInf_mem ⟨_, ⟨c₀, hc₀, rfl⟩, le_rfl⟩ hTfin
  refine ⟨c, hc, ?_⟩
  have hleast : IsLeast S (μ.expectedLength X c) := by
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩
    rw [hcT]
    by_cases h' : μ.expectedLength X c' ≤ μ.expectedLength X c₀
    · exact csInf_le hTfin.bddBelow ⟨⟨c', hc', rfl⟩, h'⟩
    · exact (Set.mem_Iic.1 hcle).trans (not_le.1 h').le
  rw [minExpectedLength_def, ← hS, hleast.csInf_eq]

end MeasureTheory.Measure

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {ι α : Type*} [Fintype ι]

/-- The optimal expected length is at most the expected length of each prefix code. -/
theorem IsPrefixCode.minExpectedLength_le_expectedLength {c : ι → List α} (hc : IsPrefixCode c)
    (μ : Measure Ω) (X : Ω → ι) : μ.minExpectedLength X α ≤ μ.expectedLength X c :=
  csInf_le ⟨0, by rintro _ ⟨c', -, rfl⟩; exact μ.expectedLength_nonneg X c'⟩ ⟨c, hc, rfl⟩

/-- The ratio `-log p / log D` is the logarithm of `p⁻¹` to the base `D`. -/
private theorem neg_log_div_log_eq_logb_inv (p D : ℝ) :
    -Real.log p / Real.log D = Real.logb D p⁻¹ := by
  rw [← Real.log_inv, Real.log_div_log]

/-- The length `⌊-log p / log D⌋₊ + 1` has Kraft weight `(1 / D) ^ (⌊-log p / log D⌋₊ + 1) < p`. -/
private theorem one_div_pow_floor_add_one_lt {p D : ℝ} (hp : 0 < p) (hD : 1 < D) :
    (1 / D) ^ (⌊-Real.log p / Real.log D⌋₊ + 1) < p := by
  rw [neg_log_div_log_eq_logb_inv, one_div, inv_pow,
    inv_lt_comm₀ (pow_pos (zero_lt_one.trans hD) _) hp]
  exact lt_pow_natFloor_logb_add_one hD (inv_pos.2 hp)

/-- The Shannon length `⌈logb D p⁻¹⌉₊` has Kraft weight `(1 / D) ^ ⌈logb D p⁻¹⌉₊ ≤ p`. -/
private theorem one_div_pow_ceil_le {p D : ℝ} (hp : 0 < p) (hD : 1 < D) :
    (1 / D) ^ ⌈Real.logb D p⁻¹⌉₊ ≤ p := by
  rw [one_div, inv_pow, inv_le_comm₀ (pow_pos (zero_lt_one.trans hD) _) hp]
  exact le_pow_natCeil_logb hD (inv_pos.2 hp)

/-- **Shannon-type prefix codes.** Let `D ≥ 2` be the number of letters of `α` and let
`p : ι → ℝ` be nonnegative weights with sum at most `1`. Some prefix code `c` has
`|c a| = ⌊-log (p a) / log D⌋₊ + 1` for each `a` with `p a ≠ 0`. -/
theorem exists_isPrefixCode_length_eq_floor_add_one [Fintype α] {p : ι → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a ≤ 1) (hα : 2 ≤ Fintype.card α) :
    ∃ c : ι → List α, IsPrefixCode c ∧ ∀ a, p a ≠ 0 →
      (c a).length = ⌊-Real.log (p a) / Real.log (Fintype.card α)⌋₊ + 1 := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hD : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.2 (by omega)
  have hD0 : (0 : ℝ) < 1 / Fintype.card α := one_div_pos.2 (by linarith)
  -- The Kraft weights `q a` of the values with `p a ≠ 0` have sum less than `1`.
  let q : ι → ℝ := fun a ↦ if p a = 0 then 0 else
    (1 / (Fintype.card α : ℝ)) ^ (⌊-Real.log (p a) / Real.log (Fintype.card α)⌋₊ + 1)
  have hq1 : ∑ a, q a < 1 := by
    by_cases h : ∀ b, p b = 0
    · simp [q, h]
    obtain ⟨b, hb⟩ := not_forall.1 h
    refine lt_of_lt_of_le (sum_lt_sum (fun a _ ↦ ?_) ⟨b, mem_univ b, ?_⟩) hp1
    · by_cases ha : p a = 0
      · simp [q, ha]
      · simp only [q, ha, ite_false]
        exact (one_div_pow_floor_add_one_lt ((hp0 a).lt_of_ne' ha) hD).le
    · simp only [q, hb, ite_false]
      exact one_div_pow_floor_add_one_lt ((hp0 b).lt_of_ne' hb) hD
  -- The values with `p a = 0` get words of a length `M` that fit in the remaining room.
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.2 hq1) (by positivity : (0 : ℝ) < Fintype.card ι + 1))
    ((div_lt_one (by linarith)).2 hD)
  rw [lt_div_iff₀ (by positivity)] at hM
  have hK : ∑ a, (1 / (Fintype.card α : ℝ)) ^ (if p a = 0 then M else
      ⌊-Real.log (p a) / Real.log (Fintype.card α)⌋₊ + 1) ≤ 1 := by
    have hι : (Fintype.card ι : ℝ) * (1 / Fintype.card α) ^ M ≤
        (1 / Fintype.card α) ^ M * (Fintype.card ι + 1) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hD0.le _)
    calc _ ≤ ∑ a, (q a + (1 / (Fintype.card α : ℝ)) ^ M) := sum_le_sum fun a _ ↦ by
          by_cases ha : p a = 0
          · simp [q, ha]
          · simp only [q, ha, ite_false]
            exact le_add_of_nonneg_right (pow_nonneg hD0.le _)
      _ = ∑ a, q a + Fintype.card ι * (1 / (Fintype.card α : ℝ)) ^ M := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ 1 := by linarith
  obtain ⟨c, hc, hlen⟩ := exists_isPrefixCode_length_eq (α := α) _ hK
  exact ⟨c, hc, fun a ha ↦ by simp only [hlen, ha, ite_false]⟩

/-- **The entropy lower bound for a prefix code.** Let `D` be the number of letters of the finite
alphabet `α`. Each prefix code `c` for a label `X`, measurable or not, satisfies
`H(X) ≤ log D * μ.expectedLength X c`. -/
theorem IsPrefixCode.labelEntropy_le_log_mul_expectedLength [Fintype α] {c : ι → List α}
    (hc : IsPrefixCode c) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ι) :
    labelEntropy μ X ≤ Real.log (Fintype.card α) * μ.expectedLength X c := by
  rcases isEmpty_or_nonempty α with hα | hα
  · -- Over an empty alphabet each word is `[]`, so `X` is constant and `H(X) = 0`.
    have : Subsingleton ι := hc.injective.subsingleton
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    rw [show X = fun _ ↦ X ω from funext fun _ ↦ Subsingleton.elim _ _, labelEntropy_const]
    simp
  have hD : (0 : ℝ) < 1 / Fintype.card α := one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  -- The fibres of `X` cover `Ω`, so their masses have sum at least `1`.
  have hp1 : 1 ≤ ∑ a, μ.real (X ⁻¹' {a}) := by
    have h := measureReal_iUnion_fintype_le (μ := μ) fun a ↦ X ⁻¹' {a}
    rwa [← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ,
      probReal_univ] at h
  have hq1 := hc.sum_one_div_card_pow_length_le_one
  have h := sum_mul_log_div_le (s := univ) (a := fun a ↦ μ.real (X ⁻¹' {a}))
    (b := fun a ↦ (1 / (Fintype.card α : ℝ)) ^ (c a).length)
    (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ pow_pos hD _
  have h0 : 0 ≤ ∑ a, μ.real (X ⁻¹' {a}) *
      Real.log (μ.real (X ⁻¹' {a}) / (1 / (Fintype.card α : ℝ)) ^ (c a).length) := by
    refine le_trans (mul_nonneg (zero_le_one.trans hp1) ?_) h
    rcases (sum_nonneg fun a (_ : a ∈ univ) ↦ (pow_pos hD (c a).length).le).eq_or_lt with hq | hq
    · rw [← hq, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div hq).2 (hq1.trans hp1))
  rw [← sub_nonneg]
  refine h0.trans_eq ?_
  rw [labelEntropy_def, Measure.expectedLength_def, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Real.mul_log_div _ (pow_pos hD _).ne', Real.log_pow, one_div, Real.log_inv,
    negMulLog]
  ring

end TauCeti

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {ι α : Type*} [Fintype ι] [Fintype α]

/-- **The entropy lower bound for the optimal expected length.** Let `D ≥ 2` be the number of
letters of `α`. For a label `X`, measurable or not, `H(X) ≤ log D * L*`. -/
theorem labelEntropy_le_log_card_mul_minExpectedLength (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ι) (hα : 2 ≤ Fintype.card α) :
    labelEntropy μ X ≤ Real.log (Fintype.card α) * μ.minExpectedLength X α := by
  have hlogD : 0 < Real.log (Fintype.card α) := Real.log_pos (Nat.one_lt_cast.2 (by omega))
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hα
  rw [← div_le_iff₀' hlogD]
  refine μ.le_minExpectedLength X (exists_isPrefixCode ι α) fun c hc ↦ ?_
  rw [div_le_iff₀' hlogD]
  exact hc.labelEntropy_le_log_mul_expectedLength μ X

end MeasureTheory.Measure

section Upper

variable {Ω : Type*} [MeasurableSpace Ω] {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype α] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι}

/-- The gap `H(X) + log D - log D * μ.expectedLength X c`, as a sum over the values of `X`. -/
private theorem labelEntropy_add_log_sub_log_mul_expectedLength (hX : Measurable X)
    (c : ι → List α) :
    labelEntropy μ X + Real.log (Fintype.card α) -
        Real.log (Fintype.card α) * μ.expectedLength X c =
      ∑ a, μ.real (X ⁻¹' {a}) * (-Real.log (μ.real (X ⁻¹' {a})) + Real.log (Fintype.card α) -
        (c a).length * Real.log (Fintype.card α)) := by
  have hp1 : ∑ a, μ.real (X ⁻¹' {a}) = 1 :=
    sum_measureReal_preimage_singleton_eq_one fun a ↦ hX (measurableSet_singleton a)
  symm
  calc _ = ∑ a, negMulLog (μ.real (X ⁻¹' {a})) +
        (∑ a, μ.real (X ⁻¹' {a})) * Real.log (Fintype.card α) -
          Real.log (Fintype.card α) * ∑ a, μ.real (X ⁻¹' {a}) * (c a).length := by
        rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ ↦ ?_
        simp only [negMulLog]
        ring
    _ = _ := by rw [hp1, one_mul, labelEntropy_def, Measure.expectedLength_def]

namespace Measurable

/-- **A prefix code within one letter of the entropy.** Let `D ≥ 2` be the number of letters of
`α`. If every value of the measurable label `X` has positive probability, then some prefix code
`c` satisfies `log D * μ.expectedLength X c < H(X) + log D`. -/
theorem exists_isPrefixCode_log_mul_expectedLength_lt (hX : Measurable X)
    (hα : 2 ≤ Fintype.card α) (hpos : ∀ a, 0 < μ.real (X ⁻¹' {a})) :
    ∃ c : ι → List α, IsPrefixCode c ∧
      Real.log (Fintype.card α) * μ.expectedLength X c <
        labelEntropy μ X + Real.log (Fintype.card α) := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hD : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.2 (by omega)
  have hp1 : ∑ a, μ.real (X ⁻¹' {a}) = 1 :=
    sum_measureReal_preimage_singleton_eq_one fun a ↦ hX (measurableSet_singleton a)
  have : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp at hp1
    · exact hι
  obtain ⟨c, hc, hlen⟩ := exists_isPrefixCode_length_eq (α := α)
    (fun a ↦ ⌈Real.logb (Fintype.card α) (μ.real (X ⁻¹' {a}))⁻¹⌉₊)
    ((sum_le_sum fun a _ ↦ one_div_pow_ceil_le (hpos a) hD).trans hp1.le)
  refine ⟨c, hc, sub_pos.1 ?_⟩
  rw [labelEntropy_add_log_sub_log_mul_expectedLength hX]
  refine sum_pos (fun a _ ↦ ?_) univ_nonempty
  have h := natCeil_logb_mul_log_lt hD ((one_le_inv₀ (hpos a)).2 measureReal_le_one)
  rw [Real.log_inv] at h
  rw [hlen a]
  exact mul_pos (hpos a) (sub_pos.2 h)

/-- **A prefix code within one letter of the entropy.** Let `D ≥ 2` be the number of letters of
`α`. For a measurable label `X`, some prefix code `c` satisfies
`log D * μ.expectedLength X c ≤ H(X) + log D`. -/
theorem exists_isPrefixCode_log_mul_expectedLength_le (hX : Measurable X)
    (hα : 2 ≤ Fintype.card α) :
    ∃ c : ι → List α, IsPrefixCode c ∧
      Real.log (Fintype.card α) * μ.expectedLength X c ≤
        labelEntropy μ X + Real.log (Fintype.card α) := by
  have hD : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.2 (by omega)
  have hp1 : ∑ a, μ.real (X ⁻¹' {a}) = 1 :=
    sum_measureReal_preimage_singleton_eq_one fun a ↦ hX (measurableSet_singleton a)
  obtain ⟨c, hc, hlen⟩ := exists_isPrefixCode_length_eq_floor_add_one (α := α)
    (p := fun a ↦ μ.real (X ⁻¹' {a})) (fun _ ↦ measureReal_nonneg) hp1.le hα
  refine ⟨c, hc, sub_nonneg.1 ?_⟩
  rw [labelEntropy_add_log_sub_log_mul_expectedLength hX]
  refine sum_nonneg fun a _ ↦ ?_
  by_cases ha : μ.real (X ⁻¹' {a}) = 0
  · simp [ha]
  have h := natFloor_logb_add_one_mul_log_le hD
    ((one_le_inv₀ (measureReal_nonneg.lt_of_ne' ha)).2 (measureReal_le_one (μ := μ)))
  rw [Real.log_inv] at h
  rw [hlen a ha, neg_log_div_log_eq_logb_inv, Nat.cast_add_one]
  exact mul_nonneg measureReal_nonneg (sub_nonneg.2 h)

end Measurable

namespace MeasureTheory.Measure

/-- **The entropy upper bound for the optimal expected length.** Let `D` be the number of
letters of `α`. For a measurable label `X`, `log D * L* ≤ H(X) + log D`. -/
theorem log_card_mul_minExpectedLength_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable X) :
    Real.log (Fintype.card α) * μ.minExpectedLength X α ≤
      labelEntropy μ X + Real.log (Fintype.card α) := by
  rcases lt_or_ge (Fintype.card α) 2 with hα | hα
  · -- For `D ≤ 1` the logarithm `log D` is `0`.
    have h01 : Fintype.card α = 0 ∨ Fintype.card α = 1 := by omega
    have hlog : Real.log (Fintype.card α) = 0 := by rcases h01 with h | h <;> simp [h]
    rw [hlog, zero_mul, add_zero]
    exact labelEntropy_nonneg X
  obtain ⟨c, hc, hle⟩ := hX.exists_isPrefixCode_log_mul_expectedLength_le (μ := μ) hα
  have hlogD : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg (by exact_mod_cast (by omega))
  exact (mul_le_mul_of_nonneg_left (hc.minExpectedLength_le_expectedLength μ X) hlogD).trans hle

/-- **The source coding bounds.** Let `D ≥ 2` be the number of letters of `α`. For a measurable
label `X`, `H(X) ≤ log D * L*` and `log D * L* ≤ H(X) + log D`. -/
theorem labelEntropy_le_log_mul_minExpectedLength {ι α : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype α] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ι} (hX : Measurable X) (hα : 2 ≤ Fintype.card α) :
    labelEntropy μ X ≤ Real.log (Fintype.card α) * μ.minExpectedLength X α ∧
      Real.log (Fintype.card α) * μ.minExpectedLength X α ≤
        labelEntropy μ X + Real.log (Fintype.card α) :=
  ⟨μ.labelEntropy_le_log_card_mul_minExpectedLength X hα, μ.log_card_mul_minExpectedLength_le hX⟩

/-- **The strict source coding bound.** Let `D ≥ 2` be the number of letters of `α`. If every
value of the measurable label `X` has positive probability, then `log D * L* < H(X) + log D`. -/
theorem log_mul_minExpectedLength_lt {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ι} (hX : Measurable X) (hα : 2 ≤ Fintype.card α)
    (hpos : ∀ a, 0 < μ.real (X ⁻¹' {a})) :
    Real.log (Fintype.card α) * μ.minExpectedLength X α <
      labelEntropy μ X + Real.log (Fintype.card α) := by
  obtain ⟨c, hc, hlt⟩ := hX.exists_isPrefixCode_log_mul_expectedLength_lt hα hpos
  have hlogD : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg (by exact_mod_cast (by omega))
  exact (mul_le_mul_of_nonneg_left (hc.minExpectedLength_le_expectedLength μ X) hlogD).trans_lt hlt

/-- The strict bound for a source with one value: `log 2 * L* < H(X) + log 2`. -/
example :
    Real.log (Fintype.card Bool) * (Measure.dirac ()).minExpectedLength (id : Unit → Unit) Bool <
        labelEntropy (Measure.dirac ()) (id : Unit → Unit) + Real.log (Fintype.card Bool) :=
  log_mul_minExpectedLength_lt _ measurable_id (by simp) fun a ↦ by
    simp [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty a)]

end MeasureTheory.Measure

end Upper
