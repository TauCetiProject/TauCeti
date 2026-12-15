/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.InformationTheory.Coding.PrefixCode
public import TauCeti.InformationTheory.LabelEntropy
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.InformationTheory.LabelEntropy.Weighted
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Measure.Real

/-!
# Source coding bounds for prefix codes

Let `X : Ω → ι` be a label into a finite type on a probability space and let `α` be a code
alphabet with `D` letters. The expected length of a code `c : ι → List α` for `X` is
`∑ a, μ (X = a) * |c a|`, and the optimal expected length `L*` is the infimum of the expected
lengths of the prefix codes. This file proves the source coding bounds
`H(X) ≤ L* log D ≤ H(X) + log D` and, when every value of `X` has positive probability, the strict
upper bound `L* log D < H(X) + log D`.

## Main definitions

* `TauCeti.expectedLength μ X c`: the expected length `∑ a, μ (X = a) * |c a|` of the code `c`.
* `TauCeti.minExpectedLength μ X α`: the infimum of the expected lengths of the prefix codes for
  `X` over the alphabet `α`. If the set of these expected lengths is empty, the value is the junk
  value `sInf ∅ = 0`. The set is never unbounded below, since each expected length is
  nonnegative, and it is nonempty when `α` has at least two letters (`exists_isPrefixCode`).

## Main statements

* `TauCeti.exists_isPrefixCode`: over an alphabet with at least two letters, each finite type has
  a prefix code. It is a general fact about `IsPrefixCode`; here it makes the set of expected
  lengths of the prefix codes nonempty.
* `TauCeti.exists_isPrefixCode_expectedLength_eq_minExpectedLength`: over an alphabet with at
  least two letters, some prefix code has expected length `L*`.
* `TauCeti.IsPrefixCode.labelEntropy_le_log_mul_expectedLength`: each prefix code `c` satisfies
  `H(X) ≤ log D * expectedLength μ X c`.
* `TauCeti.labelEntropy_le_log_card_mul_minExpectedLength`: `H(X) ≤ log D * L*`.
* `TauCeti.exists_isPrefixCode_log_mul_expectedLength_le`: some prefix code `c` satisfies
  `log D * expectedLength μ X c ≤ H(X) + log D`.
* `TauCeti.log_card_mul_minExpectedLength_le`: `log D * L* ≤ H(X) + log D`.
* `TauCeti.labelEntropy_le_log_mul_minExpectedLength`: the two bounds
  `H(X) ≤ log D * L* ≤ H(X) + log D` together.
* `TauCeti.exists_isPrefixCode_log_mul_expectedLength_lt`: if every value of `X` has positive
  probability, some prefix code `c` satisfies `log D * expectedLength μ X c < H(X) + log D`.
* `TauCeti.log_mul_minExpectedLength_lt`: if every value of `X` has positive probability, then
  `log D * L* < H(X) + log D`.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, prepublication
  version of 16 August 2024; Theorem 10.10, p. 209, states `H(X) ≤ L* log D ≤ H(X) + log D`
  for `D = 2`.
* Robert G. Gallager, *Principles of Digital Communication I*, course notes for MIT 6.450,
  Fall 2006, Chapter 2, Coding for discrete sources, MIT OpenCourseWare; Theorem 2.5.1, p. 28,
  states the strict upper bound for `D = 2`.
-/

public section

open MeasureTheory Real Finset

namespace TauCeti

section Existence

/-- Over an alphabet with at least two letters, each finite type has a prefix code. -/
theorem exists_isPrefixCode (ι α : Type*) [Finite ι] [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ c : ι → List α, IsPrefixCode c := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have := Fintype.ofFinite ι
  have hD : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hα
  have hK : ∑ _ : ι, (1 / (Fintype.card α : ℝ)) ^ Fintype.card ι ≤ 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv,
      div_le_one (pow_pos (Nat.cast_pos.2 (by omega)) _)]
    calc (Fintype.card ι : ℝ) ≤ 2 ^ Fintype.card ι := by
          exact_mod_cast (Fintype.card ι).lt_two_pow_self.le
      _ ≤ (Fintype.card α : ℝ) ^ Fintype.card ι := pow_le_pow_left₀ zero_le_two hD _
  obtain ⟨c, hc, -⟩ := exists_isPrefixCode_length_eq (α := α) (fun _ : ι ↦ Fintype.card ι) hK
  exact ⟨c, hc⟩

end Existence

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
  sInf {L | ∃ c : ι → List α, IsPrefixCode c ∧ expectedLength μ X c = L}

section Basic

variable {ι α : Type*} [Fintype ι]

theorem expectedLength_def (μ : Measure Ω) (X : Ω → ι) (c : ι → List α) :
    expectedLength μ X c = ∑ a, μ.real (X ⁻¹' {a}) * (c a).length :=
  (rfl)

theorem minExpectedLength_def (μ : Measure Ω) (X : Ω → ι) (α : Type*) :
    minExpectedLength μ X α =
      sInf {L | ∃ c : ι → List α, IsPrefixCode c ∧ expectedLength μ X c = L} :=
  (rfl)

/-- The expected length of a code is nonnegative. -/
theorem expectedLength_nonneg (μ : Measure Ω) (X : Ω → ι) (c : ι → List α) :
    0 ≤ expectedLength μ X c :=
  sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)

/-- The optimal expected length is at most the expected length of each prefix code. -/
theorem IsPrefixCode.minExpectedLength_le_expectedLength {c : ι → List α} (hc : IsPrefixCode c)
    (μ : Measure Ω) (X : Ω → ι) : minExpectedLength μ X α ≤ expectedLength μ X c :=
  csInf_le ⟨0, by rintro _ ⟨c', -, rfl⟩; exact expectedLength_nonneg μ X c'⟩ ⟨c, hc, rfl⟩

/-- **The optimal expected length is attained.** Over an alphabet with at least two letters,
some prefix code `c` has `expectedLength μ X c = minExpectedLength μ X α`. -/
theorem exists_isPrefixCode_expectedLength_eq_minExpectedLength [Fintype α] (μ : Measure Ω)
    (X : Ω → ι) (hα : 2 ≤ Fintype.card α) :
    ∃ c : ι → List α, IsPrefixCode c ∧ expectedLength μ X c = minExpectedLength μ X α := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_isPrefixCode ι α hα
  set S := {L | ∃ c : ι → List α, IsPrefixCode c ∧ expectedLength μ X c = L} with hS
  set T := S ∩ Set.Iic (expectedLength μ X c₀)
  -- Only finitely many expected lengths are at most that of `c₀`.
  have hTfin : T.Finite := by
    refine ((Set.Finite.pi fun a ↦ Set.finite_Iic
      ⌊expectedLength μ X c₀ / μ.real (X ⁻¹' {a})⌋₊).image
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
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases ha : μ.real (X ⁻¹' {a}) = 0 <;> simp [ha]
  obtain ⟨⟨c, hc, hcT⟩, hcle⟩ : sInf T ∈ T :=
    Set.Nonempty.csInf_mem ⟨_, ⟨c₀, hc₀, rfl⟩, le_rfl⟩ hTfin
  refine ⟨c, hc, ?_⟩
  have hleast : IsLeast S (expectedLength μ X c) := by
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩
    rw [hcT]
    by_cases h' : expectedLength μ X c' ≤ expectedLength μ X c₀
    · exact csInf_le hTfin.bddBelow ⟨⟨c', hc', rfl⟩, h'⟩
    · exact (Set.mem_Iic.1 hcle).trans (not_le.1 h').le
  rw [minExpectedLength_def, ← hS, hleast.csInf_eq]

/-- The length `⌊-log p / log D⌋₊ + 1` has Kraft weight `(1 / D) ^ (⌊-log p / log D⌋₊ + 1) < p`. -/
private theorem one_div_pow_floor_add_one_lt {p D : ℝ} (hp : 0 < p) (hD : 1 < D) :
    (1 / D) ^ (⌊-Real.log p / Real.log D⌋₊ + 1) < p := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have h1 : -Real.log p / Real.log D < ((⌊-Real.log p / Real.log D⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hlogD] at h1
  calc (1 / D) ^ (⌊-Real.log p / Real.log D⌋₊ + 1)
      = exp (Real.log (1 / D) * ((⌊-Real.log p / Real.log D⌋₊ + 1 : ℕ) : ℝ)) := by
        rw [← rpow_natCast, rpow_def_of_pos (one_div_pos.2 (by linarith))]
    _ < exp (Real.log p) := exp_lt_exp.2 (by rw [one_div, Real.log_inv]; linarith)
    _ = p := exp_log hp

/-- The length `⌊-log p / log D⌋₊ + 1` exceeds `-log p / log D` by at most `1`. -/
private theorem floor_add_one_mul_log_le {p D : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hD : 1 < D) :
    ((⌊-Real.log p / Real.log D⌋₊ + 1 : ℕ) : ℝ) * Real.log D ≤ -Real.log p + Real.log D := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have h0 : 0 ≤ -Real.log p / Real.log D :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos hp.le hp1)) hlogD.le
  have h := mul_le_mul_of_nonneg_right (add_le_add_right (Nat.floor_le h0) 1) hlogD.le
  rw [add_mul, add_mul, div_mul_cancel₀ _ hlogD.ne'] at h
  push_cast
  rw [add_mul]
  linarith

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

end Basic

section Bounds

variable {ι α : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype α]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι}

/-- **The entropy lower bound for a prefix code.** Let `D` be the number of letters of the
alphabet `α`. Each prefix code `c` for a measurable label `X` satisfies
`H(X) ≤ log D * expectedLength μ X c`. -/
theorem IsPrefixCode.labelEntropy_le_log_mul_expectedLength (hX : Measurable X)
    {c : ι → List α} (hc : IsPrefixCode c) :
    labelEntropy μ X ≤ Real.log (Fintype.card α) * expectedLength μ X c := by
  rcases isEmpty_or_nonempty α with hα | hα
  · -- Over an empty alphabet each word is `[]`, so `ι` has at most one element and `H(X) ≤ 0`.
    have : Subsingleton ι := ⟨fun i j ↦ hc.injective (by
      rw [List.eq_nil_iff_forall_not_mem.2 fun x (_ : x ∈ c i) ↦ isEmptyElim x,
        List.eq_nil_iff_forall_not_mem.2 fun x (_ : x ∈ c j) ↦ isEmptyElim x])⟩
    have h := labelEntropy_add_integral_le_log_sum_exp (μ := μ) hX 0
    simp only [Pi.zero_apply, integral_zero, add_zero, exp_zero, sum_const, card_univ,
      nsmul_eq_mul, mul_one] at h
    have hlog := Real.log_nonpos (Nat.cast_nonneg _)
      (Nat.cast_le_one.2 (Fintype.card_le_one_iff_subsingleton.2 this))
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, zero_mul]
    linarith
  have hD : (0 : ℝ) < 1 / Fintype.card α := one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w = fun a ↦ Real.log (1 / Fintype.card α) * (c a).length :=
    ⟨_, rfl⟩
  have h := labelEntropy_add_integral_le_log_sum_exp (μ := μ) hX w
  rw [integral_comp_eq_sum_measureReal_preimage_singleton hX.aemeasurable] at h
  have hexp (a : ι) : exp (w a) = (1 / (Fintype.card α : ℝ)) ^ (c a).length := by
    rw [hw, ← rpow_def_of_pos hD, rpow_natCast]
  have hsum : ∑ a, μ.real (X ⁻¹' {a}) • w a =
      -(Real.log (Fintype.card α) * expectedLength μ X c) := by
    rw [expectedLength_def, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [hw, smul_eq_mul, one_div, Real.log_inv]
    ring
  simp only [hexp, hsum] at h
  have hlog := Real.log_nonpos (sum_nonneg fun a _ ↦ pow_nonneg hD.le _)
    hc.sum_one_div_card_pow_length_le_one
  linarith

/-- **The entropy lower bound for the optimal expected length.** Let `D ≥ 2` be the number of
letters of `α`. For a measurable label `X`, `H(X) ≤ log D * L*`. -/
theorem labelEntropy_le_log_card_mul_minExpectedLength (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable X) (hα : 2 ≤ Fintype.card α) :
    labelEntropy μ X ≤ Real.log (Fintype.card α) * minExpectedLength μ X α := by
  have hlogD : 0 < Real.log (Fintype.card α) := Real.log_pos (Nat.one_lt_cast.2 (by omega))
  obtain ⟨c₀, hc₀⟩ := exists_isPrefixCode ι α hα
  rw [← div_le_iff₀' hlogD, minExpectedLength_def]
  refine le_csInf ⟨_, c₀, hc₀, rfl⟩ fun L ⟨c, hc, hL⟩ ↦ ?_
  rw [← hL, div_le_iff₀' hlogD]
  exact hc.labelEntropy_le_log_mul_expectedLength hX

/-- The Shannon length `⌈-log p / log D⌉₊` has Kraft weight `(1 / D) ^ ⌈-log p / log D⌉₊ ≤ p`. -/
private theorem one_div_pow_ceil_le {p D : ℝ} (hp : 0 < p) (hD : 1 < D) :
    (1 / D) ^ ⌈-Real.log p / Real.log D⌉₊ ≤ p := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have h1 : -Real.log p / Real.log D ≤ ⌈-Real.log p / Real.log D⌉₊ := Nat.le_ceil _
  rw [div_le_iff₀ hlogD] at h1
  calc (1 / D) ^ ⌈-Real.log p / Real.log D⌉₊
      = exp (Real.log (1 / D) * ⌈-Real.log p / Real.log D⌉₊) := by
        rw [← rpow_natCast, rpow_def_of_pos (one_div_pos.2 (by linarith))]
    _ ≤ exp (Real.log p) := exp_le_exp.2 (by rw [one_div, Real.log_inv]; linarith)
    _ = p := exp_log hp

/-- The Shannon length `⌈-log p / log D⌉₊` exceeds `-log p / log D` by less than `1`. -/
private theorem ceil_mul_log_lt {p D : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hD : 1 < D) :
    (⌈-Real.log p / Real.log D⌉₊ : ℝ) * Real.log D < -Real.log p + Real.log D := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have h0 : 0 ≤ -Real.log p / Real.log D :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos hp.le hp1)) hlogD.le
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h0) hlogD
  rwa [add_mul, div_mul_cancel₀ _ hlogD.ne', one_mul] at h

/-- **A prefix code within one letter of the entropy.** Let `D ≥ 2` be the number of letters of
`α`. If every value of the measurable label `X` has positive probability, then some prefix code
`c` satisfies `log D * expectedLength μ X c < H(X) + log D`. -/
theorem exists_isPrefixCode_log_mul_expectedLength_lt (hX : Measurable X)
    (hα : 2 ≤ Fintype.card α) (hpos : ∀ a, 0 < μ.real (X ⁻¹' {a})) :
    ∃ c : ι → List α, IsPrefixCode c ∧
      Real.log (Fintype.card α) * expectedLength μ X c <
        labelEntropy μ X + Real.log (Fintype.card α) := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hD : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.2 (by omega)
  have hlogD : 0 < Real.log (Fintype.card α) := Real.log_pos hD
  obtain ⟨p, hp⟩ : ∃ p : ι → ℝ, p = fun a ↦ μ.real (X ⁻¹' {a}) := ⟨_, rfl⟩
  have hp0 (a : ι) : 0 < p a := by rw [hp]; exact hpos a
  have hp1 : ∑ a, p a = 1 := by
    rw [hp]; exact sum_measureReal_preimage_singleton_eq_one fun a ↦ hX (measurableSet_singleton a)
  have hp_le (a : ι) : p a ≤ 1 :=
    hp1 ▸ single_le_sum (fun b _ ↦ (hp0 b).le) (mem_univ a)
  obtain ⟨c, hc, hlen⟩ := exists_isPrefixCode_length_eq (α := α)
    (fun a ↦ ⌈-Real.log (p a) / Real.log (Fintype.card α)⌉₊)
    ((sum_le_sum fun a _ ↦ one_div_pow_ceil_le (hp0 a) hD).trans hp1.le)
  refine ⟨c, hc, ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa [expectedLength_def, labelEntropy_def] using hlogD
  have hE : Real.log (Fintype.card α) * expectedLength μ X c =
      ∑ a, p a * (⌈-Real.log (p a) / Real.log (Fintype.card α)⌉₊ * Real.log (Fintype.card α)) := by
    simp only [expectedLength_def, hlen, hp, mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  have hH : labelEntropy μ X = ∑ a, -(p a * Real.log (p a)) := by
    simp only [labelEntropy_def, negMulLog, hp, neg_mul]
  rw [hE, hH]
  calc ∑ a, p a * (⌈-Real.log (p a) / Real.log (Fintype.card α)⌉₊ * Real.log (Fintype.card α))
      < ∑ a, p a * (-Real.log (p a) + Real.log (Fintype.card α)) :=
        sum_lt_sum_of_nonempty univ_nonempty fun a _ ↦
          mul_lt_mul_of_pos_left (ceil_mul_log_lt (hp0 a) (hp_le a) hD) (hp0 a)
    _ = ∑ a, -(p a * Real.log (p a)) + Real.log (Fintype.card α) := by
        simp only [mul_add, mul_neg, sum_add_distrib, ← sum_mul, hp1, one_mul]

/-- **A prefix code within one letter of the entropy.** Let `D ≥ 2` be the number of letters of
`α`. For a measurable label `X`, some prefix code `c` satisfies
`log D * expectedLength μ X c ≤ H(X) + log D`. -/
theorem exists_isPrefixCode_log_mul_expectedLength_le (hX : Measurable X)
    (hα : 2 ≤ Fintype.card α) :
    ∃ c : ι → List α, IsPrefixCode c ∧
      Real.log (Fintype.card α) * expectedLength μ X c ≤
        labelEntropy μ X + Real.log (Fintype.card α) := by
  have hD : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.2 (by omega)
  obtain ⟨p, hp⟩ : ∃ p : ι → ℝ, p = fun a ↦ μ.real (X ⁻¹' {a}) := ⟨_, rfl⟩
  have hp0 (a : ι) : 0 ≤ p a := by rw [hp]; exact measureReal_nonneg
  have hp1 : ∑ a, p a = 1 := by
    rw [hp]; exact sum_measureReal_preimage_singleton_eq_one fun a ↦ hX (measurableSet_singleton a)
  have hp_le (a : ι) : p a ≤ 1 := hp1 ▸ single_le_sum (fun b _ ↦ hp0 b) (mem_univ a)
  obtain ⟨c, hc, hlen⟩ := exists_isPrefixCode_length_eq_floor_add_one (α := α) hp0 hp1.le hα
  refine ⟨c, hc, ?_⟩
  have hterm (a : ι) : Real.log (Fintype.card α) * (p a * (c a).length) ≤
      -(p a * Real.log (p a)) + p a * Real.log (Fintype.card α) := by
    by_cases ha : p a = 0
    · simp [ha]
    have hpa := (hp0 a).lt_of_ne' ha
    have h := mul_le_mul_of_nonneg_left (floor_add_one_mul_log_le hpa (hp_le a) hD) hpa.le
    rw [hlen a ha]
    nlinarith [h]
  calc Real.log (Fintype.card α) * expectedLength μ X c
      = ∑ a, Real.log (Fintype.card α) * (p a * (c a).length) := by
        simp only [expectedLength_def, hp, mul_sum]
    _ ≤ ∑ a, (-(p a * Real.log (p a)) + p a * Real.log (Fintype.card α)) :=
        sum_le_sum fun a _ ↦ hterm a
    _ = labelEntropy μ X + Real.log (Fintype.card α) := by
        rw [sum_add_distrib, ← sum_mul, hp1, one_mul, labelEntropy_def]
        simp only [negMulLog, hp, neg_mul]

/-- **The entropy upper bound for the optimal expected length.** Let `D` be the number of
letters of `α`. For a measurable label `X`, `log D * L* ≤ H(X) + log D`. -/
theorem log_card_mul_minExpectedLength_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable X) :
    Real.log (Fintype.card α) * minExpectedLength μ X α ≤
      labelEntropy μ X + Real.log (Fintype.card α) := by
  rcases lt_or_ge (Fintype.card α) 2 with hα | hα
  · -- For `D ≤ 1` the logarithm `log D` is `0`.
    have h01 : Fintype.card α = 0 ∨ Fintype.card α = 1 := by omega
    have hlog : Real.log (Fintype.card α) = 0 := by rcases h01 with h | h <;> simp [h]
    rw [hlog, zero_mul, add_zero]
    exact labelEntropy_nonneg X
  obtain ⟨c, hc, hle⟩ := exists_isPrefixCode_log_mul_expectedLength_le (μ := μ) hX hα
  have hlogD : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg (by exact_mod_cast (by omega))
  exact (mul_le_mul_of_nonneg_left (hc.minExpectedLength_le_expectedLength μ X) hlogD).trans hle

/-- **The source coding bounds.** Let `D ≥ 2` be the number of letters of `α`. For a measurable
label `X`, `H(X) ≤ log D * L*` and `log D * L* ≤ H(X) + log D`. -/
theorem labelEntropy_le_log_mul_minExpectedLength {ι α : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype α] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ι} (hX : Measurable X) (hα : 2 ≤ Fintype.card α) :
    labelEntropy μ X ≤ Real.log (Fintype.card α) * minExpectedLength μ X α ∧
      Real.log (Fintype.card α) * minExpectedLength μ X α ≤
        labelEntropy μ X + Real.log (Fintype.card α) :=
  ⟨labelEntropy_le_log_card_mul_minExpectedLength μ hX hα,
    log_card_mul_minExpectedLength_le μ hX⟩

/-- **The strict source coding bound.** Let `D ≥ 2` be the number of letters of `α`. If every
value of the measurable label `X` has positive probability, then `log D * L* < H(X) + log D`. -/
theorem log_mul_minExpectedLength_lt {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ι} (hX : Measurable X) (hα : 2 ≤ Fintype.card α)
    (hpos : ∀ a, 0 < μ.real (X ⁻¹' {a})) :
    Real.log (Fintype.card α) * minExpectedLength μ X α <
      labelEntropy μ X + Real.log (Fintype.card α) := by
  obtain ⟨c, hc, hlt⟩ := exists_isPrefixCode_log_mul_expectedLength_lt hX hα hpos
  have hlogD : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg (by exact_mod_cast (by omega))
  exact (mul_le_mul_of_nonneg_left (hc.minExpectedLength_le_expectedLength μ X) hlogD).trans_lt hlt

/-- The strict bound for a source with one value: `log 2 * L* < H(X) + log 2`. -/
example :
    Real.log (Fintype.card Bool) * minExpectedLength (Measure.dirac ()) (id : Unit → Unit) Bool <
        labelEntropy (Measure.dirac ()) (id : Unit → Unit) + Real.log (Fintype.card Bool) :=
  log_mul_minExpectedLength_lt _ measurable_id (by simp) fun a ↦ by
    simp [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty a)]

end Bounds

end TauCeti
