/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Hamming neighbourhoods of atoms

Let `b n : X → (Fin n → ι)`, `n : ℕ`, be measurable labels by words over a finite alphabet `ι`, for
instance the itineraries of a finite partition under a map. The atom of `b n` containing `x` is the
set of points with the same word as `x`; its Hamming neighbourhood of relative radius `δ` is the set
of points `y` whose word differs from that of `x` in at most `δ * n` places.

`TauCeti.exists_forall_ae_eventually_measure_hammingDist_le` says that passing from atoms to small
Hamming neighbourhoods costs an arbitrarily small exponential rate: for `γ > 0` there is `δ > 0`,
depending only on `γ` and the alphabet, such that for almost every `x`, if the atoms containing `x`
eventually have measure at most `exp (-c n)`, then their Hamming neighbourhoods of relative radius
`δ` eventually have measure at most `exp (-(c - γ) n)`. This is the combinatorial step in the lower
bound of the Brin–Katok local entropy formula. The labels need not come from a map and nothing
is assumed about the measures of the atoms close to that of `x`; almost every point avoids the
neighbourhoods of exceptionally large atoms.

The proof weights the word `w` by `q ^ hammingDist v w` for a small `q > 0`. The total weight of the
words is `(1 + (#ι - 1) * q) ^ n` (`TauCeti.sum_pow_hammingDist`), of small exponential rate, so
Markov's inequality over the words `v` and the Borel–Cantelli lemma bound the weighted sum of the
measures of the atoms, and that sum controls the measure of the neighbourhoods.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generating function of the Hamming distances from a fixed word `v` of length `n`:
`∑ w, q ^ d(v, w) = (1 + (#ι - 1) * q) ^ n`. -/
theorem sum_pow_hammingDist {R κ : Type*} [CommSemiring R] [Fintype κ]
    [DecidableEq κ] (v : κ → ι) (q : R) :
    ∑ w : κ → ι, q ^ hammingDist v w =
      (1 + ((Fintype.card ι - 1 : ℕ) : R) * q) ^ Fintype.card κ := by
  have hw (w : κ → ι) : q ^ hammingDist v w = ∏ i, if v i = w i then 1 else q := by
    rw [hammingDist, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hrow (i : κ) : ∑ j, (if v i = j then 1 else q) =
      1 + ((Fintype.card ι - 1 : ℕ) : R) * q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (v i)), ite_eq_left rfl]
    congr 1
    rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul]
  simp only [hw]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ ↦ Finset.univ)
    fun i j ↦ if v i = j then 1 else q]
  simp only [hrow, Finset.prod_const, Finset.card_univ]

/-- For every `γ > 0` there are `q > 0` with `1 + m * q ≤ exp γ` and a relative radius `δ > 0`
such that `q ^ d` is at least `exp (-γ n)` for `d ≤ δ * n`. -/
private theorem exists_weight_and_radius (m : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ q : ℝ, 0 < q ∧ 1 + m * q ≤ Real.exp γ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ d n : ℕ, (d : ℝ) ≤ δ * n → Real.exp (-(γ * n)) ≤ q ^ d := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  set q := min (1 / 2) (γ / (m + 1))
  have hq0 : 0 < q := lt_min (by norm_num) (div_pos hγ hm)
  have hq1 : q < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlog : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  refine ⟨q, hq0, ?_, γ / -Real.log q, div_pos hγ hlog, fun d n hd ↦ ?_⟩
  · have hmq : m * q ≤ γ := by
      have h1 : (m + 1) * q ≤ γ := by
        rw [mul_comm, ← le_div_iff₀ hm]
        exact min_le_right _ _
      nlinarith
    linarith [Real.add_one_le_exp γ]
  · rw [← Real.exp_log (pow_pos hq0 d), Real.log_pow, Real.exp_le_exp]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog] at hd
    linarith

/-- The total weight `(1 + m * q) ^ n` in `[0, ∞]` is at most `exp (γ n)`. -/
private theorem one_add_mul_pow_le_exp {m : ℕ} {q γ : ℝ} (hq : 0 ≤ q)
    (h : 1 + m * q ≤ Real.exp γ) (n : ℕ) :
    (1 + (m : ℝ≥0∞) * ENNReal.ofReal q) ^ n ≤ ENNReal.ofReal (Real.exp (γ * n)) := by
  have h' : 1 + (m : ℝ≥0∞) * ENNReal.ofReal q ≤ ENNReal.ofReal (Real.exp γ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  refine (pow_le_pow_left h' n).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_comm]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Markov's inequality over the words `v`: the points whose atom has measure at most `A`, but
whose weighted neighbourhood sum exceeds `B`, have measure at most `A * B⁻¹` times the total
weight. -/
private theorem measure_weighted_sum_gt_le {n : ℕ} {b : X → Fin n → ι} (hb : Measurable b)
    (q : ℝ≥0∞) {A B : ℝ≥0∞} (hB0 : B ≠ 0) (hB : B ≠ ∞) :
    μ {x | μ (b ⁻¹' {b x}) ≤ A ∧
        B < ∑ w, q ^ hammingDist (b x) w * μ (b ⁻¹' {w})} ≤
      A * B⁻¹ * (1 + ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * q) ^ n := by
  classical
  let Z : (Fin n → ι) → ℝ≥0∞ := fun v ↦ ∑ w, q ^ hammingDist v w * μ (b ⁻¹' {w})
  let V : Finset (Fin n → ι) := {v | μ (b ⁻¹' {v}) ≤ A ∧ B < Z v}
  have hatom (w : Fin n → ι) : MeasurableSet (b ⁻¹' {w}) := hb (measurableSet_singleton w)
  have hset : {x | μ (b ⁻¹' {b x}) ≤ A ∧ B < Z (b x)} = b ⁻¹' (V : Set (Fin n → ι)) := by
    ext x
    simp [V]
  have htotal : ∑ w, μ (b ⁻¹' {w}) = 1 := by
    rw [sum_measure_preimage_singleton _ fun w _ ↦ hatom w]
    simp
  have hZ : ∑ v, Z v = (1 + ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * q) ^ n := by
    simp only [Z]
    rw [Finset.sum_comm]
    have hcol (w : Fin n → ι) : ∑ v, q ^ hammingDist v w * μ (b ⁻¹' {w}) =
        (1 + ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * q) ^ n * μ (b ⁻¹' {w}) := by
      simp only [← Finset.sum_mul, hammingDist_comm _ w, sum_pow_hammingDist, Fintype.card_fin]
    simp only [hcol, ← Finset.mul_sum, htotal, mul_one]
  change μ {x | μ (b ⁻¹' {b x}) ≤ A ∧ B < Z (b x)} ≤ _
  rw [hset, ← sum_measure_preimage_singleton V fun w _ ↦ hatom w, ← hZ]
  calc ∑ v ∈ V, μ (b ⁻¹' {v}) ≤ ∑ v ∈ V, A * B⁻¹ * Z v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        obtain ⟨hvA, hvB⟩ := (Finset.mem_filter.1 hv).2
        refine hvA.trans ?_
        rw [mul_assoc]
        refine le_mul_of_one_le_right' ?_
        rw [← ENNReal.inv_mul_cancel hB0 hB]
        gcongr
    _ ≤ A * B⁻¹ * ∑ v, Z v := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ V)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
/-- The measure of a Hamming neighbourhood is bounded by the weighted sum of the measures of the
atoms, if the weights are at least `E⁻¹` on the neighbourhood. -/
private theorem measure_hammingDist_le_weighted_sum {n : ℕ} {b : X → Fin n → ι} (q E : ℝ≥0∞)
    {D : ℕ → Prop} (hE : ∀ d, D d → 1 ≤ E * q ^ d) (v : Fin n → ι) :
    μ {y | D (hammingDist v (b y))} ≤ E * ∑ w, q ^ hammingDist v w * μ (b ⁻¹' {w}) := by
  classical
  have hsub : {y | D (hammingDist v (b y))} ⊆
      ⋃ w ∈ (Finset.univ.filter fun w : Fin n → ι ↦ D (hammingDist v w)), b ⁻¹' {w} := by
    intro y hy
    simpa using hy
  refine (measure_mono hsub).trans <| (measure_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun w hw ↦ ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' (hE _ (Finset.mem_filter.1 hw).2)

/-- **Hamming neighbourhoods of atoms.** For a finite alphabet `ι` and `γ > 0` there is `δ > 0`
such that, for every probability space, all measurable labels `b n : X → (Fin n → ι)` and all
`c : ℝ`: for almost every `x`, if the atom of `b n` containing `x` has measure at most
`exp (-c n)` for all large `n`, then the set of points whose word differs from that of `x` in at
most `δ * n` places has measure at most `exp (-(c - γ) n)` for all large `n`. -/
theorem exists_forall_ae_eventually_measure_hammingDist_le (ι : Type*) [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      {b : ∀ n : ℕ, X → Fin n → ι}, (∀ n, Measurable (b n)) → ∀ c : ℝ, ∀ᵐ x ∂μ,
      (∀ᶠ n : ℕ in atTop, μ (b n ⁻¹' {b n x}) ≤ ENNReal.ofReal (Real.exp (-(c * n)))) →
      ∀ᶠ n : ℕ in atTop, μ {y | (hammingDist (b n x) (b n y) : ℝ) ≤ δ * n} ≤
        ENNReal.ofReal (Real.exp (-((c - γ) * n))) := by
  have := Fintype.ofFinite ι
  -- Spend a third of `γ` on the total weight, on the weights and on Borel–Cantelli.
  obtain ⟨q, hq0, hqsum, δ, hδ, hδq⟩ :=
    exists_weight_and_radius (Fintype.card ι - 1) (show 0 < γ / 3 by positivity)
  refine ⟨δ, hδ, fun {X} _ μ _ b hb c ↦ ?_⟩
  let E : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp t)
  have hEadd (s t : ℝ) : E s * E t = E (s + t) := by
    simp only [E]
    rw [← ENNReal.ofReal_mul (Real.exp_pos s).le, Real.exp_add]
  have hE0 (t : ℝ) : E t ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos t)).ne'
  have hEinv (t : ℝ) : (E t)⁻¹ = E (-t) := by
    simp only [E]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos t), Real.exp_neg]
  have hweight (n : ℕ) := one_add_mul_pow_le_exp hq0.le hqsum n
  let S : ℕ → Set X := fun n ↦ {x | μ (b n ⁻¹' {b n x}) ≤ E (-(c * n)) ∧
    E (-((c - 2 * (γ / 3)) * n)) <
      ∑ w, ENNReal.ofReal q ^ hammingDist (b n x) w * μ (b n ⁻¹' {w})}
  have hS (n : ℕ) : μ (S n) ≤ ENNReal.ofReal (Real.exp (-(γ / 3)) ^ n) := by
    refine (measure_weighted_sum_gt_le (hb n) _ (hE0 _) ENNReal.ofReal_ne_top).trans ?_
    refine (mul_le_mul_right (hweight n) _).trans_eq ?_
    rw [hEinv, hEadd, hEadd, ← Real.exp_natCast_mul]
    simp only [E]
    congr 2
    ring
  have hsum : ∑' n, μ (S n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hS)
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx hatom
  filter_upwards [hx, hatom] with n hn hatomn
  have hZ := not_lt.1 fun h ↦ hn ⟨hatomn, h⟩
  refine (measure_hammingDist_le_weighted_sum (D := fun d ↦ (d : ℝ) ≤ δ * n) (ENNReal.ofReal q)
    (E (γ / 3 * n)) (fun d hd ↦ ?_) (b n x)).trans <| (mul_le_mul_right hZ _).trans_eq ?_
  · have h := ENNReal.ofReal_le_ofReal (hδq d n hd)
    rw [ENNReal.ofReal_pow hq0.le] at h
    calc (1 : ℝ≥0∞) = E (γ / 3 * n) * E (-(γ / 3 * n)) := by simp [hEadd, E]
      _ ≤ E (γ / 3 * n) * ENNReal.ofReal q ^ d := mul_le_mul_right h _
  · rw [hEadd]
    simp only [E]
    congr 2
    ring

end TauCeti
