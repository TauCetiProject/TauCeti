/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Order.Interval.Set.Ring
import TauCeti.MeasureTheory.Function.CurveAction.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cell averages on a uniform partition

For the uniform partition of `(a, b)` into `N` cells of length `h = (b - a) / N`, this file
defines the index of the cell containing a point (`MeasureTheory.intervalCellIndex`), the average
of a function over a cell (`MeasureTheory.intervalCellAverage`) and the cellwise average, which is
constant on each cell (`MeasureTheory.intervalStepAverage`).

Functions of the cell index are integrable on bounded intervals. When they take values in a
complete space, their integral is
`∫_a^{a + n h} F (intervalCellIndex a h t) dt = ∑_{k < n} h F (k + 1)` for every step `h`
(`MeasureTheory.intervalIntegrable_comp_intervalCellIndex` and
`MeasureTheory.intervalIntegral_comp_intervalCellIndex`), and dominated convergence applies to
them (`MeasureTheory.tendsto_intervalIntegral_comp_intervalCellIndex`). For `a = 0` these are
the piecewise constant interpolants `t ↦ U ⌈t / h⌉₊` of implicit time discretizations.

The cellwise average is a contraction in `L²(a, b)`
(`MeasureTheory.integral_norm_intervalStepAverage_sq_le`), by Jensen's inequality on each cell,
and, for functions with values in a complete space, it converges to the function in `L²(a, b)` as
`N → ∞` (`MeasureTheory.tendsto_integral_norm_intervalStepAverage_sub_sq`), by density of continuous
functions. This is the `L²` counterpart, by averaging rather than by sampling, of the approximation
by interval step functions `MeasureTheory.intervalStep`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Interval

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The cells of a uniform partition -/

/-- The index of the cell containing `t` in the uniform partition of signed step `h` starting at
`a`. For `h > 0` and `t > a` it is the `k ≥ 1` with `t ∈ (a + (k - 1) h, a + k h]`, for `h < 0` and
`t < a` the `k ≥ 1` with `t ∈ [a + k h, a + (k - 1) h)`. In all other cases it is `0`. -/
def intervalCellIndex (a h t : ℝ) : ℕ := ⌈(t - a) / h⌉₊

/-- The cell index of `t` is `⌈(t - a) / h⌉₊`. -/
theorem intervalCellIndex_def (a h t : ℝ) : intervalCellIndex a h t = ⌈(t - a) / h⌉₊ := (rfl)

theorem intervalCellIndex_eq {a h t : ℝ} {k : ℕ}
    (ht : t ∈ Ioc (a + k * h) (a + (k + 1) * h)) : intervalCellIndex a h t = k + 1 := by
  have hh : 0 < h := by linarith [ht.1.trans_le ht.2]
  rw [intervalCellIndex, Nat.ceil_eq_iff (Nat.succ_ne_zero k), Nat.succ_sub_one, lt_div_iff₀ hh,
    div_le_iff₀ hh]
  push_cast
  constructor <;> linarith [ht.1, ht.2]

theorem measurable_intervalCellIndex (a h : ℝ) : Measurable (intervalCellIndex a h) :=
  ((measurable_id.sub_const a).div_const h).nat_ceil

/-- On `(a, b)`, the index of the cell of the partition into `N` cells lies between `1` and `N`. -/
theorem intervalCellIndex_mem_Icc {a b t : ℝ} (ht : t ∈ Ioo a b) {N : ℕ} (hN : 0 < N) :
    intervalCellIndex a ((b - a) / N) t ∈ Icc 1 N := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 (ht.1.trans ht.2)) (Nat.cast_pos.2 hN)
  have hpos : 0 < (t - a) / ((b - a) / N) := div_pos (sub_pos.2 ht.1) hh
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h ↦ ?_, Nat.ceil_le.2 ?_⟩
  · rw [intervalCellIndex, Nat.ceil_eq_zero] at h
    linarith
  · rw [div_le_iff₀ hh, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]
    linarith [ht.2]

/-- **The cell of a point.** A point `t ∈ (a, b)` lies in a cell `(a + k h, a + (k + 1) h]`,
`k < N`, of the partition into `N` cells of length `h = (b - a) / N`, and its cell index is
`k + 1`. -/
theorem exists_intervalCellIndex_eq {a b t : ℝ} (ht : t ∈ Ioo a b) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, intervalCellIndex a ((b - a) / N) t = k + 1 ∧
      t ∈ Ioc (a + k * ((b - a) / N)) (a + (k + 1) * ((b - a) / N)) := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 (ht.1.trans ht.2)) (Nat.cast_pos.2 hN)
  obtain ⟨h₁, hN'⟩ := intervalCellIndex_mem_Icc ht hN
  obtain ⟨k, hk⟩ : ∃ k, intervalCellIndex a ((b - a) / N) t = k + 1 :=
    ⟨_, (Nat.sub_add_cancel h₁).symm⟩
  have hc := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).1 hk
  rw [lt_div_iff₀ hh, div_le_iff₀ hh] at hc
  push_cast at hc
  exact ⟨k, by omega, hk, by constructor <;> linarith [hc.1, hc.2]⟩

/-- On `(a, b)`, the right node `a + k h` of the cell `k` containing `t`, for the partition into
`N` cells of length `h = (b - a) / N`, lies in `[a, b]`. For `N = 0` it is `a`, as then `h = 0`. -/
theorem add_intervalCellIndex_mul_mem_Icc {a b t : ℝ} (ht : t ∈ Ioo a b) (N : ℕ) :
    a + intervalCellIndex a ((b - a) / N) t * ((b - a) / N) ∈ Icc a b := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using (ht.1.trans ht.2).le
  obtain ⟨k, hk, hidx, -⟩ := exists_intervalCellIndex_eq ht hN
  have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 (ht.1.trans ht.2).le) N.cast_nonneg
  rw [hidx]
  exact Icc_subset_Icc_right (TauCeti.add_natCast_mul_sub_div_natCast_self a b hN).le
    (TauCeti.add_natCast_mul_mem_Icc a hh hk)

/-- On `(a, b)`, a point is within one cell length `h = (b - a) / N` of the right node
`a + k h` of its cell. -/
theorem abs_sub_add_intervalCellIndex_mul_le {a b t : ℝ} (ht : t ∈ Ioo a b) {N : ℕ}
    (hN : 0 < N) :
    |t - (a + intervalCellIndex a ((b - a) / N) t * ((b - a) / N))| ≤ (b - a) / N := by
  obtain ⟨k, -, hidx, hmem⟩ := exists_intervalCellIndex_eq ht hN
  rw [hidx]
  push_cast
  exact abs_le.2 ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩

/-- For `a < b`, `N ≥ 1` and `f` integrable on each cell of the partition of `(a, b)` into `N`
cells, the integral of `f` over `(a, b)` is the sum of its integrals over the cells. -/
theorem integral_Ioo_eq_sum_intervalIntegral_cell [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) {f : ℝ → E}
    (hf : ∀ k < N, IntervalIntegrable f volume (a + k * ((b - a) / N))
      (a + (k + 1) * ((b - a) / N))) :
    ∫ t in Ioo a b, f t = ∑ k ∈ Finset.range N,
      ∫ t in (a + k * ((b - a) / N))..(a + (k + 1) * ((b - a) / N)), f t := by
  rw [TauCeti.intervalIntegral.sum_integral_adjacent_intervals_add_mul hf,
    TauCeti.add_natCast_mul_sub_div_natCast_self a b hN, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le]

/-- Reflecting in `a` exchanges the partitions of steps `h` and `-h` starting at `a`. -/
private theorem intervalCellIndex_neg_add_sub (a h t : ℝ) :
    intervalCellIndex a (-h) (a + a - t) = intervalCellIndex a h t := by
  rw [intervalCellIndex_def, intervalCellIndex_def]
  congr 1
  ring

/-- For a step `h > 0`, a function of the cell index is the constant `F (k + 1)` on the cell
`(a + k h, a + (k + 1) h]`. -/
private theorem ae_comp_intervalCellIndex_eq {α : Type*} (F : ℕ → α) {a h : ℝ} (hh : 0 < h)
    (k : ℕ) :
    ∀ᵐ t ∂volume, t ∈ Ι (a + k * h) (a + (k + 1) * h) →
      F (intervalCellIndex a h t) = F (k + 1) :=
  Eventually.of_forall fun t ht ↦ by
    rw [uIoc_of_le (by nlinarith)] at ht
    rw [intervalCellIndex_eq ht]

private theorem intervalIntegrable_comp_intervalCellIndex_cell (F : ℕ → E) {a h : ℝ}
    (hh : 0 < h) (k : ℕ) :
    IntervalIntegrable (fun t ↦ F (intervalCellIndex a h t)) volume (a + k * h)
      (a + (k + 1) * h) :=
  (intervalIntegrable_const (c := F (k + 1))).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 ((ae_comp_intervalCellIndex_eq F hh k).mono
      fun _ ht ht' ↦ (ht ht').symm))

private theorem intervalIntegrable_comp_intervalCellIndex_of_pos (F : ℕ → E) {a h : ℝ}
    (hh : 0 < h) (n : ℕ) :
    IntervalIntegrable (fun t ↦ F (intervalCellIndex a h t)) volume a (a + n * h) := by
  simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ ↦ a + k * h) (n := n) fun k _ ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using
      intervalIntegrable_comp_intervalCellIndex_cell F (a := a) hh k

private theorem intervalIntegral_comp_intervalCellIndex_of_pos [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → E) {a h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∫ t in a..a + n * h, F (intervalCellIndex a h t) = ∑ k ∈ Finset.range n, h • F (k + 1) := by
  rw [← TauCeti.intervalIntegral.sum_integral_adjacent_intervals_add_mul fun k _ ↦
    intervalIntegrable_comp_intervalCellIndex_cell F hh k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_congr_ae (ae_comp_intervalCellIndex_eq F hh k),
    intervalIntegral.integral_const]
  congr 1
  ring

/-- **Interval integrability of cellwise constant functions.** For every step `h`, the function
`t ↦ F (intervalCellIndex a h t)` is interval integrable between `a` and `a + n h`. -/
theorem intervalIntegrable_comp_intervalCellIndex (F : ℕ → E) (a h : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t ↦ F (intervalCellIndex a h t)) volume a (a + n * h) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · -- For `h < 0`, the reflection `t ↦ 2a - t` turns the cells of step `h` into those of `-h`.
    have h' := (intervalIntegrable_comp_intervalCellIndex_of_pos F (a := a) (neg_pos.2 hh)
      n).comp_sub_left (a + a)
    simp only [intervalCellIndex_neg_add_sub] at h'
    rwa [show a + a - a = a by ring, show a + a - (a + n * -h) = a + n * h by ring] at h'
  · simp
  · exact intervalIntegrable_comp_intervalCellIndex_of_pos F hh n

/-- **Interval integrals of cellwise constant functions.** For `F` with values in a complete space
and every step `h`, the integral of `t ↦ F (intervalCellIndex a h t)` from `a` to `a + n h` is
`∑_{k < n} h F (k + 1)`. The function takes the value `F (k + 1)` on the `k`-th cell, which is
`(a + k h, a + (k + 1) h]` for `h > 0` and `[a + (k + 1) h, a + k h)` for `h < 0`. -/
theorem intervalIntegral_comp_intervalCellIndex [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → E)
    (a h : ℝ) (n : ℕ) :
    ∫ t in a..a + n * h, F (intervalCellIndex a h t) = ∑ k ∈ Finset.range n, h • F (k + 1) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · -- For `h < 0`, the reflection `t ↦ 2a - t` turns the cells of step `h` into those of `-h`.
    have h' := intervalIntegral.integral_comp_sub_left
      (fun t ↦ F (intervalCellIndex a (-h) t)) (a + a) (a := a) (b := a + n * h)
    simp only [intervalCellIndex_neg_add_sub] at h'
    rw [h', show a + a - (a + n * h) = a + n * -h by ring, show a + a - a = a by ring,
      intervalIntegral.integral_symm,
      intervalIntegral_comp_intervalCellIndex_of_pos F (neg_pos.2 hh), ← Finset.sum_neg_distrib]
    simp only [neg_smul, neg_neg]
  · simp
  · exact intervalIntegral_comp_intervalCellIndex_of_pos F hh n

/-- **Integrals of cellwise constant functions.** For the partition of `(a, b)`, `a < b`, into
`N ≥ 1` cells of length `h = (b - a) / N` and `F` with values in a complete space, the integral over
`(a, b)` of `t ↦ F (intervalCellIndex a h t)` is `∑ₖ h F (k + 1)`. -/
theorem integral_Ioo_comp_intervalCellIndex [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ}
    (hab : a < b) {N : ℕ} (hN : 0 < N) (F : ℕ → E) :
    ∫ t in Ioo a b, F (intervalCellIndex a ((b - a) / N) t) =
      ∑ k ∈ Finset.range N, ((b - a) / N) • F (k + 1) := by
  rw [← intervalIntegral_comp_intervalCellIndex F a ((b - a) / N) N,
    TauCeti.add_natCast_mul_sub_div_natCast_self a b hN, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo]

/-- **Dominated convergence for cellwise constant functions.** Let `F` be bounded and continuous,
and let the cellwise constant functions `t ↦ U i (intervalCellIndex a (h i) t)` converge along `l`
to `u t` for almost every `t` between `a` and `b`. Then
`∫_a^b F (U i (intervalCellIndex a (h i) t)) dt → ∫_a^b F (u t) dt`. -/
theorem tendsto_intervalIntegral_comp_intervalCellIndex [NormedSpace ℝ E] {X ι : Type*}
    [TopologicalSpace X] {l : Filter ι} [l.IsCountablyGenerated] {F : X → E} (hFc : Continuous F)
    {B : ℝ} (hFb : ∀ x, ‖F x‖ ≤ B) {a b : ℝ} {h : ι → ℝ} {U : ι → ℕ → X} {u : ℝ → X}
    (hu : ∀ᵐ t ∂volume, t ∈ Ι a b →
      Tendsto (fun i ↦ U i (intervalCellIndex a (h i) t)) l (𝓝 (u t))) :
    Tendsto (fun i ↦ ∫ t in a..b, F (U i (intervalCellIndex a (h i) t))) l
      (𝓝 (∫ t in a..b, F (u t))) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (.of_forall fun i ↦ ((StronglyMeasurable.of_discrete (f := fun k ↦ F (U i k))).comp_measurable
      (measurable_intervalCellIndex a (h i))).aestronglyMeasurable)
    (.of_forall fun _ ↦ ae_of_all _ fun _ _ ↦ hFb _) intervalIntegrable_const
    (hu.mono fun t ht hmem ↦ (hFc.tendsto (u t)).comp (ht hmem))

/-- A cellwise constant function on `(a, b)` is in every `Lᵖ`. -/
theorem memLp_comp_intervalCellIndex {a b : ℝ} (N : ℕ) (F : ℕ → E) (p : ENNReal) :
    MemLp (fun t ↦ F (intervalCellIndex a ((b - a) / N) t)) p (volume.restrict (Ioo a b)) := by
  refine MemLp.of_bound ((StronglyMeasurable.of_discrete (f := F)).comp_measurable
    (measurable_intervalCellIndex _ _)).aestronglyMeasurable
    (∑ k ∈ Finset.range (N + 1), ‖F k‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hle : intervalCellIndex a ((b - a) / N) t ≤ N := by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp [intervalCellIndex]
    · exact (intervalCellIndex_mem_Icc ht hN).2
  exact Finset.single_le_sum (f := fun k ↦ ‖F k‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hle))

/-- An integrable function on `(a, b)` is integrable on each cell of a uniform partition. -/
theorem IntegrableOn.intervalIntegrable_cell {a b : ℝ} {g : ℝ → E}
    (hg : IntegrableOn g (Ioo a b)) (hab : a ≤ b) {N k : ℕ} (hk : k < N) :
    IntervalIntegrable g volume (a + k * ((b - a) / N)) (a + (k + 1) * ((b - a) / N)) := by
  have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 hab) N.cast_nonneg
  have hI : IntegrableOn g (Icc a b) := (integrableOn_Icc_iff_integrableOn_Ioo (μ := volume)).2 hg
  refine (hI.mono_set ?_).intervalIntegrable
  rw [uIcc_of_le (by nlinarith)]
  exact (TauCeti.Icc_add_mul_subset_Icc_add_mul hk).trans
    (Icc_subset_Icc_right
      (TauCeti.add_natCast_mul_sub_div_natCast_self a b (k.zero_le.trans_lt hk)).le)

/-! ### Cell averages -/

section Average

variable [NormedSpace ℝ E]

/-- The average of `g` over the `k`-th cell, `k ≥ 0`, of signed step `h`: `h⁻¹` times the interval
integral of `g` from `a + k h` to `a + (k + 1) h`. For `h ≠ 0` of either sign this is the average
over the interval between these two points, which has length `|h|`. It is `0` when `h = 0`, when `g`
is not integrable on the cell and when `E` is not complete. -/
def intervalCellAverage (g : ℝ → E) (a h : ℝ) (k : ℕ) : E :=
  h⁻¹ • ∫ s in (a + k * h)..(a + (k + 1) * h), g s

/-- The defining formula for the average of `g` over a cell: `h⁻¹` times the interval integral
of `g` from `a + k h` to `a + (k + 1) h`. -/
theorem intervalCellAverage_def (g : ℝ → E) (a h : ℝ) (k : ℕ) :
    intervalCellAverage g a h k = h⁻¹ • ∫ s in (a + k * h)..(a + (k + 1) * h), g s := (rfl)

/-- The average of a constant of a complete space over a cell of nonzero step is that constant. -/
@[simp]
theorem intervalCellAverage_const [CompleteSpace E] {a h : ℝ} (hh : h ≠ 0) (k : ℕ) (c : E) :
    intervalCellAverage (fun _ ↦ c) a h k = c := by
  rw [intervalCellAverage_def, intervalIntegral.integral_const,
    show a + (k + 1) * h - (a + k * h) = h by ring, inv_smul_smul₀ hh]

/-- The cell average of a sum of integrable functions is the sum of their cell averages. -/
theorem intervalCellAverage_add {f g : ℝ → E} {a h : ℝ} {k : ℕ}
    (hf : IntervalIntegrable f volume (a + k * h) (a + (k + 1) * h))
    (hg : IntervalIntegrable g volume (a + k * h) (a + (k + 1) * h)) :
    intervalCellAverage (fun s ↦ f s + g s) a h k =
      intervalCellAverage f a h k + intervalCellAverage g a h k := by
  simp only [intervalCellAverage_def, intervalIntegral.integral_add hf hg, smul_add]

/-- The cell average of a difference of integrable functions is the difference of their cell
averages. -/
theorem intervalCellAverage_sub {f g : ℝ → E} {a h : ℝ} {k : ℕ}
    (hf : IntervalIntegrable f volume (a + k * h) (a + (k + 1) * h))
    (hg : IntervalIntegrable g volume (a + k * h) (a + (k + 1) * h)) :
    intervalCellAverage (fun s ↦ f s - g s) a h k =
      intervalCellAverage f a h k - intervalCellAverage g a h k := by
  simp only [intervalCellAverage_def, intervalIntegral.integral_sub hf hg, smul_sub]

/-- The cell average commutes with scalar multiplication. -/
@[simp]
theorem intervalCellAverage_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (g : ℝ → E) (a h : ℝ) (k : ℕ) :
    intervalCellAverage (fun s ↦ c • g s) a h k = c • intervalCellAverage g a h k := by
  simp only [intervalCellAverage_def, intervalIntegral.integral_smul, smul_comm h⁻¹ c]

/-- The cellwise average of `g` for the signed step `h`: its value at `t` is
`intervalCellAverage g a h k` with `k = intervalCellIndex a h t - 1`, which is the average of `g`
over the cell containing `t` when there is one. For `h > 0` it is constant on each cell
`(a + k h, a + (k + 1) h]`, for `h < 0` on each cell `[a + (k + 1) h, a + k h)`, where `k : ℕ`. -/
def intervalStepAverage (g : ℝ → E) (a h t : ℝ) : E :=
  intervalCellAverage g a h (intervalCellIndex a h t - 1)

/-- The cellwise average of `g` at `t` is `intervalCellAverage g a h k`, the average of `g` between
`a + k h` and `a + (k + 1) h`, with `k = intervalCellIndex a h t - 1`. -/
theorem intervalStepAverage_def (g : ℝ → E) (a h t : ℝ) :
    intervalStepAverage g a h t = intervalCellAverage g a h (intervalCellIndex a h t - 1) := (rfl)

/-- On the cell `(a + k h, a + (k + 1) h]`, the cellwise average is the average over that cell. -/
theorem intervalStepAverage_eq (g : ℝ → E) {a h t : ℝ} {k : ℕ}
    (ht : t ∈ Ioc (a + k * h) (a + (k + 1) * h)) :
    intervalStepAverage g a h t = intervalCellAverage g a h k := by
  rw [intervalStepAverage, intervalCellIndex_eq ht, Nat.add_sub_cancel]

/-- The cellwise average is in every `Lᵖ` on `(a, b)`. -/
theorem memLp_intervalStepAverage {a b : ℝ} (N : ℕ) (g : ℝ → E) (p : ENNReal) :
    MemLp (intervalStepAverage g a ((b - a) / N)) p (volume.restrict (Ioo a b)) :=
  memLp_comp_intervalCellIndex N (fun n ↦ intervalCellAverage g a ((b - a) / N) (n - 1)) p

/-- **Jensen's inequality on a cell.** `h ‖avg_I g‖² ≤ ∫_I ‖g‖²` for a cell `I` of length `h > 0` on
which `‖g‖²` is integrable. No integrability of `g` is needed. -/
theorem mul_norm_intervalCellAverage_sq_le {g : ℝ → E} {a h : ℝ} (hh : 0 < h) {k : ℕ}
    (hg2 : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume (a + k * h) (a + (k + 1) * h)) :
    h * ‖intervalCellAverage g a h k‖ ^ 2 ≤ ∫ s in (a + k * h)..(a + (k + 1) * h), ‖g s‖ ^ 2 := by
  have hpq : a + k * h ≤ a + (k + 1) * h := by nlinarith
  by_cases hg : IntervalIntegrable g volume (a + k * h) (a + (k + 1) * h)
  swap
  · simpa [intervalCellAverage, intervalIntegral.integral_undef hg] using
      intervalIntegral.integral_nonneg_of_forall hpq fun s ↦ sq_nonneg ‖g s‖
  have hvol : volume.real (Ioc (a + k * h) (a + (k + 1) * h)) = h := by
    rw [Real.volume_real_Ioc_of_le hpq]
    ring
  have hJ := TauCeti.measureReal_mul_sq_norm_setAverage_le measure_Ioc_lt_top.ne
    ((memLp_two_iff_integrable_sq_norm hg.1.aestronglyMeasurable).2 hg2.1)
  rwa [setAverage_eq, hvol, ← intervalIntegral.integral_of_le hpq,
    ← intervalIntegral.integral_of_le hpq, ← intervalCellAverage_def] at hJ

/-- The cellwise average is a contraction in `L²(a, b)`. For `N = 0` it is `0`. Only `‖g‖ ^ 2` has
to be integrable; `g` need not be measurable. -/
theorem integral_norm_intervalStepAverage_sq_le {a b : ℝ} (N : ℕ) {g : ℝ → E}
    (hg : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Ioo a b)) :
    ∫ t in Ioo a b, ‖intervalStepAverage g a ((b - a) / N) t‖ ^ 2 ≤ ∫ t in Ioo a b, ‖g t‖ ^ 2 := by
  have hnn : 0 ≤ ∫ t in Ioo a b, ‖g t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [intervalStepAverage, intervalCellAverage]
  rcases le_or_gt b a with hab | hab
  · simp [Ioo_eq_empty hab.not_gt]
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  rw [integral_Ioo_eq_sum_intervalIntegral_cell hab hN fun k hk ↦
    hg.intervalIntegrable_cell hab.le hk]
  simp only [intervalStepAverage]
  rw [integral_Ioo_comp_intervalCellIndex hab hN
    (fun n ↦ ‖intervalCellAverage g a ((b - a) / N) (n - 1)‖ ^ 2)]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  simpa using mul_norm_intervalCellAverage_sq_le hh
    (hg.intervalIntegrable_cell hab.le (Finset.mem_range.1 hk))

/-- `∑_{j < k} h ‖avg_j g‖² ≤ ∫ ‖g‖²` for the cells `j < k ≤ N` of the partition into `N` cells
of length `h`, when `‖g‖²` is integrable on `(a, b)`. -/
theorem sum_mul_norm_intervalCellAverage_sq_le {a b : ℝ} {N : ℕ}
    {g : ℝ → E} (hg : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Ioo a b)) {k : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range k, (b - a) / N * ‖intervalCellAverage g a ((b - a) / N) j‖ ^ 2 ≤
      ∫ t in Ioo a b, ‖g t‖ ^ 2 := by
  have hnn : 0 ≤ ∫ t in Ioo a b, ‖g t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rcases le_or_gt b a with hab | hab
  · exact (Finset.sum_nonpos fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hab) N.cast_nonneg) (sq_nonneg _)).trans hnn
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [Nat.le_zero.1 hk]
  have hsum := integral_Ioo_comp_intervalCellIndex hab hN
    (fun n ↦ ‖intervalCellAverage g a ((b - a) / N) (n - 1)‖ ^ 2)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at hsum
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun _ _ _ ↦ by positivity).trans ?_
  rw [← hsum]
  exact integral_norm_intervalStepAverage_sq_le N hg

/-- On `(a, b)`, the cellwise average of `g - φ` is the difference of the cellwise averages. -/
theorem intervalStepAverage_sub {a b t : ℝ} (ht : t ∈ Ioo a b) (N : ℕ)
    {g φ : ℝ → E} (hg : IntegrableOn g (Ioo a b)) (hφ : IntegrableOn φ (Ioo a b)) :
    intervalStepAverage (fun s ↦ g s - φ s) a ((b - a) / N) t =
      intervalStepAverage g a ((b - a) / N) t - intervalStepAverage φ a ((b - a) / N) t := by
  have hab := (ht.1.trans ht.2).le
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [intervalStepAverage, intervalCellAverage]
  obtain ⟨k, hk, hidx, -⟩ := exists_intervalCellIndex_eq ht hN
  simp only [intervalStepAverage_def, hidx, Nat.add_sub_cancel]
  exact intervalCellAverage_sub (hg.intervalIntegrable_cell hab hk)
    (hφ.intervalIntegrable_cell hab hk)

/-- If `φ` varies by at most `η` over distances at most `h` on `[a, b]`, its cellwise average on
cells of length `h` is within `η` of `φ` on `(a, b)`. -/
private theorem norm_intervalStepAverage_sub_le [CompleteSpace E] {φ : ℝ → E} (hφ : Continuous φ)
    {a b t η : ℝ} (ht : t ∈ Ioo a b) {N : ℕ} (hN : 0 < N)
    (hη : ∀ s ∈ Icc a b, |s - t| ≤ (b - a) / N → ‖φ s - φ t‖ ≤ η) :
    ‖intervalStepAverage φ a ((b - a) / N) t - φ t‖ ≤ η := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 (ht.1.trans ht.2)) (Nat.cast_pos.2 hN)
  obtain ⟨k, hk, -, hmem⟩ := exists_intervalCellIndex_eq ht hN
  have hsub := (TauCeti.Icc_add_mul_subset_Icc_add_mul (a := a) (h := (b - a) / N) hk).trans
    (Icc_subset_Icc_right (TauCeti.add_natCast_mul_sub_div_natCast_self a b hN).le)
  rw [intervalStepAverage_eq φ hmem]
  set h := (b - a) / N
  set p := a + k * h
  set q := a + (k + 1) * h
  have hpq : p ≤ q := hmem.1.le.trans hmem.2
  have hlen : q - p = h := by simp only [p, q]; ring
  have hbound : ‖∫ s in p..q, (φ s - φ t)‖ ≤ η * h := by
    rw [← hlen, ← abs_of_nonneg (sub_nonneg.2 hpq)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le hpq] at hs
    refine hη s (hsub (Ioc_subset_Icc_self hs)) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [hs.1, hs.2, hmem.1, hmem.2]
  have heq : intervalCellAverage φ a h k - φ t = h⁻¹ • ∫ s in p..q, (φ s - φ t) := by
    conv_lhs => rw [← intervalCellAverage_const (a := a) hh.ne' k (φ t)]
    rw [← intervalCellAverage_sub (hφ.intervalIntegrable _ _) intervalIntegrable_const,
      intervalCellAverage_def]
  rw [heq, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  calc h⁻¹ * ‖∫ s in p..q, (φ s - φ t)‖ ≤ h⁻¹ * (η * h) := by gcongr
    _ = η := by field_simp

/-- The `L²` estimate behind `tendsto_integral_norm_intervalStepAverage_sub_sq`, for a continuous
approximation `φ` of `g` that varies by less than `η` over distances less than `δ`. -/
private theorem integral_norm_intervalStepAverage_sub_sq_le [CompleteSpace E] {a b : ℝ}
    (hab : a < b) {N : ℕ} (hN : 0 < N)
    {g φ : ℝ → E} (hg : MemLp g 2 (volume.restrict (Ioo a b))) (hφc : Continuous φ)
    (hφL : MemLp φ 2 (volume.restrict (Ioo a b))) {η δ : ℝ}
    (hδφ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ → dist (φ x) (φ y) < η)
    (hhδ : (b - a) / N < δ) :
    ∫ t in Ioo a b, ‖intervalStepAverage g a ((b - a) / N) t - g t‖ ^ 2 ≤
      3 * ((∫ t in Ioo a b, ‖g t - φ t‖ ^ 2) + η ^ 2 * (b - a) +
        ∫ t in Ioo a b, ‖g t - φ t‖ ^ 2) := by
  set h := (b - a) / N with hh_def
  set μ := volume.restrict (Ioo a b)
  have hstep (f : ℝ → E) : MemLp (intervalStepAverage f a h) 2 μ :=
    memLp_intervalStepAverage N f 2
  have hgφ : MemLp (fun t ↦ g t - φ t) 2 μ := hg.sub hφL
  have hle := integral_norm_sq_le_three_mul (μ := μ)
    (f := fun t ↦ intervalStepAverage g a h t - g t)
    (hstep fun s ↦ g s - φ s) ((hstep φ).sub hφL) (hφL.sub hg) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [intervalStepAverage_sub ht N (hg.integrable one_le_two) (hφL.integrable one_le_two),
        ← hh_def]
      simp only [Pi.sub_apply]
      abel
  refine hle.trans (mul_le_mul_of_nonneg_left (add_le_add_three
    (integral_norm_intervalStepAverage_sq_le N hgφ.norm.integrable_sq) ?_ (le_of_eq ?_))
    (by norm_num))
  · have hpt : ∀ t ∈ Ioo a b, ‖intervalStepAverage φ a h t - φ t‖ ^ 2 ≤ η ^ 2 := fun t ht ↦ by
      refine pow_le_pow_left₀ (norm_nonneg _) (norm_intervalStepAverage_sub_le hφc ht hN
        fun s hs hst ↦ ?_) 2
      rw [← dist_eq_norm]
      exact (hδφ s hs t (Ioo_subset_Icc_self ht)
        (by rw [Real.dist_eq]; exact hst.trans_lt hhδ)).le
    calc ∫ t in Ioo a b, ‖intervalStepAverage φ a h t - φ t‖ ^ 2 ≤ ∫ _ in Ioo a b, η ^ 2 :=
          setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm
            ((hstep φ).sub hφL).aestronglyMeasurable).1 ((hstep φ).sub hφL))
            (integrableOn_const (by simp)) measurableSet_Ioo hpt
      _ = η ^ 2 * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), mul_comm]
  · exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply, norm_sub_rev])

/-- **Cellwise averages converge in `L²`.** For `a < b` and `g ∈ L²(a, b)` with values in a complete
space, the averages of `g` over the cells of the uniform partition into `N` cells converge to `g` in
`L²(a, b)` as `N → ∞`. -/
theorem tendsto_integral_norm_intervalStepAverage_sub_sq [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {g : ℝ → E} (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    Tendsto (fun N : ℕ ↦ ∫ t in Ioo a b, ‖intervalStepAverage g a ((b - a) / N) t - g t‖ ^ 2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Approximate `g` by a continuous `φ` in `L²(a, b)`.
  have hg' : MemLp ((Ioo a b).indicator g) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hg
  obtain ⟨φ, -, hφε, hφc, hφL⟩ :=
    hg'.exists_hasCompactSupport_integral_rpow_sub_le two_pos (show 0 < ε / 12 by positivity)
  rw [ENNReal.ofReal_ofNat] at hφL hg'
  have hφL' : MemLp φ 2 (volume.restrict (Ioo a b)) := hφL.restrict _
  have hφε' : ∫ x, ‖(Ioo a b).indicator g x - φ x‖ ^ 2 ≤ ε / 12 := by
    simpa only [Real.rpow_two] using hφε
  have hgφ2 : ∫ t in Ioo a b, ‖g t - φ t‖ ^ 2 ≤ ε / 12 :=
    calc ∫ t in Ioo a b, ‖g t - φ t‖ ^ 2
        = ∫ t in Ioo a b, ‖(Ioo a b).indicator g t - φ t‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [indicator_of_mem ht]
      _ ≤ ∫ t, ‖(Ioo a b).indicator g t - φ t‖ ^ 2 :=
          setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm
            (hg'.sub hφL).aestronglyMeasurable).1 (hg'.sub hφL))
            (Eventually.of_forall fun _ ↦ by positivity)
      _ ≤ ε / 12 := hφε'
  -- Uniform continuity of `φ` on `[a, b]`.
  set η := Real.sqrt (ε / (12 * (b - a)))
  have hη : 0 < η := Real.sqrt_pos.2 (div_pos hε (by linarith))
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφc.continuousOn) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
  have hN0 : 0 < N := by omega
  have hhδ : (b - a) / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hN0)]
    rw [div_lt_iff₀ hδ] at hN₀
    have : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    nlinarith
  have hηε : η ^ 2 * (b - a) = ε / 12 := by
    rw [Real.sq_sqrt (div_nonneg hε.le (by linarith))]
    field_simp
  have hnn : 0 ≤ ∫ t in Ioo a b, ‖intervalStepAverage g a ((b - a) / N) t - g t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have := integral_norm_intervalStepAverage_sub_sq_le hab hN0 hg hφc hφL' hδφ hhδ
  linarith

end Average

end MeasureTheory
