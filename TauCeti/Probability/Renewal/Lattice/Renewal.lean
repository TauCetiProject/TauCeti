/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Probability.Renewal.Lattice.Basic
public import TauCeti.Probability.Renewal.Measure
public import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.MeasureTheory.Measure.Multiples
import TauCeti.Probability.Renewal.Lattice.Gap

/-!
# Lattice renewal measures and their increments

Convolution and convolution powers preserve concentration on the nonnegative multiples of a
fixed positive span. Consequently the renewal measure of a lattice law is concentrated on the
same lattice. The span need not be maximal, and no moment assumption is needed.

For span `a`, the interval `(n * a, (n + 1) * a]` contains only one possible renewal location.
Its renewal mass is the atom at `(n + 1) * a`, and the renewal function increases by exactly
that mass. This identifies the interval increments in the lattice renewal theorem with the
single-location masses represented by the renewal countdown chain.

A measure on `ℕ` and its image under `k ↦ k a` have the same renewal masses, at `n` and at `n a`.
This transfers explicit renewal masses of laws on `ℕ` to lattice laws on `ℝ≥0`; `a = 1` is the
image under the cast. Conversely, dividing a lattice law by its span gives a law on `ℕ` with the
same renewal masses.

The additive identity is stated in extended nonnegative reals, without a finiteness assumption.
The real subtraction identity requires local finiteness of the renewal measure. It therefore
applies to every probability interarrival law with mass at zero less than one. The renewal
function counts genuine arrivals after gaps of length zero, including the mass of `μ ∗ U` at
zero, but excludes the initial unit mass of `U` at zero. This zero-time arrival mass occurs in
both values and cancels in each difference, including the step from zero to `a`.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI, the lattice renewal equation.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory.Measure

variable {μ ν : Measure ℝ≥0} {a : ℝ≥0}

/-- Convolving two measures with the same lattice span preserves that span. -/
theorem IsLatticeSpan.conv (hμ : μ.IsLatticeSpan a) (hν : ν.IsLatticeSpan a) :
    (μ ∗ ν).IsLatticeSpan a := by
  refine ⟨hμ.pos, ae_mem_conv_of_ae_mem (countable_range _).measurableSet ?_
    hμ.ae_mem_range hν.ae_mem_range⟩
  rintro z ⟨x, ⟨m, rfl⟩, y, ⟨n, rfl⟩, rfl⟩
  exact ⟨m + n, by simp [Nat.cast_add, add_mul]⟩

/-- Every convolution power of a lattice measure has the same span, including the zeroth
power, the point mass at zero. -/
theorem IsLatticeSpan.convolutionPower (hμ : μ.IsLatticeSpan a) (n : ℕ) :
    (μ.convolutionPower n).IsLatticeSpan a := by
  refine ⟨hμ.pos, ae_mem_convolutionPower_of_ae_mem (countable_range _).measurableSet
    ⟨0, by simp⟩ ?_ hμ.ae_mem_range n⟩
  rintro z ⟨x, ⟨m, rfl⟩, y, ⟨k, rfl⟩, rfl⟩
  exact ⟨m + k, by simp [Nat.cast_add, add_mul]⟩

/-- The renewal measure of a lattice measure is concentrated on the same lattice. This does
not require probability normalization or local finiteness. -/
theorem IsLatticeSpan.renewalMeasure (hμ : μ.IsLatticeSpan a) :
    μ.renewalMeasure.IsLatticeSpan a := by
  refine ⟨hμ.pos, ?_⟩
  rw [renewalMeasure_def, ae_sum_iff]
  exact fun n ↦ (hμ.convolutionPower n).ae_mem_range

/-- The renewal measure of the image of a measure on `ℕ` under `k ↦ k a` is the image of its
renewal measure. -/
theorem renewalMeasure_map_natCast_mul (ν : Measure ℕ) (a : ℝ≥0) :
    (ν.map fun k : ℕ ↦ (k : ℝ≥0) * a).renewalMeasure =
      ν.renewalMeasure.map fun k : ℕ ↦ (k : ℝ≥0) * a := by
  have hf : ⇑(multiplesHom ℝ≥0 a) = fun k : ℕ ↦ (k : ℝ≥0) * a := by
    ext k
    simp [nsmul_eq_mul]
  rw [← hf, map_renewalMeasure ν _ (measurable_of_countable _)]

/-- The image of a measure on `ℕ` under `k ↦ k a`, for `a > 0`, has at `n a` the renewal mass of
the measure at `n`. -/
theorem renewalMeasure_map_natCast_mul_singleton (ν : Measure ℕ) (ha : 0 < a) (n : ℕ) :
    (ν.map fun k : ℕ ↦ (k : ℝ≥0) * a).renewalMeasure {(n : ℝ≥0) * a} = ν.renewalMeasure {n} := by
  have h : ν.renewalMeasure.map (fun k : ℕ ↦ k • a) {n • a} = ν.renewalMeasure {n} :=
    map_multiplesHom_apply_singleton_nsmul ν.renewalMeasure (measurableSet_singleton _)
      fun m hm ↦ by simpa [ha.ne'] using hm
  simpa only [renewalMeasure_map_natCast_mul, nsmul_eq_mul] using h

/-- Dividing a lattice law by its span transports each lattice renewal atom to the
corresponding integer renewal atom. -/
theorem IsLatticeSpan.renewalMeasure_apply_mul
    (ha : μ.IsLatticeSpan a) (n : ℕ) :
    μ.renewalMeasure {(n : ℝ≥0) * a} =
      (μ.map (fun x ↦ ⌊x / a⌋₊)).renewalMeasure {n} := by
  rw [← renewalMeasure_map_natCast_mul_singleton _ ha.pos, ha.map_mul_map_floor_div]

/-- The image of a measure on `ℕ` under `k ↦ k a`, for `a > 0`, gives `[0, x]` the renewal mass of
the integers up to `⌊x / a⌋₊`. -/
theorem renewalMeasure_map_natCast_mul_Iic (ν : Measure ℕ) (ha : 0 < a) (x : ℝ≥0) :
    (ν.map fun k : ℕ ↦ (k : ℝ≥0) * a).renewalMeasure (Iic x) =
      ν.renewalMeasure (Iic ⌊x / a⌋₊) := by
  rw [renewalMeasure_map_natCast_mul, map_apply (measurable_of_countable _) measurableSet_Iic]
  congr 1
  ext k
  simp [Nat.le_floor_iff, le_div_iff₀ ha]

/-- Between successive lattice times, the renewal function is constant. -/
theorem IsLatticeSpan.renewalFunction_eq_of_mem_Ico (hμ : μ.IsLatticeSpan a)
    {t : ℝ≥0} {n : ℕ} (ht : t ∈ Ico ((n : ℝ≥0) * a) ((n + 1 : ℕ) * a)) :
    μ.renewalFunction t = μ.renewalFunction ((n : ℝ≥0) * a) := by
  simp only [renewalFunction_def]
  exact (hμ.conv hμ.renewalMeasure).measure_Iic_eq_of_mem_Ico ht

/-- The renewal function increases from `n * a` to `(n + 1) * a` by the renewal mass of the
latter location. This additive form remains valid for infinite renewal masses. -/
theorem IsLatticeSpan.renewalFunction_succ_mul [SFinite μ] (hμ : μ.IsLatticeSpan a) (n : ℕ) :
    μ.renewalFunction ((n + 1 : ℕ) * a) =
      μ.renewalFunction ((n : ℝ≥0) * a) + μ.renewalMeasure {((n + 1 : ℕ) : ℝ≥0) * a} := by
  have hle : (n : ℝ≥0) * a ≤ ((n + 1 : ℕ) : ℝ≥0) * a := by
    gcongr
    exact_mod_cast n.le_succ
  have hpos : 0 < ((n + 1 : ℕ) : ℝ≥0) * a := mul_pos (by positivity) hμ.pos
  have hatom : μ.renewalMeasure {((n + 1 : ℕ) : ℝ≥0) * a} =
      (μ ∗ μ.renewalMeasure) {((n + 1 : ℕ) : ℝ≥0) * a} := by
    conv_lhs => rw [renewalMeasure_eq_dirac_add_conv, _root_.add_apply]
    rw [dirac_apply, indicator_of_notMem (by simpa using hpos.ne'), zero_add]
  rw [renewalFunction_def, ← Iic_union_Ioc_eq_Iic hle,
    measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    (hμ.conv hμ.renewalMeasure).measure_Ioc_mul_eq_measure_singleton, hatom, renewalFunction_def]

/-- For a locally finite lattice renewal measure, a real renewal-function increment equals
its singleton mass. Genuine zero-increment arrivals are included in both renewal-function
values and cancel in their difference. -/
theorem IsLatticeSpan.toReal_renewalFunction_succ_mul_sub [SFinite μ]
    [IsLocallyFiniteMeasure μ.renewalMeasure] (hμ : μ.IsLatticeSpan a) (n : ℕ) :
    (μ.renewalFunction ((n + 1 : ℕ) * a)).toReal -
        (μ.renewalFunction ((n : ℝ≥0) * a)).toReal =
      μ.renewalMeasure.real {((n + 1 : ℕ) : ℝ≥0) * a} := by
  have hfin : μ.renewalFunction ((n : ℝ≥0) * a) ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (measure_Iic_lt_top (μ := μ.renewalMeasure) (a := (n : ℝ≥0) * a)).ne ?_
    rw [renewalMeasure_Iic]
    exact le_add_self
  rw [hμ.renewalFunction_succ_mul, ENNReal.toReal_add hfin measure_singleton_lt_top.ne,
    measureReal_def]
  ring

end MeasureTheory.Measure
