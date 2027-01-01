/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.MeasureTheory.Measure.Multiples

/-!
# Lattice laws on the half-line and their maximal span

A measure `μ` on `ℝ≥0` is *lattice with span `a`* if `a > 0` and `μ` is concentrated on the
lattice `a ℕ = {0, a, 2a, …}`. No translation is allowed: the lattice always contains `0`. This is
the dichotomy of renewal theory. Blackwell's renewal theorem has a lattice form, stated along the
multiples of a span, and a nonlattice form, stated for intervals of every length, and the
excess-life limit splits the same way.

The lattice form is stated along the multiples of the *maximal* span. Dividing the increments by
a span gives an integer-valued law, and its positive support has gcd one exactly when the span is
maximal; this is the aperiodicity behind the lattice renewal theorem. This file shows that the
maximal span exists and identifies it arithmetically. Let `μ` be lattice with span `a`, and
suppose that `μ` is not concentrated at `0`. Let `d` be the gcd of the positive integers `n` with
`μ {n * a} > 0`. Then `d * a` is the greatest span of `μ`, and the spans of `μ` are exactly the
numbers `(d * a) / k` for positive integers `k`. In particular, a span `a` is maximal exactly when
the multiples of `a` carrying mass have gcd one. A greatest span is unique
(`IsGreatest.unique`). A measure concentrated at `0`, such as `δ₀`, has every positive number as a
span, and therefore no greatest one; conversely, a measure all of whose positive numbers are spans
is concentrated at `0`.

At the other end of the dichotomy, a lattice measure lives on the countable set `a ℕ`, so it is
mutually singular with every measure without atoms. In particular a law with a nonzero absolutely
continuous part, such as an exponential law, is nonlattice, whatever atoms it may also have.

## Main definitions

* `MeasureTheory.Measure.IsLatticeSpan μ a`: `a > 0` and `μ` is concentrated on `a ℕ`.
* `MeasureTheory.Measure.IsLattice μ`: `μ` has some span.

## Main statements

* `MeasureTheory.Measure.IsLatticeSpan.measure_Ioc_mul_eq_measure_singleton`: an interval between
  consecutive lattice points carries only its right endpoint.
* `MeasureTheory.Measure.IsLatticeSpan.measure_preimage_Ioc_sub_eq`: for a real `x`, the window
  `(x - a, x]` carries only the lattice point `a ⌊x / a⌋`.
* `MeasureTheory.Measure.IsLatticeSpan.measure_Iic_eq_of_mem_Ico`: cumulative mass is constant
  between consecutive lattice points.
* `MeasureTheory.Measure.IsLattice.isLatticeSpan_iff`: for a lattice measure, `b` is a span
  exactly when `b > 0` and every atom of `μ` is a multiple of `b`.
* `MeasureTheory.Measure.IsLatticeSpan.isGreatest_setGcd_mul`: if `a` is a span and
  `μ {0}ᶜ ≠ 0`, then `d * a` is the greatest span, where `d` is the gcd of the positive `n` with
  `μ {n * a} > 0`.
* `MeasureTheory.Measure.isGreatest_setOf_isLatticeSpan_iff`: a span is greatest exactly when
  this gcd is one.
* `MeasureTheory.Measure.setOf_isLatticeSpan_eq_Ioi_iff`: every positive number is a span exactly
  when the measure is concentrated at `0`; `MeasureTheory.Measure.isLatticeSpan_dirac_zero_iff` is
  the case of `δ₀`.
* `MeasureTheory.Measure.IsLattice.exists_isGreatest`: a lattice measure not concentrated at `0`
  has a greatest span; `MeasureTheory.Measure.IsLattice.exists_isGreatest_of_measure_zero_lt_one`
  is the form for a probability measure `F` with `F {0} < 1`.
* `MeasureTheory.Measure.isLatticeSpan_iff_exists_nat_mul_eq`: the spans are the quotients of
  the greatest span by positive integers.
* `MeasureTheory.Measure.IsLatticeSpan.isGreatest_of_measure_singleton_pos`: a span carrying
  positive mass is the greatest span. For instance, `c` is the greatest span of `δ_c`.
* `MeasureTheory.Measure.isLatticeSpan_map_natCast_mul`: the image of a measure on `ℕ` under
  `k ↦ k a` has span `a`, and `MeasureTheory.Measure.isGreatest_setOf_isLatticeSpan_map_natCast_mul`
  says that this is the greatest span when the measure charges `1`.
* `MeasureTheory.Measure.IsLattice.mutuallySingular`: a lattice measure is mutually singular with
  every measure without atoms.
* `MeasureTheory.Measure.not_isLattice_of_withDensity_rnDeriv_ne_zero`: a measure whose Lebesgue
  decomposition against an atomless measure has a nonzero absolutely continuous part is
  nonlattice.
* `MeasureTheory.Measure.not_isLattice`: a nonzero measure without atoms is nonlattice.
* `MeasureTheory.Measure.dense_addSubgroupClosure_support_map_coe_iff`: `μ` is nonlattice exactly
  when the additive subgroup of `ℝ` generated by its support is dense.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd
  edition, Wiley, 1971, §V.2 and Chapter XI.
-/

public section

open Set Filter
open scoped NNReal ENNReal ProbabilityTheory

namespace MeasureTheory.Measure

variable {μ : Measure ℝ≥0} {a b : ℝ≥0}

/-- A measure `μ` on `ℝ≥0` is lattice with span `a` if `a > 0` and `μ` is concentrated on the
multiples `{0, a, 2a, …}` of `a`. -/
structure IsLatticeSpan (μ : Measure ℝ≥0) (a : ℝ≥0) : Prop where
  /-- A span is positive. -/
  pos : 0 < a
  /-- Almost every point is a natural multiple of the span. -/
  ae_mem_range : ∀ᵐ x ∂μ, x ∈ range fun n : ℕ ↦ (n : ℝ≥0) * a

/-- A measure on `ℝ≥0` is lattice if it is concentrated on `a ℕ` for some `a > 0`. A measure that
is not lattice is called nonlattice. -/
def IsLattice (μ : Measure ℝ≥0) : Prop := ∃ a, μ.IsLatticeSpan a

/-- Unbundled form of `MeasureTheory.Measure.IsLatticeSpan`. -/
theorem isLatticeSpan_iff :
    μ.IsLatticeSpan a ↔ 0 < a ∧ ∀ᵐ x ∂μ, x ∈ range fun n : ℕ ↦ (n : ℝ≥0) * a :=
  ⟨fun h ↦ ⟨h.pos, h.ae_mem_range⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A measure is lattice exactly when it has a span. -/
theorem isLattice_iff : μ.IsLattice ↔ ∃ a, μ.IsLatticeSpan a := Iff.rfl

theorem IsLatticeSpan.isLattice (h : μ.IsLatticeSpan a) : μ.IsLattice := ⟨a, h⟩

/-- A measure concentrated at `0` has every positive number as a span. -/
theorem isLatticeSpan_of_measure_compl_singleton_zero_eq_zero (h0 : μ {0}ᶜ = 0) (ha : 0 < a) :
    μ.IsLatticeSpan a := by
  refine ⟨ha, ?_⟩
  filter_upwards [mem_ae_iff.2 h0] with x hx
  exact ⟨0, by simp [mem_singleton_iff.1 hx]⟩

/-- Every positive number is a span of the point mass `δ₀`. In particular `δ₀` is lattice. -/
@[simp]
theorem isLatticeSpan_dirac_zero_iff : (dirac (0 : ℝ≥0)).IsLatticeSpan a ↔ 0 < a :=
  ⟨IsLatticeSpan.pos, isLatticeSpan_of_measure_compl_singleton_zero_eq_zero (by simp)⟩

/-- The point mass `δ₀` is lattice. -/
@[simp]
theorem isLattice_dirac_zero : (dirac (0 : ℝ≥0)).IsLattice :=
  ⟨1, isLatticeSpan_dirac_zero_iff.2 one_pos⟩

/-- A nonlattice probability measure has mass strictly below one at zero. -/
theorem measure_singleton_zero_lt_one_of_not_isLattice [IsProbabilityMeasure μ]
    (hNL : ¬ μ.IsLattice) : μ {0} < 1 :=
  lt_of_le_of_ne prob_le_one fun h ↦ hNL <| (isLatticeSpan_of_measure_compl_singleton_zero_eq_zero
    ((prob_compl_eq_zero_iff (measurableSet_singleton 0)).2 h) one_pos).isLattice

/-- An absolutely continuous measure retains every lattice span of the dominating measure. -/
theorem IsLatticeSpan.of_absolutelyContinuous (h : μ.IsLatticeSpan a) {ν : Measure ℝ≥0}
    (hν : ν ≪ μ) : ν.IsLatticeSpan a :=
  ⟨h.pos, hν.ae_le h.ae_mem_range⟩

/-- The image of a measure on `ℕ` under `k ↦ k a`, for `a > 0`, has span `a`. -/
theorem isLatticeSpan_map_natCast_mul (ν : Measure ℕ) (ha : 0 < a) :
    (ν.map fun k : ℕ ↦ (k : ℝ≥0) * a).IsLatticeSpan a :=
  ⟨ha, ae_map_mem_range (countable_range _).measurableSet (measurable_of_countable _).aemeasurable⟩

/-- Conditioning on any event preserves a lattice span, including for null events. -/
theorem IsLatticeSpan.cond (h : μ.IsLatticeSpan a) (s : Set ℝ≥0) :
    μ[|s].IsLatticeSpan a :=
  h.of_absolutelyContinuous ProbabilityTheory.cond_absolutelyContinuous

/-- The span condition as a null set: `μ` gives no mass to the complement of `a ℕ`. -/
theorem IsLatticeSpan.measure_compl_range (h : μ.IsLatticeSpan a) :
    μ (range fun n : ℕ ↦ (n : ℝ≥0) * a)ᶜ = 0 :=
  mem_ae_iff.1 h.ae_mem_range

/-- For a measure with span `a`, the window `(x - a, x]` contains exactly one point of `aℤ`, namely
`a ⌊x / a⌋`, and carries only that point. -/
theorem IsLatticeSpan.measure_preimage_Ioc_sub_eq (h : μ.IsLatticeSpan a) (x : ℝ) :
    μ ((↑) ⁻¹' Ioc (x - a) x) = μ ((↑) ⁻¹' {(a * ⌊x / a⌋ : ℝ)}) := by
  have hpos : (0 : ℝ) < a := NNReal.coe_pos.2 h.pos
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [h.ae_mem_range] with p ⟨k, hk⟩
  have hp : (p : ℝ) = a * (k : ℤ) := by rw [← hk]; push_cast; ring
  rw [mem_preimage, mem_preimage, mem_singleton_iff, hp, TauCeti.mul_intCast_mem_Ioc_sub_iff hpos,
    mul_right_inj' hpos.ne', Int.cast_inj]

/-- An interval between consecutive lattice points carries only its right endpoint.
The left endpoint is excluded, even when the measure has an atom there. -/
theorem IsLatticeSpan.measure_Ioc_mul_eq_measure_singleton (h : μ.IsLatticeSpan a) (n : ℕ) :
    μ (Ioc ((n : ℝ≥0) * a) ((n + 1 : ℕ) * a)) = μ {((n + 1 : ℕ) : ℝ≥0) * a} := by
  have ha : (a : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 h.pos.ne'
  convert h.measure_preimage_Ioc_sub_eq (((n + 1 : ℕ) : ℝ) * a) using 2
  · ext x
    rw [mem_preimage, mem_Ioc, mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
    push_cast
    ring_nf
  · ext x
    rw [mem_preimage, mul_div_cancel_right₀ _ ha, Int.floor_natCast, mem_singleton_iff,
      mem_singleton_iff, ← NNReal.coe_inj]
    push_cast
    ring_nf

/-- The cumulative mass of a lattice measure is constant between consecutive lattice points. -/
theorem IsLatticeSpan.measure_Iic_eq_of_mem_Ico (h : μ.IsLatticeSpan a) {t : ℝ≥0} {n : ℕ}
    (ht : t ∈ Ico ((n : ℝ≥0) * a) ((n + 1 : ℕ) * a)) :
    μ (Iic t) = μ (Iic ((n : ℝ≥0) * a)) := by
  apply measure_congr
  filter_upwards [h.ae_mem_range] with x hx
  obtain ⟨k, rfl⟩ := hx
  simp only [mem_Iic]
  constructor
  · intro hk
    have hkn : k < n + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ h.pos).1 (hk.trans_lt ht.2)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ n)) zero_le
  · exact fun hk ↦ hk.trans ht.1

/-- Every atom of a measure with span `a` is a multiple of `a`. -/
theorem IsLatticeSpan.exists_nat_mul_eq_of_measure_singleton_ne_zero (h : μ.IsLatticeSpan a)
    {x : ℝ≥0} (hx : μ {x} ≠ 0) : ∃ n : ℕ, (n : ℝ≥0) * a = x := by
  by_contra hcon
  exact hx <| measure_mono_null (singleton_subset_iff.2 hcon) h.measure_compl_range

/-- For a lattice measure, `b` is a span exactly when `b > 0` and every atom is a multiple of
`b`. -/
theorem IsLattice.isLatticeSpan_iff (hμ : μ.IsLattice) :
    μ.IsLatticeSpan b ↔ 0 < b ∧ ∀ x, μ {x} ≠ 0 → ∃ n : ℕ, (n : ℝ≥0) * b = x := by
  refine ⟨fun h ↦ ⟨h.pos, fun x hx ↦ h.exists_nat_mul_eq_of_measure_singleton_ne_zero hx⟩, ?_⟩
  rintro ⟨hb, hatom⟩
  obtain ⟨a, ha⟩ := hμ
  -- Almost surely no point `n * a` outside `b ℕ` is hit: each such point is a null atom.
  have hnull : ∀ᵐ x ∂μ, ∀ n : ℕ, x = (n : ℝ≥0) * a → x ∈ range fun m : ℕ ↦ (m : ℝ≥0) * b := by
    refine ae_all_iff.2 fun n ↦ ?_
    by_cases hn : μ {(n : ℝ≥0) * a} = 0
    · exact ae_iff.2 <| measure_mono_null (fun x hx ↦ (not_imp.1 hx).1) hn
    · exact Eventually.of_forall fun x hx ↦ hx ▸ hatom _ hn
  refine ⟨hb, ?_⟩
  filter_upwards [ha.ae_mem_range, hnull] with x ⟨n, hn⟩ h
  exact h n hn.symm

/-- If `μ` has span `a` and is not concentrated at `0`, some positive multiple of `a` is an atom
of `μ`. -/
theorem IsLatticeSpan.exists_measure_singleton_pos (h : μ.IsLatticeSpan a) (h0 : μ {0}ᶜ ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ 0 < μ {(n : ℝ≥0) * a} := by
  by_contra! hcon
  refine h0 ?_
  have hnull : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → x ≠ (n : ℝ≥0) * a :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun hn ↦
      ae_iff.2 <| measure_mono_null (fun x hx ↦ not_not.1 hx) (nonpos_iff_eq_zero.1 (hcon n hn))
  filter_upwards [h.ae_mem_range, hnull] with x ⟨n, hn⟩ hx
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using hn.symm
  · exact (hx n hpos hn.symm).elim

/-- If `b` is a span of `μ`, then `d * a` is an integer multiple of `b` for every `a`, where `d`
is the gcd of the positive `n` with `μ {n * a} > 0`. The proof writes `d` as an integer
combination of such `n` (Bézout), each of which has `n * a ∈ b ℕ`. -/
private theorem IsLatticeSpan.setGcd_mul_mem_zmultiples (hb : μ.IsLatticeSpan b) (a : ℝ≥0) :
    ((Nat.setGcd {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}} : ℝ≥0) * a : ℝ) ∈
      AddSubgroup.zmultiples (b : ℝ) := by
  set s := {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}}
  have hd : ((Nat.setGcd s : ℕ) : ℤ) ∈ Ideal.span (((↑) : ℕ → ℤ) '' s) := by
    rw [← Nat.span_singleton_setGcd]
    exact Ideal.mem_span_singleton_self _
  suffices ∀ z ∈ Ideal.span (((↑) : ℕ → ℤ) '' s),
      (z : ℝ) * a ∈ AddSubgroup.zmultiples (b : ℝ) by
    simpa using this _ hd
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, hn, rfl⟩ := hz
    obtain ⟨m, hm⟩ := hb.exists_nat_mul_eq_of_measure_singleton_ne_zero hn.2.ne'
    refine ⟨m, ?_⟩
    simpa using congrArg ((↑) : ℝ≥0 → ℝ) hm
  | zero => simp
  | add z w _ _ hz hw => simpa [add_mul] using add_mem hz hw
  | smul c z _ hz => simpa [mul_assoc] using AddSubgroup.zsmul_mem _ hz c

/-- If `μ` has span `a` and is not concentrated at `0`, the gcd of the positive `n` with
`μ {n * a} > 0` is positive. -/
private theorem IsLatticeSpan.setGcd_pos (ha : μ.IsLatticeSpan a) (h0 : μ {0}ᶜ ≠ 0) :
    0 < Nat.setGcd {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}} := by
  obtain ⟨n, hn, hμn⟩ := ha.exists_measure_singleton_pos h0
  exact Nat.pos_of_dvd_of_pos (Nat.setGcd_dvd_of_mem ⟨hn, hμn⟩) hn

/-- If `a` and `b` are spans of a measure not concentrated at `0`, then `d * a = k * b` for a
positive integer `k`, where `d` is the gcd of the positive `n` with `μ {n * a} > 0`. -/
private theorem IsLatticeSpan.exists_nat_mul_eq_setGcd_mul (hb : μ.IsLatticeSpan b)
    (ha : μ.IsLatticeSpan a) (h0 : μ {0}ᶜ ≠ 0) :
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ≥0) * b = Nat.setGcd {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}} * a := by
  obtain ⟨k, hk⟩ := hb.setGcd_mul_mem_zmultiples a
  have hda : (0 : ℝ) < (Nat.setGcd {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}} : ℝ≥0) * a := by
    exact_mod_cast mul_pos (Nat.cast_pos.2 (ha.setGcd_pos h0)) ha.pos
  have hk' : (k : ℝ) * b = (Nat.setGcd {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}} : ℝ≥0) * a := by
    simpa using hk
  have hkpos : (0 : ℝ) < k :=
    pos_of_mul_pos_left (hk' ▸ hda) (NNReal.coe_nonneg b)
  lift k to ℕ using by exact_mod_cast hkpos.le
  refine ⟨k, by exact_mod_cast hkpos, ?_⟩
  rw [← NNReal.coe_inj]
  push_cast at hk' ⊢
  exact hk'

/-- **Maximal span.** If `a` is a span of `μ` and `μ` is not concentrated at `0`, then `d * a` is
the greatest span of `μ`, where `d` is the gcd of the positive integers `n` with
`μ {n * a} > 0`. -/
theorem IsLatticeSpan.isGreatest_setGcd_mul (ha : μ.IsLatticeSpan a) (h0 : μ {0}ᶜ ≠ 0) :
    IsGreatest {b | μ.IsLatticeSpan b}
      (Nat.setGcd {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}} * a) := by
  set s := {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}}
  have hda : 0 < (Nat.setGcd s : ℝ≥0) * a :=
    mul_pos (Nat.cast_pos.2 (ha.setGcd_pos h0)) ha.pos
  refine ⟨(ha.isLattice.isLatticeSpan_iff).2 ⟨hda, fun x hx ↦ ?_⟩, fun b hb ↦ ?_⟩
  · -- Every atom `n * a` has `d ∣ n`, so it is a multiple of `d * a`.
    obtain ⟨n, rfl⟩ := ha.exists_nat_mul_eq_of_measure_singleton_ne_zero hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp⟩
    · obtain ⟨k, rfl⟩ := Nat.setGcd_dvd_of_mem (s := s) ⟨hn, pos_iff_ne_zero.2 hx⟩
      exact ⟨k, by push_cast; ring⟩
  · -- Conversely `d * a = k * b` for a positive integer `k`.
    obtain ⟨k, hk, hkb⟩ := hb.exists_nat_mul_eq_setGcd_mul ha h0
    exact hkb ▸ le_mul_of_one_le_left (by simp) (Nat.one_le_cast.2 hk)

/-- A lattice measure that is not concentrated at `0` has a greatest span. It is unique by
`IsGreatest.unique`. -/
theorem IsLattice.exists_isGreatest (hμ : μ.IsLattice) (h0 : μ {0}ᶜ ≠ 0) :
    ∃ a, IsGreatest {b | μ.IsLatticeSpan b} a :=
  let ⟨_, ha⟩ := hμ
  ⟨_, ha.isGreatest_setGcd_mul h0⟩

/-- A lattice probability law `F` with `F {0} < 1` has a greatest span. -/
theorem IsLattice.exists_isGreatest_of_measure_zero_lt_one [IsProbabilityMeasure μ]
    (hμ : μ.IsLattice) (h0 : μ {0} < 1) : ∃ a, IsGreatest {b | μ.IsLatticeSpan b} a :=
  hμ.exists_isGreatest <| by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
    exact (tsub_pos_of_lt h0).ne'

/-- A measure with a greatest span is not concentrated at `0`: if it were, `2 * g` would be a
span exceeding every span `g`. -/
theorem measure_compl_singleton_zero_ne_zero_of_isGreatest_isLatticeSpan {g : ℝ≥0}
    (hg : IsGreatest {b | μ.IsLatticeSpan b} g) : μ {0}ᶜ ≠ 0 := fun h0 ↦
  (hg.2 (isLatticeSpan_of_measure_compl_singleton_zero_eq_zero h0
    (mul_pos two_pos hg.1.pos))).not_gt (lt_two_mul_self hg.1.pos)

/-- Every positive number is a span of `μ` exactly when `μ` is concentrated at `0`. Otherwise
`μ` either is nonlattice or has a greatest span `g`, and then `2 * g` is not a span. -/
theorem setOf_isLatticeSpan_eq_Ioi_iff : {b | μ.IsLatticeSpan b} = Ioi 0 ↔ μ {0}ᶜ = 0 := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ Set.ext fun b ↦
    ⟨IsLatticeSpan.pos, isLatticeSpan_of_measure_compl_singleton_zero_eq_zero h0⟩⟩
  have hspan : ∀ b : ℝ≥0, 0 < b → μ.IsLatticeSpan b := fun b hb ↦ h.ge (mem_Ioi.2 hb)
  by_contra h0
  obtain ⟨g, hg⟩ := (hspan 1 one_pos).isLattice.exists_isGreatest h0
  exact (hg.2 (hspan _ (mul_pos two_pos hg.1.pos))).not_gt (lt_two_mul_self hg.1.pos)

/-- A probability measure with a greatest lattice span has mass strictly below one at `0`. -/
theorem measure_singleton_zero_lt_one_of_isGreatest_isLatticeSpan [IsProbabilityMeasure μ]
    {g : ℝ≥0} (hg : IsGreatest {b | μ.IsLatticeSpan b} g) : μ {0} < 1 := by
  apply tsub_pos_iff_lt.mp
  rw [← prob_compl_eq_one_sub (measurableSet_singleton 0)]
  exact pos_iff_ne_zero.mpr
    (measure_compl_singleton_zero_ne_zero_of_isGreatest_isLatticeSpan hg)

/-- A span `a` is the greatest span exactly when the positive `n` with `μ {n * a} > 0` have gcd
one. -/
theorem isGreatest_setOf_isLatticeSpan_iff :
    IsGreatest {b | μ.IsLatticeSpan b} a ↔
      μ.IsLatticeSpan a ∧ Nat.setGcd {n : ℕ | 0 < n ∧ 0 < μ {(n : ℝ≥0) * a}} = 1 := by
  constructor
  · intro h
    have heq := (h.1.isGreatest_setGcd_mul
      (measure_compl_singleton_zero_ne_zero_of_isGreatest_isLatticeSpan h)).unique h
    exact ⟨h.1, by exact_mod_cast (mul_eq_right₀ h.1.pos.ne').1 heq⟩
  · rintro ⟨ha, hd⟩
    -- A gcd of one forces an atom at a positive multiple of `a`.
    obtain ⟨n, ⟨hn, hμn⟩, -⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero (hd ▸ one_ne_zero)
    have h0 : μ {0}ᶜ ≠ 0 := (hμn.trans_le <| measure_mono <| singleton_subset_iff.2 <|
      mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') ha.pos.ne').ne'
    simpa [hd] using ha.isGreatest_setGcd_mul h0

/-- A span at which `μ` has an atom is the greatest span. -/
theorem IsLatticeSpan.isGreatest_of_measure_singleton_pos (ha : μ.IsLatticeSpan a)
    (hμa : 0 < μ {a}) : IsGreatest {b | μ.IsLatticeSpan b} a :=
  isGreatest_setOf_isLatticeSpan_iff.2
    ⟨ha, Nat.dvd_one.1 <| Nat.setGcd_dvd_of_mem ⟨one_pos, by simpa using hμa⟩⟩

/-- If a measure on `ℕ` charges `1`, then for `a > 0` the greatest span of its image under
`k ↦ k a` is `a`. -/
theorem isGreatest_setOf_isLatticeSpan_map_natCast_mul {ν : Measure ℕ} (hν : 0 < ν {1})
    (ha : 0 < a) : IsGreatest {b | (ν.map fun k : ℕ ↦ (k : ℝ≥0) * a).IsLatticeSpan b} a := by
  refine (isLatticeSpan_map_natCast_mul ν ha).isGreatest_of_measure_singleton_pos ?_
  have h : ν.map (fun k : ℕ ↦ k • a) {1 • a} = ν {1} :=
    map_multiplesHom_apply_singleton_nsmul ν (measurableSet_singleton _)
      fun m hm ↦ by simpa [ha.ne'] using hm
  simp only [nsmul_eq_mul, Nat.cast_one, one_mul] at h
  rwa [h]

/-- If `g` is the greatest span of `μ`, the spans of `μ` are exactly the numbers `b` with
`g = k * b` for a positive integer `k`. -/
theorem isLatticeSpan_iff_exists_nat_mul_eq {g : ℝ≥0}
    (hg : IsGreatest {b | μ.IsLatticeSpan b} g) :
    μ.IsLatticeSpan b ↔ ∃ k : ℕ, 0 < k ∧ (k : ℝ≥0) * b = g := by
  have h0 := measure_compl_singleton_zero_ne_zero_of_isGreatest_isLatticeSpan hg
  constructor
  · intro hb
    obtain ⟨k, hk, hkb⟩ := hb.exists_nat_mul_eq_setGcd_mul hg.1 h0
    exact ⟨k, hk, hkb.trans ((hg.1.isGreatest_setGcd_mul h0).unique hg)⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨pos_of_mul_pos_right hg.1.pos (by positivity), ?_⟩
    filter_upwards [hg.1.ae_mem_range] with x ⟨n, hn⟩
    exact ⟨n * k, by rw [← hn]; push_cast; ring⟩

/-- `δ_c` has span `c` for `c > 0`. -/
theorem isLatticeSpan_dirac {c : ℝ≥0} (hc : 0 < c) : (dirac c).IsLatticeSpan c :=
  ⟨hc, by simpa [ae_dirac_eq] using ⟨1, by simp⟩⟩

/-- The deterministic law `δ_c` with `c > 0` has greatest span `c`. -/
theorem isGreatest_setOf_isLatticeSpan_dirac {c : ℝ≥0} (hc : 0 < c) :
    IsGreatest {b | (dirac c).IsLatticeSpan b} c :=
  (isLatticeSpan_dirac hc).isGreatest_of_measure_singleton_pos (by simp)

/-- A measure with span `a` is mutually singular with every measure without atoms: it is carried
by the countable set `a ℕ`, to which such a measure gives no mass. -/
theorem IsLatticeSpan.mutuallySingular (h : μ.IsLatticeSpan a) (ν : Measure ℝ≥0)
    [NullSingletonClass ν] : μ ⟂ₘ ν :=
  ⟨(range fun n : ℕ ↦ (n : ℝ≥0) * a)ᶜ, (countable_range _).measurableSet.compl,
    h.measure_compl_range, by simpa using (countable_range _).measure_zero ν⟩

/-- A lattice measure is mutually singular with every measure without atoms, for instance with
Lebesgue measure `TauCeti.nnvolume`. -/
theorem IsLattice.mutuallySingular (h : μ.IsLattice) (ν : Measure ℝ≥0) [NullSingletonClass ν] :
    μ ⟂ₘ ν :=
  let ⟨_, ha⟩ := h
  ha.mutuallySingular ν

/-- **A law with a nonzero absolutely continuous part is nonlattice.** If the Lebesgue
decomposition of `μ` against a measure `ν` without atoms, for instance Lebesgue measure
`TauCeti.nnvolume`, has a nonzero absolutely continuous part `ν.withDensity (μ.rnDeriv ν)`, then
`μ` is nonlattice. Atoms of `μ` are allowed. Without a Lebesgue decomposition `μ.rnDeriv ν` is
zero, so the hypothesis already fails. -/
theorem not_isLattice_of_withDensity_rnDeriv_ne_zero (ν : Measure ℝ≥0) [NullSingletonClass ν]
    (h : ν.withDensity (μ.rnDeriv ν) ≠ 0) : ¬ μ.IsLattice := fun hμ ↦ by
  by_cases hd : μ.HaveLebesgueDecomposition ν
  · exact h ((withDensity_rnDeriv_eq_zero μ ν).2 (hμ.mutuallySingular ν))
  · exact h (by simp [rnDeriv_of_not_haveLebesgueDecomposition hd])

/-- A nonzero measure without atoms is nonlattice: it gives no mass to any countable set. -/
theorem not_isLattice [NullSingletonClass μ] (hμ : μ ≠ 0) : ¬ μ.IsLattice :=
  fun h ↦ hμ ((MutuallySingular.self_iff μ).1 (h.mutuallySingular μ))

/-- `μ` has span `a > 0` exactly when its image in `ℝ` is concentrated on the integer multiples of
`a`. -/
theorem isLatticeSpan_iff_ae_mem_zmultiples (ha : 0 < a) :
    μ.IsLatticeSpan a ↔ ∀ᵐ x : ℝ≥0 ∂μ, (x : ℝ) ∈ AddSubgroup.zmultiples (a : ℝ) := by
  rw [isLatticeSpan_iff, and_iff_right ha]
  refine Filter.eventually_congr (.of_forall fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp⟩
  · rintro ⟨k, hk⟩
    have hk0 : 0 ≤ k := by
      have : 0 ≤ (k : ℝ) * a := by simp [← zsmul_eq_mul, hk]
      exact_mod_cast nonneg_of_mul_nonneg_left this (by exact_mod_cast ha)
    have hcast : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
    refine ⟨k.toNat, NNReal.coe_injective ?_⟩
    simp [← hk, zsmul_eq_mul, hcast]

/-- A measure `μ` on `ℝ≥0` is nonlattice exactly when the additive subgroup of `ℝ` generated by
the support of its image in `ℝ` is dense. Points of the support are the possible increments of a
renewal process, so this says that differences of finite sums of increments come arbitrarily
close to every real number. -/
theorem dense_addSubgroupClosure_support_map_coe_iff :
    Dense (AddSubgroup.closure (μ.map ((↑) : ℝ≥0 → ℝ)).support : Set ℝ) ↔ ¬ μ.IsLattice := by
  set ν := μ.map ((↑) : ℝ≥0 → ℝ)
  set S := AddSubgroup.closure ν.support
  have hcoe : AEMeasurable ((↑) : ℝ≥0 → ℝ) μ := (by fun_prop : Measurable _).aemeasurable
  constructor
  · rintro hd ⟨a, ha⟩
    -- The support lies in the closed set `a ℤ`, which leaves a gap `(0, a)` in `S`.
    have hcl : IsClosed (AddSubgroup.zmultiples (a : ℝ) : Set ℝ) := by
      have : (AddSubgroup.zmultiples (a : ℝ) : Set ℝ) = (· * (a : ℝ)) '' range ((↑) : ℤ → ℝ) := by
        ext x
        simp [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
      rw [this]
      exact (Homeomorph.mulRight₀ (a : ℝ) (by exact_mod_cast ha.pos.ne')).isClosedMap _
        Real.isClosed_range_intCast
    have hsupp : ν.support ⊆ AddSubgroup.zmultiples (a : ℝ) :=
      Measure.support_subset_of_isClosed hcl <| (ae_map_iff hcoe hcl.measurableSet).2 <|
        (isLatticeSpan_iff_ae_mem_zmultiples ha.pos).1 ha
    obtain ⟨g, hgS, hg0, hga⟩ := hd.exists_between (show (0 : ℝ) < a from ha.pos)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((AddSubgroup.closure_le _).2 hsupp hgS)
    have ha' : (0 : ℝ) < a := ha.pos
    rw [zsmul_eq_mul] at hg0 hga
    have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left hg0 ha'.le
    have hk1 : (k : ℝ) < 1 := by nlinarith
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  · intro hμ
    by_contra hd
    -- A subgroup of `ℝ` that is not dense lies in `a ℤ` for some `a > 0`.
    obtain ⟨a, ha, hSa⟩ : ∃ a : ℝ, 0 < a ∧ S ≤ AddSubgroup.zmultiples a := by
      by_cases hbot : S = ⊥
      · exact ⟨1, one_pos, hbot ▸ bot_le⟩
      obtain ⟨a, haS⟩ := not_not.1 (mt (S.dense_of_no_min hbot) hd)
      exact ⟨a, haS.1.2, (AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos haS).ge⟩
    refine hμ ⟨⟨a, ha.le⟩, (isLatticeSpan_iff_ae_mem_zmultiples (by exact_mod_cast ha)).2 ?_⟩
    have hsupp : ∀ᵐ x : ℝ≥0 ∂μ, (x : ℝ) ∈ ν.support :=
      (ae_map_iff hcoe Measure.isClosed_support.measurableSet).1 Measure.support_mem_ae
    filter_upwards [hsupp] with x hx
    exact hSa (AddSubgroup.subset_closure hx)

end MeasureTheory.Measure
