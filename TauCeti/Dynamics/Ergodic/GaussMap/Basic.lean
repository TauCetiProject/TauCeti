/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.Real.Irrational

/-!
# The Gauss map and the Gauss measure

The Gauss map is `T x = Int.fract x⁻¹`. Lean's total inverse gives `T 0 = 0`. The Gauss measure
`μ_G` is Lebesgue measure on `(0, 1]` with density `1 / ((1 + x) log 2)`. We prove that `μ_G` is
a probability measure with the same null sets as Lebesgue measure on `(0, 1]`, compute its
values on intervals, and prove that `T` preserves `μ_G`.

For `0 ≤ c < 1`, the points of `(0, 1]` that `T` sends into `(-∞, c]` are the disjoint closed
intervals `[1 / (n + c), 1 / n]` for `n ≥ 1`. Their masses telescope to `log (1 + c) / log 2`,
which is the mass of `(-∞, c]`. Measure extensionality on the intervals `(-∞, c]` then gives
the invariance.

## Main definitions

* `TauCeti.gaussMap`: the Gauss map `x ↦ Int.fract x⁻¹`.
* `TauCeti.gaussMeasure`: Lebesgue measure on `(0, 1]` with density `1 / ((1 + x) log 2)`.

## Main statements

* `TauCeti.range_gaussMap`: the range of the Gauss map is `[0, 1)`.
* `TauCeti.gaussMap_inv_intCast_add`: for an integer `a` and `x ∈ [0, 1)`, the Gauss map sends
  `(a + x)⁻¹` to `x`. For `a ≥ 1` these maps are the inverse branches on `(0, 1]`.
* `TauCeti.gaussMeasure_Ioc`: for `0 ≤ a ≤ b ≤ 1`, the mass of `(a, b]` is
  `(log (1 + b) - log (1 + a)) / log 2`.
* `TauCeti.isProbabilityMeasure_gaussMeasure`: the Gauss measure is a probability measure.
* `TauCeti.gaussMeasure_absolutelyContinuous`, `TauCeti.absolutelyContinuous_gaussMeasure`:
  the Gauss measure and Lebesgue measure on `(0, 1]` have the same null sets.
* `TauCeti.measurePreserving_gaussMap`: the Gauss map preserves the Gauss measure.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  §2.3 and Appendix A.2.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

/-! ### The Gauss map -/

/-- The Gauss map `x ↦ Int.fract x⁻¹`. Lean's total inverse gives `gaussMap 0 = 0`. -/
noncomputable def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹

/-- The defining formula of the Gauss map. -/
theorem gaussMap_apply (x : ℝ) : gaussMap x = Int.fract x⁻¹ := by
  rw [gaussMap]

/-- The Gauss map sends `0` to `0`. -/
@[simp]
theorem gaussMap_zero : gaussMap 0 = 0 := by
  simp [gaussMap]

/-- The Gauss map takes values in `[0, 1)`. -/
theorem gaussMap_mem_Ico (x : ℝ) : gaussMap x ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The iterates of the Gauss map send `[0, 1)` into itself. -/
theorem iterate_gaussMap_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (gaussMap^[n]) x ∈ Ico (0 : ℝ) 1 :=
  MapsTo.iterate (fun y _ => gaussMap_mem_Ico y) n hx

/-- For an integer `a` and `x ∈ [0, 1)`, the Gauss map sends `(a + x)⁻¹` to `x`. For `a ≥ 1` the
maps `x ↦ (a + x)⁻¹` are the inverse branches of the Gauss map on `(0, 1]`. -/
theorem gaussMap_inv_intCast_add (a : ℤ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    gaussMap (a + x)⁻¹ = x := by
  rw [gaussMap_apply, inv_inv, Int.fract_intCast_add, Int.fract_eq_self.2 hx]

/-- The range of the Gauss map is `[0, 1)`. -/
theorem range_gaussMap : range gaussMap = Ico (0 : ℝ) 1 :=
  Subset.antisymm (range_subset_iff.2 gaussMap_mem_Ico) fun _ hx =>
    ⟨_, gaussMap_inv_intCast_add 0 hx⟩

/-- The Gauss map is Borel measurable. -/
@[fun_prop]
theorem measurable_gaussMap : Measurable gaussMap :=
  measurable_inv.fract

/-- The Gauss map sends irrational numbers to irrational numbers. -/
theorem _root_.Irrational.gaussMap {x : ℝ} (hx : Irrational x) :
    Irrational (TauCeti.gaussMap x) := by
  rw [TauCeti.gaussMap_apply, ← Int.self_sub_floor]
  exact irrational_sub_intCast_iff.2 hx.inv

/-! ### The Gauss measure -/

/-- The Gauss measure: Lebesgue measure on `(0, 1]` with density `1 / ((1 + x) log 2)`. -/
noncomputable def gaussMeasure : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
    fun x => ENNReal.ofReal (1 / ((1 + x) * Real.log 2))

/-- The defining formula of the Gauss measure. -/
theorem gaussMeasure_def : gaussMeasure = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
    fun x => ENNReal.ofReal (1 / ((1 + x) * Real.log 2)) := by
  rw [gaussMeasure]

/-- The Gauss density is positive on `[0, ∞)`. -/
private theorem one_div_one_add_mul_log_two_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < 1 / ((1 + x) * Real.log 2) :=
  one_div_pos.2 (mul_pos (by linarith) (Real.log_pos one_lt_two))

/-- Points have Gauss measure zero. -/
instance nullSingletonClass_gaussMeasure : NullSingletonClass gaussMeasure := by
  unfold gaussMeasure
  infer_instance

/-- A set that meets `(0, 1]` in a Lebesgue null set is a Gauss null set. -/
theorem gaussMeasure_absolutelyContinuous : gaussMeasure ≪ volume.restrict (Ioc (0 : ℝ) 1) :=
  withDensity_absolutelyContinuous _ _

/-- A Gauss null set meets `(0, 1]` in a Lebesgue null set. -/
theorem absolutelyContinuous_gaussMeasure : volume.restrict (Ioc (0 : ℝ) 1) ≪ gaussMeasure := by
  refine withDensity_absolutelyContinuous' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      (ENNReal.ofReal_pos.2 (one_div_one_add_mul_log_two_pos hx.1.le)).ne')

/-- The Gauss density is at most `1 / log 2`, so Lebesgue measure on `(0, 1]` is at least `log 2`
times the Gauss measure. -/
theorem ofReal_log_two_mul_gaussMeasure_le (s : Set ℝ) :
    ENNReal.ofReal (Real.log 2) * gaussMeasure s ≤ volume.restrict (Ioc (0 : ℝ) 1) s := by
  have hlog := Real.log_pos one_lt_two
  calc ENNReal.ofReal (Real.log 2) * gaussMeasure s
      ≤ ENNReal.ofReal (Real.log 2) *
          ∫⁻ _ in s, ENNReal.ofReal (1 / Real.log 2) ∂volume.restrict (Ioc 0 1) := by
        rw [gaussMeasure, withDensity_apply' _ s]
        refine mul_le_mul_right ?_ _
        refine lintegral_mono_ae ((ae_restrict_of_ae
          (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)))).mono
          fun x hx => ENNReal.ofReal_le_ofReal ?_)
        gcongr
        nlinarith [hx.1]
    _ = volume.restrict (Ioc (0 : ℝ) 1) s := by
        rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul hlog.le,
          mul_one_div_cancel hlog.ne', ENNReal.ofReal_one, one_mul]

/-- The Gauss measure is concentrated on `(0, 1]`. -/
theorem gaussMeasure_compl_Ioc : gaussMeasure (Ioc (0 : ℝ) 1)ᶜ = 0 :=
  gaussMeasure_absolutelyContinuous (by simp [Measure.restrict_apply' measurableSet_Ioc])

/-- The Gauss measure of a set only depends on its part in `(0, 1]`. -/
theorem gaussMeasure_inter_Ioc (s : Set ℝ) : gaussMeasure (s ∩ Ioc 0 1) = gaussMeasure s :=
  measure_inter_conull gaussMeasure_compl_Ioc

/-- The Gauss measure of `(a, b]` for `0 ≤ a ≤ b ≤ 1`. -/
theorem gaussMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure (Ioc a b) =
      ENNReal.ofReal ((Real.log (1 + b) - Real.log (1 + a)) / Real.log 2) := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / ((1 + x) * Real.log 2)) (Icc a b) := by
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    have : 0 < 1 + x := by linarith [hx.1]
    exact (mul_pos this (Real.log_pos one_lt_two)).ne'
  rw [gaussMeasure, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioc ha hb),
    ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_),
    ← intervalIntegral.integral_of_le hab]
  · have h := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (1 : ℝ) (a := a) (b := b)
    have hf : ∀ x : ℝ, 1 / ((1 + x) * Real.log 2) = (1 + x)⁻¹ / Real.log 2 := fun x => by
      rw [one_div, mul_inv, div_eq_mul_inv]
    simp_rw [hf, intervalIntegral.integral_div, h,
      integral_inv_of_pos (by linarith : (0 : ℝ) < 1 + a) (by linarith : (0 : ℝ) < 1 + b),
      Real.log_div (by linarith : (1 : ℝ) + b ≠ 0) (by linarith : (1 : ℝ) + a ≠ 0)]
  · exact (one_div_one_add_mul_log_two_pos (ha.trans hx.1.le)).le

/-- The Gauss measure of `[a, b]` for `0 ≤ a ≤ b ≤ 1`. -/
theorem gaussMeasure_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure (Icc a b) =
      ENNReal.ofReal ((Real.log (1 + b) - Real.log (1 + a)) / Real.log 2) := by
  rw [← measure_congr Ioc_ae_eq_Icc, gaussMeasure_Ioc ha hab hb]

/-- The Gauss measure of `(0, 1]` is `1`. -/
theorem gaussMeasure_Ioc_zero_one : gaussMeasure (Ioc 0 1) = 1 := by
  rw [gaussMeasure_Ioc le_rfl zero_le_one le_rfl]
  norm_num [div_self (Real.log_pos one_lt_two).ne']

/-- The Gauss measure is a probability measure. -/
instance isProbabilityMeasure_gaussMeasure : IsProbabilityMeasure gaussMeasure :=
  ⟨by rw [← gaussMeasure_inter_Ioc, univ_inter, gaussMeasure_Ioc_zero_one]⟩

/-! ### Invariance -/

/-- For `0 ≤ c`, the points of `(0, 1]` that the Gauss map sends into `(-∞, c]` form the
union of the intervals `[1 / (n + 1 + c), 1 / (n + 1)]`. -/
private theorem gaussMap_preimage_Iic_inter_Ioc {c : ℝ} (hc₀ : 0 ≤ c) :
    gaussMap ⁻¹' Iic c ∩ Ioc 0 1 = ⋃ n : ℕ, Icc ((n + 1 + c)⁻¹) ((n + 1 : ℝ)⁻¹) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_iUnion, mem_Icc, gaussMap_apply]
  constructor
  · rintro ⟨hfr, hx₀, hx₁⟩
    have hy : 1 ≤ x⁻¹ := (one_le_inv₀ hx₀).2 hx₁
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ⌊x⁻¹⌋ :=
      ⟨⌊x⁻¹⌋.toNat, Int.toNat_of_nonneg (Int.floor_nonneg.2 (zero_le_one.trans hy))⟩
    have hk₁ : 1 ≤ k := by
      have : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.2 (by simpa using hy)
      omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk₁
    have hsum := Int.fract_add_floor x⁻¹
    rw [← hk] at hsum
    push_cast at hsum
    have hpos : (0 : ℝ) < n + 1 := by positivity
    refine ⟨n, (inv_le_comm₀ (by positivity) hx₀).2 ?_, (le_inv_comm₀ hx₀ hpos).2 ?_⟩
    · linarith
    · linarith [Int.fract_nonneg x⁻¹]
  · rintro ⟨n, hx₁, hx₂⟩
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx₁
    refine ⟨?_, hx₀, hx₂.trans (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))⟩
    rcases lt_or_ge c 1 with hc₁ | hc₁
    · have h₁ : (n : ℝ) + 1 ≤ x⁻¹ := (le_inv_comm₀ hx₀ hpos).1 hx₂
      have h₂ : x⁻¹ ≤ n + 1 + c := (inv_le_comm₀ (by positivity) hx₀).1 hx₁
      have : Int.fract x⁻¹ = x⁻¹ - (n + 1) := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, n + 1, by push_cast; ring⟩
      linarith
    · exact (Int.fract_lt_one _).le.trans hc₁

/-- For `0 ≤ c < 1`, the intervals `[1 / (n + 1 + c), 1 / (n + 1)]` are pairwise disjoint. -/
private theorem pairwise_disjoint_Icc_inv {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    Pairwise (Function.onFun Disjoint fun n : ℕ => Icc ((n + 1 + c)⁻¹) ((n + 1 : ℝ)⁻¹)) := by
  refine (pairwise_disjoint_on _).2 fun m n hmn => disjoint_left.2 fun x hxm hxn => ?_
  have hle : ((m : ℝ) + 1 + c)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := hxm.1.trans hxn.2
  rw [inv_le_inv₀ (by positivity) (by positivity)] at hle
  have : (n : ℝ) < m + 1 := by linarith
  exact_mod_cast (Nat.lt_succ_iff.1 (by exact_mod_cast this)).not_gt hmn

/-- For `0 ≤ c`, the numbers `(log (1 + 1 / (n + 1)) - log (1 + 1 / (n + 1 + c))) / log 2` add up
to `log (1 + c) / log 2`. Term `n` is the Gauss mass of `[1 / (n + 1 + c), 1 / (n + 1)]`. Only
for `c ≤ 1` is the sum the Gauss mass of `(0, c]`. -/
private theorem tsum_ofReal_log_pieces {c : ℝ} (hc₀ : 0 ≤ c) :
    ∑' n : ℕ, ENNReal.ofReal
        ((Real.log (1 + (n + 1 : ℝ)⁻¹) - Real.log (1 + (n + 1 + c)⁻¹)) / Real.log 2) =
      ENNReal.ofReal (Real.log (1 + c) / Real.log 2) := by
  set g : ℕ → ℝ := fun n => Real.log ((n + 1 : ℝ) / (n + 1 + c)) with hg
  have hterm : ∀ n : ℕ, Real.log (1 + (n + 1 : ℝ)⁻¹) - Real.log (1 + (n + 1 + c)⁻¹) =
      g (n + 1) - g n := by
    intro n
    simp only [hg]
    push_cast
    rw [show 1 + ((n : ℝ) + 1)⁻¹ = (n + 1 + 1) / (n + 1) by field_simp,
      show 1 + ((n : ℝ) + 1 + c)⁻¹ = (n + 1 + c + 1) / (n + 1 + c) by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring_nf
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h := ((tendsto_natCast_div_add_atTop c).comp (tendsto_add_atTop_nat 1))
    have h' := ((Real.continuousAt_log one_ne_zero).tendsto.comp h)
    simp only [Real.log_one] at h'
    refine h'.congr fun n => ?_
    simp [hg]
  have hnn : ∀ n : ℕ, 0 ≤ Real.log (1 + (n + 1 : ℝ)⁻¹) - Real.log (1 + (n + 1 + c)⁻¹) := by
    intro n
    refine sub_nonneg.2 (Real.log_le_log (by positivity) ?_)
    have := inv_anti₀ (by positivity : (0 : ℝ) < n + 1) (by linarith : (n : ℝ) + 1 ≤ n + 1 + c)
    linarith
  have hsum : HasSum (fun n : ℕ => Real.log (1 + (n + 1 : ℝ)⁻¹) - Real.log (1 + (n + 1 + c)⁻¹))
      (Real.log (1 + c)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    simp_rw [hterm, Finset.sum_range_sub]
    have hg₀ : Real.log (1 + c) = 0 - g 0 := by
      simp only [hg, CharP.cast_eq_zero, zero_add, zero_sub]
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one]
      ring
    rw [hg₀]
    exact hlim.sub_const (g 0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (hnn n) hlog2.le)
    (hsum.div_const _).summable, (hsum.div_const _).tsum_eq]

/-- The Gauss map preserves the Gauss measure. -/
theorem measurePreserving_gaussMap : MeasurePreserving gaussMap gaussMeasure gaussMeasure := by
  refine ⟨measurable_gaussMap, Measure.ext_of_Iic _ _ fun c => ?_⟩
  rw [Measure.map_apply measurable_gaussMap measurableSet_Iic]
  rcases lt_or_ge c 0 with hc | hc₀
  · have h₁ : gaussMap ⁻¹' Iic c = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (hc.trans_le (gaussMap_mem_Ico x).1).not_ge hx
    have h₂ : Iic c ∩ Ioc 0 1 = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (hx.1.trans_lt hc).not_gt hx.2.1
    rw [h₁, ← gaussMeasure_inter_Ioc (Iic c), h₂]
  rcases lt_or_ge c 1 with hc₁ | hc₁
  · -- The preimage is the disjoint union of the pieces `[1 / (n + 1 + c), 1 / (n + 1)]`.
    have hpiece : ∀ n : ℕ, gaussMeasure (Icc ((n + 1 + c)⁻¹) ((n + 1 : ℝ)⁻¹)) =
        ENNReal.ofReal ((Real.log (1 + (n + 1 : ℝ)⁻¹) - Real.log (1 + (n + 1 + c)⁻¹)) /
          Real.log 2) := fun n =>
      gaussMeasure_Icc (by positivity)
        ((inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith))
        (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
    rw [← gaussMeasure_inter_Ioc, gaussMap_preimage_Iic_inter_Ioc hc₀,
      measure_iUnion (pairwise_disjoint_Icc_inv hc₀ hc₁) fun _ => measurableSet_Icc,
      ← gaussMeasure_inter_Ioc (Iic c), Iic_inter_Ioc_of_le hc₁.le,
      gaussMeasure_Ioc le_rfl hc₀ hc₁.le]
    simp_rw [hpiece]
    rw [tsum_ofReal_log_pieces hc₀]
    simp
  · have h₁ : gaussMap ⁻¹' Iic c = univ :=
      eq_univ_of_forall fun x => mem_preimage.2 (mem_Iic.2 ((gaussMap_mem_Ico x).2.le.trans hc₁))
    rw [h₁, ← gaussMeasure_inter_Ioc (Iic c),
      inter_eq_right.2 fun x (hx : x ∈ Ioc (0 : ℝ) 1) => mem_Iic.2 (hx.2.trans hc₁),
      gaussMeasure_Ioc_zero_one, measure_univ]

end TauCeti
