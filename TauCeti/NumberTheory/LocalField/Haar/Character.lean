/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.MeasureTheory.Group.LocalFieldScaling
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# The Haar character of a nonarchimedean local field

Let `K` be a nonarchimedean local field whose residue field has `q` elements. The ring of
integers `𝒪[K]` is a compact open subgroup of `K`, so there is exactly one additive Haar measure
on `K` giving it mass one; at a finite place of a number field this is the local measure `dx_v`
from which the Haar measures of the adeles are assembled.

Multiplication by a unit `a` of `K` carries additive Haar measure to a multiple of itself, and
the factor is Mathlib's distributive Haar character `MeasureTheory.distribHaarChar K a`. This
file identifies that character with the normalized absolute value:

`distribHaarChar K a = |a|_K = q ^ (-v_K(a))`,

where `v_K` is the normalized valuation, so that a uniformizer scales Haar measure by `q⁻¹`
and the units of `𝒪[K]` preserve it. Equivalently, `μ (a • s) = |a|_K * μ s` for every additive
Haar measure `μ` and every set `s`, and `a ≠ 0` pushes `μ` forward to `|a|_K⁻¹ • μ`. The
statements hold in every characteristic: no argument here uses characteristic zero.

The computation reduces to a uniformizer `ϖ`. The maximal ideal `ϖ • 𝒪[K]` has index `q` in
`𝒪[K]`, so it has `q⁻¹` times the mass of `𝒪[K]`
(`MeasureTheory.Measure.measure_univ_pi_image_maximalIdeal_pow` in one coordinate); a unit of
`𝒪[K]` maps `𝒪[K]` onto itself; and every unit of `K` is a unit of `𝒪[K]` times a power of `ϖ`.

## Main definitions

* `TauCeti.integerPositiveCompacts`: the ring of integers as a compact set with nonempty
  interior, the normalizing set of Mathlib's `MeasureTheory.Measure.addHaarMeasure`.
  Its indicator `1_𝒪` is continuous, locally constant and of compact support
  (`TauCeti.continuous_indicator_integer`, `TauCeti.isLocallyConstant_indicator_integer`,
  `TauCeti.hasCompactSupport_indicator_integer`).

## Main results

* `MeasureTheory.Measure.measure_integer_ne_zero`,
  `MeasureTheory.Measure.measure_integer_ne_top`: `𝒪[K]` has positive finite additive Haar measure.
* `TauCeti.existsUnique_isAddHaarMeasure_measure_integer_eq_one`: there is exactly one additive
  Haar measure on `K` giving `𝒪[K]` mass one.
* `MeasureTheory.Measure.addHaar_smul_integer_of_irreducible`: the maximal ideal `ϖ • 𝒪[K]`
  has `q⁻¹` times the mass of `𝒪[K]`.
* `TauCeti.indicator_integer_mul_of_mem_unitFiltration_zero`: `1_𝒪(u x) = 1_𝒪(x)` for
  `u ∈ 𝒪[K]ˣ`.
* `TauCeti.indicator_integer_sub_indicator_integer_inv_mul`: on `Kˣ`, `1_𝒪 - 1_𝒪(ϖ⁻¹ ·)` is the
  indicator of `𝒪[K]ˣ` for a uniformizer `ϖ`.
* `MeasureTheory.distribHaarChar_eq_normalizedAbsoluteValue`: the Haar character of `a ∈ Kˣ`
  is `|a|_K`; `MeasureTheory.distribHaarChar_eq_zpow` writes it as `q ^ (-v_K(a))`.
* `MeasureTheory.distribHaarChar_eq_normalizedAbsoluteValue_det`: an invertible matrix `g` scales
  additive Haar measure on `ι → K` by `|det g|_K`.
* `MeasureTheory.distribHaarChar_of_isUniformizer`: a uniformizer has character `q⁻¹`.
* `MeasureTheory.distribHaarChar_eq_one_iff`: the kernel of the character is the unit group
  of `𝒪[K]`.
* `Irreducible.distribHaarChar_unitsMk0`, `Units.distribHaarChar_map_subtype_eq_one`,
  `TauCeti.distribHaarChar_eq_one_of_mem_unitFiltration_zero`: character specializations on
  irreducible elements, valuation-ring units, and `unitFiltration K 0`.
* `MeasureTheory.Measure.addHaar_smul_eq_normalizedAbsoluteValue_mul`: `μ (a • s) = |a|_K μ s`
  for every `a ∈ K`, including `a = 0`.
* `MeasureTheory.Measure.map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul`: for `a ≠ 0`,
  multiplication by `a` pushes `μ` forward to `|a|_K⁻¹ • μ`.
* `MeasureTheory.Measure.eq_normalizedAbsoluteValue_of_addHaar_smul_integer`: the only real factor
  by which `a ≠ 0` can scale the Haar mass of `𝒪[K]` is `|a|_K`.
* `MeasureTheory.Measure.addHaar_preimage_mul_left`,
  `MeasureTheory.Measure.map_units_mul_left_addHaar`,
  `MeasureTheory.Measure.map_mul_left_addHaar_of_isUniformizer`,
  `MeasureTheory.Measure.map_integerUnits_mul_left_addHaar`,
  `MeasureTheory.Measure.lintegral_comp_mul_left_addHaar`,
  `MeasureTheory.Measure.integral_comp_mul_left_addHaar`: preimage, pushforward, and integral
  change of variables under multiplication on `K`.
* `MeasureTheory.Measure.integrable_comp_mul_left_addHaar_iff`: invariance of integrability under
  multiplication by `a ≠ 0` on `K`.
* `MeasureTheory.Measure.integral_comp_add_right_sub_eq_zero`: `∫ (f(x + t) - f(x)) dμ(x) = 0` for
  every locally integrable `f` on `K`, also when `f` is not integrable.
* `MeasureTheory.Measure.addHaar_image_mulVec`: a square matrix over `𝒪[K]` whose determinant is
  associated to `ϖ ^ k` scales Haar measure on `ι → K` by `q ^ (-k)`.
* `MeasureTheory.Measure.addHaar_setOf_valuation_le_uniformizer_zpow`: the fractional ideal
  `𝓂[K] ^ m = {x | valuation K x ≤ uniformizer K ^ m}` has mass `q ^ (-m)` times that of `𝒪[K]`.
* `MeasureTheory.Measure.addHaar_setOf_normalizedAbsoluteValue_le`,
  `MeasureTheory.Measure.addHaar_setOf_normalizedAbsoluteValue_lt` and
  `MeasureTheory.Measure.addHaar_setOf_normalizedAbsoluteValue_eq`: the ball `|x|_K ≤ |a|_K`, the
  ball `|x|_K < |a|_K` and the sphere `|x|_K = |a|_K` have masses `|a|_K`, `q⁻¹ |a|_K` and
  `(1 - q⁻¹) |a|_K` times that of `𝒪[K]`.
* `TauCeti.measurableSet_setOf_normalizedAbsoluteValue_le`,
  `TauCeti.measurableSet_setOf_normalizedAbsoluteValue_lt` and
  `TauCeti.measurableSet_setOf_normalizedAbsoluteValue_eq`: these balls and spheres are
  measurable.
* `MeasureTheory.Measure.addHaar_setOf_valuation_eq_one`: the units of `𝒪[K]`, the elements of
  valuation one, have mass `(1 - q⁻¹) μ 𝒪[K]`.
* `MeasureTheory.Measure.addHaar_setOf_valuation_lt_one`: the maximal ideal of `𝒪[K]`, the elements
  of valuation less than one, has mass `q⁻¹ μ 𝒪[K]`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, Vol. I,
  2nd ed., §3.5, pp. 186–187 (the modulus of an automorphism of a local field).
* A. V. Sutherland, *Number Theory I*, MIT 18.785 lecture notes, Lecture 23, §23.3, p. 6.
-/

public section

open MeasureTheory Measure ValuativeRel TopologicalSpace
open scoped NNReal ENNReal Pointwise

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The ring of integers `𝒪[K]` of a nonarchimedean local field, as a compact set with nonempty
interior: it is compact, and open since the topology of `K` is valuative. Mathlib's
`MeasureTheory.Measure.addHaarMeasure` at this set is the additive Haar measure giving `𝒪[K]`
mass one. -/
noncomputable def integerPositiveCompacts : PositiveCompacts K where
  carrier := 𝒪[K]
  isCompact' := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  interior_nonempty' := ⟨0, by
    rw [Valuation.isOpen_integer.interior_eq]
    exact zero_mem 𝒪[K]⟩

@[simp]
theorem coe_integerPositiveCompacts : (integerPositiveCompacts K : Set K) = 𝒪[K] :=
  (rfl)

/-- The indicator `1_𝒪` of the ring of integers is continuous: `𝒪[K]` is clopen. -/
theorem continuous_indicator_integer {M : Type*} [TopologicalSpace M] [Zero M] [One M] :
    Continuous ((𝒪[K] : Set K).indicator (1 : K → M)) :=
  (Valuation.isClopen_integer (v := valuation K)).continuous_indicator continuous_const

/-- The indicator `1_𝒪` of the ring of integers is locally constant: `𝒪[K]` is clopen. -/
theorem isLocallyConstant_indicator_integer {M : Type*} [Zero M] [One M] :
    IsLocallyConstant ((𝒪[K] : Set K).indicator (1 : K → M)) :=
  ((LocallyConstant.const K (1 : M)).indicator
    (Valuation.isClopen_integer (v := valuation K))).isLocallyConstant

/-- The indicator `1_𝒪` of the ring of integers has compact support. -/
theorem hasCompactSupport_indicator_integer {M : Type*} [Zero M] [One M] :
    HasCompactSupport ((𝒪[K] : Set K).indicator (1 : K → M)) :=
  HasCompactSupport.intro (integerPositiveCompacts K).isCompact
    fun _ hx ↦ Set.indicator_of_notMem hx _

variable {K} in
/-- Multiplying by a unit `u ∈ 𝒪[K]ˣ` leaves `1_𝒪` unchanged: `1_𝒪(u x) = 1_𝒪(x)`. -/
theorem indicator_integer_mul_of_mem_unitFiltration_zero {M : Type*} [Zero M] [One M] {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) (x : K) :
    (𝒪[K] : Set K).indicator (1 : K → M) (u * x) = (𝒪[K] : Set K).indicator 1 x := by
  have h : u * x ∈ (𝒪[K] : Set K) ↔ x ∈ (𝒪[K] : Set K) := by
    rw [SetLike.mem_coe, SetLike.mem_coe, Valuation.mem_integer_iff, Valuation.mem_integer_iff,
      map_mul, (mem_unitFiltration_zero u).1 hu, one_mul]
  by_cases hx : x ∈ (𝒪[K] : Set K)
  · rw [Set.indicator_of_mem (h.2 hx), Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt h.1 hx), Set.indicator_of_notMem hx]

variable {K} in
/-- On units, `1_𝒪 - 1_𝒪(ϖ⁻¹ ·)` is the indicator of `𝒪[K]ˣ`, for a uniformizer `ϖ`: the
elements of `𝒪[K]` outside `ϖ 𝒪[K]` are the units. -/
theorem indicator_integer_sub_indicator_integer_inv_mul {M : Type*} [AddGroup M] [One M]
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (x : Kˣ) :
    (𝒪[K] : Set K).indicator (1 : K → M) x -
        (𝒪[K] : Set K).indicator 1 ((ϖ⁻¹ : Kˣ) * (x : K)) =
      (unitFiltration K 0 : Set Kˣ).indicator 1 x := by
  have h₁ := mem_integer_iff_toAdd_normalizedValuation_nonneg x
  have h₂ := mem_integer_iff_toAdd_normalizedValuation_nonneg (ϖ⁻¹ * x)
  have h₀ : x ∈ unitFiltration K 0 ↔ (normalizedValuation K x).toAdd = 0 := by
    rw [mem_unitFiltration_zero, ← normalizedValuation_eq_one_iff, ← toAdd_eq_zero]
  have hv : (normalizedValuation K (ϖ⁻¹ * x)).toAdd = (normalizedValuation K x).toAdd - 1 := by
    rw [map_mul, map_inv, (isUniformizer_def ϖ).1 hϖ, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    ring
  rw [Units.val_mul] at h₂
  rw [hv] at h₂
  by_cases hx : 0 ≤ (normalizedValuation K x).toAdd - 1
  · rw [Set.indicator_of_mem (h₁.2 (by omega)), Set.indicator_of_mem (h₂.2 hx),
      Set.indicator_of_notMem (mt h₀.1 (by omega))]
    simp
  · rw [Set.indicator_of_notMem (mt h₂.1 hx), sub_zero]
    by_cases hx' : (normalizedValuation K x).toAdd = 0
    · rw [Set.indicator_of_mem (h₁.2 hx'.ge), Set.indicator_of_mem (h₀.2 hx'), Pi.one_apply,
        Pi.one_apply]
    · rw [Set.indicator_of_notMem (mt h₁.1 (by omega)), Set.indicator_of_notMem (mt h₀.1 hx')]

/-- In a ring with a valuative topology, the elements of valuation one form a measurable set: they
are the sphere of radius one, which is closed (`Valuation.isClosed_sphere`). In a local field these
are the units of the ring of integers. -/
theorem measurableSet_setOf_valuation_eq_one {R : Type*} [Ring R] [ValuativeRel R]
    [TopologicalSpace R] [IsValuativeTopology R] [MeasurableSpace R] [OpensMeasurableSpace R] :
    MeasurableSet {x : R | valuation R x = 1} := by
  simpa only [Valuation.restrict_eq_one_iff] using ((valuation R).isClosed_sphere 1).measurableSet

/-- In a ring with a valuative topology, the elements of valuation less than one form a measurable
set: they are the open unit ball. In a local field this is the maximal ideal of the ring of
integers. -/
theorem measurableSet_setOf_valuation_lt_one {R : Type*} [Ring R] [ValuativeRel R]
    [TopologicalSpace R] [IsValuativeTopology R] [MeasurableSpace R] [OpensMeasurableSpace R] :
    MeasurableSet {x : R | valuation R x < 1} := by
  simpa only [Valuation.restrict_lt_one_iff] using ((valuation R).isOpen_ball 1).measurableSet

/-- **The normalized Haar measure of a local field.** There is exactly one additive Haar measure
on `K` giving the ring of integers `𝒪[K]` mass one, namely
`MeasureTheory.Measure.addHaarMeasure (integerPositiveCompacts K)`. -/
theorem existsUnique_isAddHaarMeasure_measure_integer_eq_one [MeasurableSpace K]
    [BorelSpace K] : ∃! μ : Measure K, μ.IsAddHaarMeasure ∧ μ 𝒪[K] = 1 :=
  ⟨addHaarMeasure (integerPositiveCompacts K), ⟨inferInstance, addHaarMeasure_self⟩,
    fun μ ⟨_, hμ⟩ ↦ ((addHaarMeasure_eq_iff (integerPositiveCompacts K) μ).2 hμ).symm⟩

variable {K} in
/-- The dilate `a • 𝒪[K]` is the closed ball `|x|_K ≤ |a|_K`; for `a = 0` both are `{0}`. -/
theorem smul_integer_eq_setOf_normalizedAbsoluteValue_le (a : K) :
    a • (𝒪[K] : Set K) = {x | normalizedAbsoluteValue K x ≤ normalizedAbsoluteValue K a} := by
  rcases eq_or_ne a 0 with rfl | ha
  · ext x
    simp [Set.zero_smul_set (⟨0, zero_mem _⟩ : (𝒪[K] : Set K).Nonempty)]
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha, SetLike.mem_coe,
    mem_integer_iff_normalizedAbsoluteValue_le_one, smul_eq_mul, map_mul, map_inv₀,
    Set.mem_ofPred_eq, inv_mul_le_one₀ ((normalizedAbsoluteValue K).pos ha)]

section MeasurableSet

variable {K} [MeasurableSpace K] [OpensMeasurableSpace K]

/-- The closed ball `|x|_K ≤ r` is measurable. -/
@[measurability]
theorem measurableSet_setOf_normalizedAbsoluteValue_le (r : ℚ≥0) :
    MeasurableSet {x : K | normalizedAbsoluteValue K x ≤ r} := by
  simp_rw [← NNRat.cast_le (K := ℝ)]
  exact (isClosed_le continuous_normalizedAbsoluteValue continuous_const).measurableSet

/-- The open ball `|x|_K < r` is measurable. -/
@[measurability]
theorem measurableSet_setOf_normalizedAbsoluteValue_lt (r : ℚ≥0) :
    MeasurableSet {x : K | normalizedAbsoluteValue K x < r} := by
  simp_rw [← NNRat.cast_lt (K := ℝ)]
  exact (isOpen_lt continuous_normalizedAbsoluteValue continuous_const).measurableSet

/-- The sphere `|x|_K = r` is measurable. -/
@[measurability]
theorem measurableSet_setOf_normalizedAbsoluteValue_eq (r : ℚ≥0) :
    MeasurableSet {x : K | normalizedAbsoluteValue K x = r} := by
  simp_rw [← NNRat.cast_inj (α := ℝ)]
  exact (isClosed_eq continuous_normalizedAbsoluteValue continuous_const).measurableSet

end MeasurableSet

end TauCeti

namespace MeasureTheory

open TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- In a ring with a valuative topology, the ring of integers has nonzero measure for every measure
that is positive on nonempty open sets, such as an additive Haar measure. -/
theorem Measure.measure_integer_ne_zero {R : Type*} [Ring R] [ValuativeRel R] [TopologicalSpace R]
    [IsValuativeTopology R] [MeasurableSpace R] (μ : Measure R) [μ.IsOpenPosMeasure] :
    μ 𝒪[R] ≠ 0 :=
  Valuation.isOpen_integer.measure_ne_zero μ ⟨0, zero_mem _⟩

/-- The ring of integers has finite measure for every measure that is finite on compact sets, such
as an additive Haar measure. -/
theorem Measure.measure_integer_ne_top [MeasurableSpace K] (μ : Measure K)
    [IsFiniteMeasureOnCompacts μ] : μ 𝒪[K] ≠ ∞ := by
  rw [← coe_integerPositiveCompacts K]
  exact (integerPositiveCompacts K).isCompact.measure_ne_top

/-- For every additive Haar measure on `K` and every uniformizer `ϖ`, the maximal ideal
`ϖ • 𝒪[K]` has `q⁻¹` times the mass of `𝒪[K]`, where `q` is the cardinality of the residue field:
the box formula `MeasureTheory.Measure.measure_univ_pi_image_maximalIdeal_pow` in one
coordinate. -/
theorem Measure.addHaar_smul_integer_of_irreducible [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    μ ((ϖ : K) • (𝒪[K] : Set K)) = (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * μ 𝒪[K] := by
  have hm : ((↑) : 𝒪[K] → K) '' ↑𝓂[K] = (ϖ : K) • (𝒪[K] : Set K) := by
    simpa using hϖ.image_maximalIdeal_pow_eq_smul (A := K) 1
  simpa [integerBox_def, pi_pi, hm] using
    measure_univ_pi_image_maximalIdeal_pow (Measure.pi fun _ : Unit ↦ μ) (fun _ ↦ 1)

/-- **The Haar character of a local field.** Multiplication by `x ∈ Kˣ` scales additive Haar
measure on `K` by `q ^ (-v_K(x))`, where `q` is the cardinality of the residue field and `v_K`
the normalized valuation. -/
theorem distribHaarChar_eq_zpow (x : Kˣ) :
    distribHaarChar K x = (Nat.card 𝓀[K] : ℝ≥0) ^ (-(normalizedValuation K x).toAdd) := by
  borelize K
  -- Read the character off the mass of `x • 𝒪[K]` for the Haar measure normalized on `𝒪[K]`.
  let μ := addHaarMeasure (integerPositiveCompacts K)
  have h𝒪 : μ 𝒪[K] = 1 := addHaarMeasure_self
  have hchar (y : Kˣ) (r : ℝ≥0) (h : μ (y • (𝒪[K] : Set K)) = r * μ 𝒪[K]) :
      distribHaarChar K y = r :=
    distribHaarChar_eq_of_measure_smul_eq_mul (by simp [h𝒪]) (by simp [h𝒪]) h
  -- Write `x = u * ϖ ^ n` with `u` a unit of `𝒪[K]` and `ϖ` a uniformizer.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨u, n, hu, rfl⟩ := exists_eq_mul_zpow_of_irreducible hϖ x
  have hu' : distribHaarChar K u = 1 :=
    hchar u 1 (by rw [(valuation K).units_smul_integer hu, ENNReal.coe_one, one_mul])
  have hϖ' : distribHaarChar K (Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)) =
      (Nat.card 𝓀[K] : ℝ≥0)⁻¹ :=
    hchar _ _ (by simpa [Units.smul_def] using μ.addHaar_smul_integer_of_irreducible hϖ)
  simp [hu', hϖ', normalizedValuation_irreducible hϖ, (normalizedValuation_eq_one_iff u).2 hu]

/-- **The Haar character of a local field is the normalized absolute value.** Multiplication
by `x ∈ Kˣ` scales additive Haar measure on `K` by `|x|_K`. -/
@[simp low]
theorem distribHaarChar_eq_normalizedAbsoluteValue (x : Kˣ) :
    distribHaarChar K x = normalizedAbsoluteValue K (x : K) := by
  rw [distribHaarChar_eq_zpow, normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]

/-- **The Haar character of `GL_n` over a local field.** An invertible matrix `g` scales additive
Haar measure on `ι → K` by the normalized absolute value `|det g|_K` of its determinant. -/
@[simp]
theorem distribHaarChar_eq_normalizedAbsoluteValue_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : GL ι K) :
    distribHaarChar (ι → K) g = normalizedAbsoluteValue K (g : Matrix ι ι K).det := by
  rw [distribHaarChar_eq_distribHaarChar_det, distribHaarChar_eq_normalizedAbsoluteValue,
    Matrix.GeneralLinearGroup.val_det_apply]

/-- A uniformizer scales additive Haar measure by `q⁻¹`, where `q` is the cardinality of the
residue field. -/
theorem distribHaarChar_of_isUniformizer {π : Kˣ} (hπ : IsUniformizer K π) :
    distribHaarChar K π = (Nat.card 𝓀[K] : ℝ≥0)⁻¹ := by
  rw [distribHaarChar_eq_zpow, (isUniformizer_def π).1 hπ]
  simp

/-- The kernel of the Haar character is the unit group of `𝒪[K]`: multiplication by `x ∈ Kˣ`
preserves additive Haar measure exactly when `x` has valuation one. -/
theorem distribHaarChar_eq_one_iff (x : Kˣ) :
    distribHaarChar K x = 1 ↔ valuation K (x : K) = 1 := by
  rw [distribHaarChar_eq_normalizedAbsoluteValue, ← normalizedAbsoluteValue_eq_one_iff]
  exact_mod_cast Iff.rfl

end MeasureTheory

section LocalHaarCharacter

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace Irreducible

open TauCeti

/-- An irreducible element `π` of `𝒪[K]` viewed as a unit of `K` has distributive Haar character
`q⁻¹`. -/
@[grind =]
theorem distribHaarChar_unitsMk0 {π : 𝒪[K]} (hπ : Irreducible π) :
    distribHaarChar K (Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h)) =
      (Nat.card 𝓀[K] : ℝ≥0)⁻¹ := by
  rw [distribHaarChar_eq_zpow, normalizedValuation_irreducible hπ, toAdd_ofAdd, zpow_neg_one]

end Irreducible

namespace Units

open TauCeti

/-- **Character of a valuation-ring unit.** Every unit `u ∈ 𝒪[K]ˣ` has distributive Haar character
`1` on `K`. -/
@[simp, grind =]
theorem distribHaarChar_map_subtype_eq_one (u : 𝒪[K]ˣ) :
    distribHaarChar K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) = 1 := by
  rw [distribHaarChar_eq_one_iff]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation K))).1 u.isUnit

end Units

namespace TauCeti

/-- Every element of the depth-zero unit filtration `U(K, 0) = 𝒪[K]ˣ` has distributive Haar
character `1`. -/
@[grind =]
theorem distribHaarChar_eq_one_of_mem_unitFiltration_zero {u : Kˣ} (hu : u ∈ unitFiltration K 0) :
    distribHaarChar K u = 1 :=
  (distribHaarChar_eq_one_iff u).2 ((mem_unitFiltration_zero u).1 hu)

end TauCeti

end LocalHaarCharacter

namespace MeasureTheory.Measure

open TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure]

/-- **Scaling of Haar measure on a local field.** For every additive Haar measure `μ` on `K`,
every `a ∈ K` and every set `s`, `μ (a • s) = |a|_K * μ s`. -/
@[simp]
theorem addHaar_smul_eq_normalizedAbsoluteValue_mul (a : K) (s : Set K) :
    μ (a • s) = (normalizedAbsoluteValue K a : ℝ≥0) * μ s := by
  have hunit (b : K) (hb : b ≠ 0) (t : Set K) :
      μ (b • t) = (normalizedAbsoluteValue K b : ℝ≥0) * μ t := by
    have h := distribHaarChar_mul μ (Units.mk0 b hb) t
    rwa [distribHaarChar_eq_normalizedAbsoluteValue, Units.val_mk0, eq_comm] at h
  rcases ne_or_eq a 0 with ha | rfl
  · exact hunit a ha s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- `0 • s = {0}`, a coordinate hyperplane of the integer box of `Unit → K`.
  rw [Set.zero_smul_set hs, AbsoluteValue.map_zero, NNRat.cast_zero, ENNReal.coe_zero, zero_mul]
  have h0 : integerBox K Unit ∩ {a | a () = 0} = Set.univ.pi fun _ ↦ ({0} : Set K) := by
    ext a
    refine ⟨fun h _ _ ↦ h.2, fun h ↦ ⟨mem_integerBox.2 fun i ↦ ?_, h () trivial⟩⟩
    rw [h i trivial]
    exact zero_mem _
  have h := measure_integerBox_inter_coord_eq_zero (Measure.pi fun _ : Unit ↦ μ)
    (by simpa [integerBox_def, pi_pi] using measure_integer_ne_top μ) ()
  rwa [h0, pi_pi, Fintype.prod_unique] at h

/-- **Pushforward of Haar measure on a local field.** For `a ≠ 0`, multiplication by `a` pushes
every additive Haar measure `μ` on `K` forward to `|a|_K⁻¹ • μ`. -/
theorem map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul {a : K} (ha : a ≠ 0) :
    μ.map (a • ·) = (normalizedAbsoluteValue K a : ℝ≥0)⁻¹ • μ := by
  ext s hs
  rw [map_apply (measurable_const_smul a) hs, Set.preimage_smul₀ ha,
    addHaar_smul_eq_normalizedAbsoluteValue_mul, map_inv₀, smul_apply]
  simp

/-- **The modulus is the normalized absolute value.** If multiplication by `a ≠ 0` scales the
Haar mass of `𝒪[K]` by a real factor `c`, then `c = |a|_K`. -/
theorem eq_normalizedAbsoluteValue_of_addHaar_smul_integer {a : K} (ha : a ≠ 0) {c : ℝ}
    (h : μ (a • (𝒪[K] : Set K)) = ENNReal.ofReal c * μ 𝒪[K]) :
    c = normalizedAbsoluteValue K a := by
  rw [addHaar_smul_eq_normalizedAbsoluteValue_mul,
    ENNReal.mul_left_inj (measure_integer_ne_zero μ) (measure_integer_ne_top μ)] at h
  have hpos : (0 : ℝ) < normalizedAbsoluteValue K a := by
    exact_mod_cast (normalizedAbsoluteValue K).pos ha
  have hc : 0 < c := ENNReal.ofReal_pos.1 (h ▸ by exact_mod_cast hpos)
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hc.le, ENNReal.coe_toReal] at h'
  exact_mod_cast h'.symm

/-- **Haar measure of a closed ball.** For every additive Haar measure `μ` on `K` and every
`a ∈ K`, the ball `|x|_K ≤ |a|_K` has mass `|a|_K μ(𝒪[K])`. -/
theorem addHaar_setOf_normalizedAbsoluteValue_le (a : K) :
    μ {x | normalizedAbsoluteValue K x ≤ normalizedAbsoluteValue K a} =
      (normalizedAbsoluteValue K a : ℝ≥0) * μ 𝒪[K] := by
  rw [← smul_integer_eq_setOf_normalizedAbsoluteValue_le,
    addHaar_smul_eq_normalizedAbsoluteValue_mul]

/-- **Haar measure of a fractional ideal.** For every additive Haar measure `μ` on `K` and every
`m : ℤ`, the fractional ideal `𝓂[K] ^ m = {x | valuation K x ≤ uniformizer K ^ m}` has mass
`q ^ (-m) μ(𝒪[K])`, where `q` is the cardinality of the residue field. -/
theorem addHaar_setOf_valuation_le_uniformizer_zpow (m : ℤ) :
    μ {x | valuation K x ≤ uniformizer K ^ m} = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m) * μ 𝒪[K] := by
  -- Pick `a` of valuation `uniformizer K ^ m`, so that `v_K(a) = m` and the ideal is `|x| ≤ |a|`.
  obtain ⟨a, ha⟩ := valuation_surjective (uniformizer K ^ m)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero m (uniformizer_ne_zero (R := K)) (by simpa using ha.symm)
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  have hm : (normalizedValuation K (Units.mk0 a ha0)).toAdd = m :=
    (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow ((isUniformizer_def π).1 hπ) m _).2
      (by rw [Units.val_mk0, ha, hπ.valuation_eq])
  have hset : {x | valuation K x ≤ uniformizer K ^ m} =
      {x | normalizedAbsoluteValue K x ≤ normalizedAbsoluteValue K a} := by
    simp [ha]
  have hq : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := natCard_residueField_pos.ne'
  rw [hset, addHaar_setOf_normalizedAbsoluteValue_le, ← Units.val_mk0 ha0,
    normalizedAbsoluteValue_coe, hm]
  -- `push_cast` brings both sides to the same term, and `eq_self_iff_true` closes that goal.
  push_cast [ENNReal.coe_zpow hq, eq_self_iff_true]

/-- **Haar measure of an open ball.** For every additive Haar measure `μ` on `K` and every
`a ∈ K`, the ball `|x|_K < |a|_K` has mass `q⁻¹ |a|_K μ(𝒪[K])`, where `q` is the cardinality of
the residue field. -/
theorem addHaar_setOf_normalizedAbsoluteValue_lt (a : K) :
    μ {x | normalizedAbsoluteValue K x < normalizedAbsoluteValue K a} =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * (normalizedAbsoluteValue K a : ℝ≥0) * μ 𝒪[K] := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  -- The open ball of radius `|a|_K` is the closed ball of radius `|ϖ a|_K = q⁻¹ |a|_K`.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have h : {x | normalizedAbsoluteValue K x < normalizedAbsoluteValue K a} =
      {x | normalizedAbsoluteValue K x ≤ normalizedAbsoluteValue K ((ϖ : K) * a)} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, normalizedAbsoluteValue_lt_iff_le_inv_mul ha,
      map_mul, normalizedAbsoluteValue_irreducible hϖ]
  have hq : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := natCard_residueField_pos.ne'
  rw [h, addHaar_setOf_normalizedAbsoluteValue_le, map_mul,
    normalizedAbsoluteValue_irreducible hϖ]
  simp [ENNReal.coe_inv hq]

/-- **Haar measure of a sphere.** For every additive Haar measure `μ` on `K` and every `a ∈ K`,
the sphere `|x|_K = |a|_K` has mass `(1 - q⁻¹) |a|_K μ(𝒪[K])`, where `q` is the cardinality of
the residue field. -/
theorem addHaar_setOf_normalizedAbsoluteValue_eq (a : K) :
    μ {x | normalizedAbsoluteValue K x = normalizedAbsoluteValue K a} =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * (normalizedAbsoluteValue K a : ℝ≥0) * μ 𝒪[K] := by
  have h : {x | normalizedAbsoluteValue K x = normalizedAbsoluteValue K a} =
      {x | normalizedAbsoluteValue K x ≤ normalizedAbsoluteValue K a} \
        {x | normalizedAbsoluteValue K x < normalizedAbsoluteValue K a} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun h ↦ ⟨h.le, not_lt.2 h.ge⟩, fun h ↦ h.1.antisymm (not_lt.1 h.2)⟩
  have hmeas :=
    measurableSet_setOf_normalizedAbsoluteValue_lt (K := K) (normalizedAbsoluteValue K a)
  have hfin : μ 𝒪[K] ≠ ∞ := measure_integer_ne_top μ
  have hq : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 natCard_residueField_pos.ne'
  rw [h, measure_sdiff (Set.ofPred_subset_ofPred.2 fun _ hx ↦ hx.le) hmeas.nullMeasurableSet
      (by rw [addHaar_setOf_normalizedAbsoluteValue_lt]; finiteness),
    addHaar_setOf_normalizedAbsoluteValue_le, addHaar_setOf_normalizedAbsoluteValue_lt,
    mul_assoc, mul_assoc, ENNReal.sub_mul (fun _ _ ↦ by finiteness), one_mul]

/-- **The Haar mass of the units.** The units of the ring of integers of a nonarchimedean local
field, the elements of valuation one, have Haar mass `(1 - q⁻¹) μ 𝒪[K]`, where `q` is the
cardinality of the residue field: they are the complement in `𝒪[K]` of the maximal ideal
`ϖ 𝒪[K]`, of mass `q⁻¹ μ 𝒪[K]`. -/
theorem addHaar_setOf_valuation_eq_one :
    μ {x : K | valuation K x = 1} = (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * μ 𝒪[K] := by
  simpa using addHaar_setOf_normalizedAbsoluteValue_eq μ (1 : K)

/-- **Haar measure of the maximal ideal of a local field.** The elements of valuation less than one
have Haar mass `q⁻¹ μ 𝒪[K]`, where `q` is the cardinality of the residue field. -/
theorem addHaar_setOf_valuation_lt_one :
    μ {x : K | valuation K x < 1} = (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * μ 𝒪[K] := by
  simpa using addHaar_setOf_normalizedAbsoluteValue_lt μ (1 : K)

section Scaling

/-- Preimage under `x ↦ a * x` (`a ≠ 0`) multiplies any additive Haar measure on `K` by
`|a|_K⁻¹`. -/
@[simp, grind =]
theorem addHaar_preimage_mul_left {a : K} (ha : a ≠ 0) (s : Set K) :
    μ ((a * ·) ⁻¹' s) = ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ≥0∞)⁻¹ * μ s := by
  have hpre : (a * ·) ⁻¹' s = a⁻¹ • s := by
    ext x
    simp [Set.mem_smul_set, inv_mul_eq_iff_eq_mul₀ ha]
  rw [hpre, addHaar_smul_eq_normalizedAbsoluteValue_mul, map_inv₀, NNRat.cast_inv,
    ENNReal.coe_inv (coe_normalizedAbsoluteValue_ne_zero ha)]

/-- **Pushforward of additive Haar measure by a unit (valuation form).** For `a ∈ Kˣ` and any
additive Haar measure `μ` on `K`, `Measure.map (a * ·) μ = q ^ (v_K(a)) • μ`, where
`q = Nat.card 𝓀[K]`. -/
theorem map_units_mul_left_addHaar (a : Kˣ) :
    map ((a : K) * ·) μ =
      ((Nat.card 𝓀[K] : ℝ≥0) ^ (normalizedValuation K a).toAdd) • μ := by
  have hfun : ((a : K) * ·) = ((a : K) • ·) := funext fun x ↦ (smul_eq_mul (a : K) x).symm
  rw [hfun, map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul μ a.ne_zero,
    normalizedAbsoluteValue_coe]
  congr 1
  push_cast
  rw [zpow_neg, inv_inv]

/-- Multiplying by a uniformizer `ϖ ∈ Kˣ` pushes any additive Haar measure `μ` on `K` forward to
`q • μ`. -/
theorem map_mul_left_addHaar_of_isUniformizer {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    map ((ϖ : K) * ·) μ = (Nat.card 𝓀[K] : ℝ≥0) • μ := by
  rw [map_units_mul_left_addHaar μ ϖ, (isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd, zpow_one]

/-- **Valuation-ring units preserve additive Haar measure.** Left multiplication by any `u ∈ 𝒪[K]ˣ`
leaves every additive Haar measure on `K` invariant. -/
@[simp, grind =]
theorem map_integerUnits_mul_left_addHaar (u : 𝒪[K]ˣ) :
    map (((u : 𝒪[K]) : K) * ·) μ = μ := by
  have hfun : (((u : 𝒪[K]) : K) * ·) = (((u : 𝒪[K]) : K) • ·) :=
    funext fun x ↦ (smul_eq_mul _ x).symm
  rw [hfun, map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul μ (by simp)]
  simp

/-- Lower Lebesgue change of variables on `K` under `x ↦ a * x` (`a ≠ 0`). -/
theorem lintegral_comp_mul_left_addHaar {a : K} (ha : a ≠ 0) (f : K → ℝ≥0∞) :
    ∫⁻ x, f (a * x) ∂μ = ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ≥0∞)⁻¹ * ∫⁻ x, f x ∂μ := by
  let e : K ≃ᵐ K := MeasurableEquiv.mulLeft₀ a ha
  have h := lintegral_map_equiv f e (μ := μ)
  simp only [e, MeasurableEquiv.coe_mulLeft₀] at h
  have he : (fun x : K ↦ a * x) = (a • ·) := funext fun x ↦ (smul_eq_mul a x).symm
  rw [he, map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul μ ha, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv] at h
  · exact h.symm
  · exact coe_normalizedAbsoluteValue_ne_zero ha

/-- Bochner integral change of variables on `K` under `x ↦ a * x` (`a ≠ 0`). -/
theorem integral_comp_mul_left_addHaar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : K} (ha : a ≠ 0) (f : K → F) :
    ∫ x, f (a * x) ∂μ = ((normalizedAbsoluteValue K a : ℝ)⁻¹) • ∫ x, f x ∂μ := by
  let e : K ≃ᵐ K := MeasurableEquiv.mulLeft₀ a ha
  have h := integral_map_equiv e f (μ := μ)
  simp only [e, MeasurableEquiv.coe_mulLeft₀] at h
  have he : (fun x : K ↦ a * x) = (a • ·) := funext fun x ↦ (smul_eq_mul a x).symm
  rw [he, map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul μ ha, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.coe_inv] at h
  exact h.symm

/-- Integrability on `K` is invariant under `x ↦ a * x` (`a ≠ 0`). -/
theorem integrable_comp_mul_left_addHaar_iff {F : Type*} [NormedAddCommGroup F] {a : K}
    (ha : a ≠ 0) {f : K → F} : Integrable (fun x ↦ f (a * x)) μ ↔ Integrable f μ := by
  have hfun : (fun x : K ↦ a * x) = (a • ·) := funext fun x ↦ (smul_eq_mul a x).symm
  have h0 := inv_ne_zero (coe_normalizedAbsoluteValue_ne_zero ha)
  refine (integrable_map_equiv (MeasurableEquiv.mulLeft₀ a ha) f).symm.trans ?_
  rw [MeasurableEquiv.coe_mulLeft₀, hfun, map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul μ ha]
  exact integrable_smul_measure (ENNReal.coe_ne_zero.2 h0) ENNReal.coe_ne_top

/-- For locally integrable `f` the integral of `f(x + t) - f(x)` is zero, also when `f` is not
integrable. If the difference is not integrable either, this holds by the convention that its
Bochner integral is zero. -/
theorem integral_comp_add_right_sub_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : K → F} (hf : LocallyIntegrable f μ) (t : K) :
    ∫ x, (f (x + t) - f x) ∂μ = 0 := by
  by_cases hi : Integrable (fun x ↦ f (x + t) - f x) μ
  swap
  · exact integral_undef hi
  -- The closed balls containing `t` are compact subgroups, and the integral over each is zero.
  let B (γ : ValueGroupWithZero K) : AddSubgroup K :=
    (valuation K).leAddSubgroup (γ ⊔ valuation K t)
  have hBc (γ : ValueGroupWithZero K) : IsCompact (B γ : Set K) := isCompact_leAddSubgroup K _
  have hzero (γ : ValueGroupWithZero K) : ∫ x in B γ, (f (x + t) - f x) ∂μ = 0 := by
    have htB : t ∈ B γ := Valuation.mem_leAddSubgroup_iff.2 le_sup_right
    have hfB := hf.integrableOn_isCompact (hBc γ)
    have hftB : IntegrableOn (fun x ↦ f (x + t)) (B γ) μ :=
      (hi.integrableOn.add hfB).congr (.of_forall fun x ↦ sub_add_cancel _ _)
    rw [integral_sub hftB hfB, sub_eq_zero]
    simpa only [add_comm t] using setIntegral_add_left_eq_self_of_mem (μ := μ) (H := B γ) f htB
  -- The balls exhaust `K`.
  have hU : ⋃ γ, (B γ : Set K) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2
      ⟨valuation K x, Valuation.mem_leAddSubgroup_iff.2 le_sup_left⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := μ) (fun γ ↦ (hBc γ).measurableSet)
    (fun _ _ h _ hx ↦ Valuation.mem_leAddSubgroup_iff.2
      ((Valuation.mem_leAddSubgroup_iff.1 hx).trans (sup_le_sup_right h _))) hi.integrableOn
  simp only [hzero, hU, setIntegral_univ] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Scaling

end MeasureTheory.Measure

/-! ### The scaling law on `ι → K` -/

namespace MeasureTheory.Measure

open TauCeti

variable {K ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (ι → K)] [BorelSpace (ι → K)]

/-- **The scaling law for Haar measure.** If the determinant of a square matrix `A` over `𝒪[K]`
is associated to `ϖ ^ k` for a uniformizer `ϖ`, then for every additive Haar measure `μ`
on `ι → K` and every set `s`, `μ (A '' s) = q ^ (-k) * μ s`, where `q = Nat.card 𝓀[K]`. This is
the nonarchimedean analogue of `MeasureTheory.Measure.addHaar_image_linearMap`, and the case of
an integral matrix of `MeasureTheory.distribHaarChar_eq_normalizedAbsoluteValue_det`. -/
theorem addHaar_image_mulVec (μ : Measure (ι → K)) [μ.IsAddHaarMeasure]
    {A : Matrix ι ι 𝒪[K]} {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {k : ℕ}
    (hk : Associated A.det (ϖ ^ k)) (s : Set (ι → K)) :
    μ ((A.map (algebraMap 𝒪[K] K)).mulVec '' s) = 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k * μ s := by
  obtain ⟨u, hu⟩ := hk
  have hdet : (A.map (algebraMap 𝒪[K] K)).det = (A.det : K) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Algebra.algebraMap_ofSubsemiring_apply]
  -- The determinant of `A` has absolute value `q ^ (-k)`, the unit `u` having absolute value one.
  have habs : normalizedAbsoluteValue K (A.det : K) = ((Nat.card 𝓀[K] : ℚ≥0) ^ k)⁻¹ := by
    have h := congrArg (fun x : 𝒪[K] ↦ normalizedAbsoluteValue K (x : K)) hu
    simpa [map_mul, map_pow, normalizedAbsoluteValue_irreducible hϖ] using h
  have hne : (A.map (algebraMap 𝒪[K] K)).det ≠ 0 := by
    rw [hdet, ← (normalizedAbsoluteValue K).ne_zero_iff, habs]
    exact inv_ne_zero (pow_ne_zero _ (by exact_mod_cast natCard_residueField_pos.ne'))
  -- The image under `A` is the translate by the corresponding element of `GL ι K`.
  have himage : (A.map (algebraMap 𝒪[K] K)).mulVec '' s =
      Matrix.GeneralLinearGroup.mkOfDetNeZero _ hne • s := by
    have hg : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hne • · : (ι → K) → ι → K) =
        (A.map (algebraMap 𝒪[K] K)).mulVec := by
      ext x : 1
      rw [Units.smul_def, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.smul_eq_mulVec]
    rw [← Set.image_smul, hg]
  rw [himage, ← distribHaarChar_mul, distribHaarChar_eq_normalizedAbsoluteValue_det,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, hdet, habs]
  push_cast
  rw [one_div]

end MeasureTheory.Measure
