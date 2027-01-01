/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Fundamental domains for the rational adeles adapted to a finite level

Let `𝔸 = ℝ × 𝔸_f` be the adele ring of `ℚ`, with finite adeles formed over `ℤ`, and let `m` be a
positive integer. The set `[0, m) × m Ô` contains exactly one point of every coset of `ℚ` in `𝔸`.
For `m = 1` this is the standard fundamental domain, which
`TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.FundamentalDomain` treats for the finite adeles
over `𝓞 ℚ`.

A function on `𝔸 / ℚ` which is locally constant in the finite variable is invariant under `m Ô` for
some `m`. Its mean over `𝔸 / ℚ` is then the mean over `[0, m)` of its restriction to `ℝ`. This is
how adelic Fourier coefficients become classical ones.

## Main definitions

* `TauCeti.GlobalNumberFields.ratLevelDomain m`: the set `[0, m) × m Ô`.

## Main results

* `TauCeti.GlobalNumberFields.existsUnique_algebraMap_add_mem_ratLevelDomain`: it is a set of
  representatives for `𝔸 / ℚ`.
* `TauCeti.GlobalNumberFields.setAverage_ratLevelDomain`: the mean over it of a function of the real
  component is a mean over `[0, m]`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory MeasureTheory.Measure
  NumberField

namespace TauCeti.GlobalNumberFields

/-- The subset `[0, m) × m Ô` of the adele ring `ℝ × 𝔸_f` of `ℚ`, for a nonzero integer `m`. The
condition `a ∈ m Ô` on the finite part is stated as `m⁻¹ a ∈ Ô`. -/
def ratLevelDomain (m : ℤ) : Set (AdeleRing ℤ ℚ) :=
  AdeleRing.ratEquiv ⁻¹' (Set.Ico 0 (m : ℝ) ×ˢ
    {b | algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ})

/-- Membership in `[0, m) × m Ô`. -/
@[simp]
theorem mem_ratLevelDomain_iff {m : ℤ} {a : AdeleRing ℤ ℚ} :
    a ∈ ratLevelDomain m ↔ AdeleRing.ratRealComponent a ∈ Set.Ico 0 (m : ℝ) ∧
      algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * a.2 ∈ integralAdeles ℤ ℚ := by
  simp only [ratLevelDomain, Set.mem_preimage, Set.mem_prod, AdeleRing.ratEquiv_fst,
    AdeleRing.ratEquiv_snd, Set.mem_ofPred_eq]

private theorem isOpen_levelSet (m : ℤ) :
    IsOpen {b | algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ} :=
  (isOpen_integralAdeles ℤ ℚ).preimage (continuous_const_mul _)

/-- The set `[0, m) × m Ô` is Borel measurable. -/
theorem measurableSet_ratLevelDomain (m : ℤ) : MeasurableSet (ratLevelDomain m) :=
  AdeleRing.continuous_ratEquiv.measurable
    (measurableSet_Ico.prod (isOpen_levelSet m).measurableSet)

private theorem isCompact_levelSet {m : ℤ} (hm : m ≠ 0) :
    IsCompact {b | algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ} := by
  have hm' : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) m * algebraMap ℚ _ (m : ℚ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by exact_mod_cast hm), map_one]
  convert (isCompact_integralAdeles (R := ℤ) (K := ℚ)).image
    (continuous_const_mul (algebraMap ℚ (FiniteAdeleRing ℤ ℚ) m)) using 1
  ext b
  refine ⟨fun hb ↦ ⟨_, hb, by simp only [← mul_assoc, hm', one_mul]⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  beta_reduce
  rwa [Set.mem_ofPred_eq, ← mul_assoc, mul_comm (algebraMap ℚ _ _), hm', one_mul]

private theorem algebraMap_add_mem_ratLevelDomain_iff {m : ℤ} {a : AdeleRing ℤ ℚ} {q : ℚ} :
    algebraMap ℚ (AdeleRing ℤ ℚ) q + a ∈ ratLevelDomain m ↔
      (q : ℝ) + AdeleRing.ratRealComponent a ∈ Set.Ico 0 (m : ℝ) ∧
        algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((m : ℚ)⁻¹ * q) +
          algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * a.2 ∈ integralAdeles ℤ ℚ := by
  rw [mem_ratLevelDomain_iff, map_add, RingHom.map_rat_algebraMap, eq_ratCast, map_mul,
    ← mul_add, ← AdeleRing.ratEquiv_snd, map_add, Prod.snd_add, AdeleRing.ratEquiv_algebraMap,
    AdeleRing.ratEquiv_snd]

/-- **The set `[0, m) × m Ô` is a set of representatives for `𝔸 / ℚ`**: for `m > 0` every adele has
exactly one rational translate in it. -/
theorem existsUnique_algebraMap_add_mem_ratLevelDomain {m : ℤ} (hm : 0 < m) (a : AdeleRing ℤ ℚ) :
    ∃! q : ℚ, algebraMap ℚ (AdeleRing ℤ ℚ) q + a ∈ ratLevelDomain m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [algebraMap_add_mem_ratLevelDomain_iff]
  refine existsUnique_of_exists_of_unique ?_ fun q q' hq hq' ↦ ?_
  · -- Approximate `m⁻¹ a` at the finite places by `q₀ ∈ ℚ`, then correct by an integer.
    obtain ⟨q₀, hq₀⟩ := exists_forall_sub_algebraMap_mem_adicCompletionIntegers
      (algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * a.2)
    replace hq₀ : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * a.2 -
        algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q₀ ∈ integralAdeles ℤ ℚ := mem_integralAdeles.2 hq₀
    set r : ℝ := AdeleRing.ratRealComponent a
    set n : ℤ := ⌊r / m - q₀⌋ with hn
    refine ⟨-(m * (q₀ + n)), ?_, ?_⟩
    · have hfract : ((-(m * (q₀ + n)) : ℚ) : ℝ) + r = m * Int.fract (r / m - q₀) := by
        rw [← Int.self_sub_floor, ← hn]
        push_cast
        field_simp
        ring
      rw [hfract]
      exact ⟨mul_nonneg hm'.le (Int.fract_nonneg _),
        mul_lt_of_lt_one_right hm' (Int.fract_lt_one _)⟩
    · have hint : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (n : ℚ) ∈ integralAdeles ℤ ℚ :=
        (algebraMap_mem_integralAdeles_iff _).2 ⟨n, by simp⟩
      convert sub_mem hq₀ hint using 1
      rw [mul_neg, inv_mul_cancel_left₀ hmQ, map_neg, map_add]
      ring
  · -- Two such translates differ by an integral multiple of `m` of absolute value less than `m`.
    have hsub := sub_mem hq.2 hq'.2
    rw [add_sub_add_right_eq_sub, ← map_sub, ← mul_sub, algebraMap_mem_integralAdeles_iff] at hsub
    obtain ⟨n, hn⟩ := hsub
    have hqn : q - q' = m * n := by
      rw [eq_inv_mul_iff_mul_eq₀ hmQ] at hn
      simpa using hn.symm
    have hqn' : (q : ℝ) - q' = m * n := by exact_mod_cast hqn
    have hlt : |(m : ℝ) * n| < m * 1 := by
      rw [← hqn', abs_lt]
      constructor <;> linarith [hq.1.1, hq.1.2, hq'.1.1, hq'.1.2]
    rw [abs_mul, abs_of_pos hm', mul_lt_mul_iff_right₀ hm'] at hlt
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rwa [hn0, Int.cast_zero, mul_zero, sub_eq_zero] at hqn

/-- **Means over `[0, m) × m Ô`.** For every additive Haar measure of `𝔸`, the mean over
`[0, m) × m Ô` of a function of the real component is its mean over `[0, m]`. -/
theorem setAverage_ratLevelDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℤ}
    (hm : 0 < m) (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] (F : ℝ → E) :
    ⨍ a in ratLevelDomain m, F (AdeleRing.ratRealComponent a) ∂μ = ⨍ t in (0 : ℝ)..m, F t := by
  let e : AdeleRing ℤ ℚ ≃ₜ ℝ × FiniteAdeleRing ℤ ℚ :=
    { AdeleRing.ratEquiv.toEquiv with
      continuous_toFun := AdeleRing.continuous_ratEquiv
      continuous_invFun := AdeleRing.continuous_ratEquiv_symm }
  let ν : Measure (FiniteAdeleRing ℤ ℚ) := addHaar
  set T : Set (FiniteAdeleRing ℤ ℚ) :=
    {b | algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ}
  -- The Haar measure of `𝔸` is a multiple of the product measure on `ℝ × 𝔸_f`.
  have : (μ.map e).IsAddHaarMeasure :=
    AdeleRing.ratEquiv.toAddEquiv.isAddHaarMeasure_map μ AdeleRing.continuous_ratEquiv
      AdeleRing.continuous_ratEquiv_symm
  have hmap := (isAddLeftInvariant_eq_smul (μ.map e) ((volume : Measure ℝ).prod ν)).trans
    (ENNReal.smul_def _ _)
  have hT : ν.real T ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨((isOpen_levelSet m).measure_pos ν ⟨0, by simp [zero_mem]⟩).ne',
      (isCompact_levelSet hm.ne').measure_lt_top.ne⟩
  calc ⨍ a in ratLevelDomain m, F (AdeleRing.ratRealComponent a) ∂μ
      = ⨍ a in e ⁻¹' (Set.Ico 0 (m : ℝ) ×ˢ T), F (e a).1 ∂μ := by
        simp only [ratLevelDomain, ← AdeleRing.ratEquiv_fst]
        -- `e` is the map `AdeleRing.ratEquiv`, packaged as a homeomorphism.
        rfl
    _ = ⨍ p in Set.Ico 0 (m : ℝ) ×ˢ T, F p.1 ∂(volume : Measure ℝ).prod ν :=
        setAverage_comp_preimage_of_map_eq_smul (e := e.toMeasurableEquiv) hmap
          (ENNReal.coe_ne_zero.2 (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne')
          ENNReal.coe_ne_top (fun p ↦ F p.1) _
    _ = ⨍ t in Set.Ico 0 (m : ℝ), F t := by
        rw [setAverage_eq, setAverage_eq, ← prod_restrict, integral_fun_fst,
          measureReal_restrict_apply_univ, measureReal_prod_prod, smul_smul, mul_inv, mul_assoc,
          inv_mul_cancel₀ hT, mul_one]
    _ = ⨍ t in (0 : ℝ)..m, F t := by
        rw [Set.uIoc_of_le (by exact_mod_cast hm.le)]
        exact setAverage_congr Ico_ae_eq_Ioc

end TauCeti.GlobalNumberFields
