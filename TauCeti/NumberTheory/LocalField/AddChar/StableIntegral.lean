/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.LocalField.AddChar.Conductor
public import TauCeti.NumberTheory.LocalField.CoordinateBox
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.AddChar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stable integrals over a nonarchimedean local field

Let `F` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `F` with
conductor exponent `ν`, and `i` a coordinate of `F^ι`. Let `L` be a subgroup of `F^ι` and `f` an
integrable function on `L`. For `m : ℤ` let `P ^ m = {a | valuation F a ≤ uniformizer F ^ m}`.
Suppose that the matrices `1 + eᵢ ᵗc`, `x ↦ x + (c ⬝ x) eᵢ`, for `c` in the box `(P ^ r)^ι`, have
determinant of absolute value `1` and preserve `L` and `f`. Then the oscillatory integral of
`ψ (xᵢ) f x` over `L` only sees the points of `L` in the box `(P ^ (-ν - r))^ι`. In particular, for
a continuous `f` and compact `L`, the integrals over large `L` are all equal, although `f` need not
be integrable on `F^ι`: their common value is the *stable integral* of `ψ (xᵢ) f x`.

The proof substitutes `x + (c ⬝ x) eᵢ` for `x`, which multiplies the integrand by `ψ (c ⬝ x)`, and
averages over `c`.

## Main results

* `TauCeti.setIntegral_valuationBox_addChar_dotProduct`: the integral of `y ↦ ψ (y ⬝ x)` over a box.
* `TauCeti.setIntegral_addChar_mul_eq_setIntegral_inter`: stability of oscillatory integrals.

## References

* E. Lapid, Z. Mao, *A conjecture on Whittaker–Fourier coefficients of cusp forms*, J. Number
  Theory 146 (2015), 448–505, §2 (stable integrals over unipotent groups).
-/

public section

open Filter Matrix Matrix.GeneralLinearGroup MeasureTheory Topology ValuativeRel

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure (ι → F)) [μ.IsAddHaarMeasure]

omit [DecidableEq ι] in
/-- The integral of `y ↦ ψ (y ⬝ᵥ x)` over the box `(P ^ r)^ι` is the volume of the box if `x` lies
in the dual box `(P ^ (-ν(ψ) - r))^ι`, and zero otherwise. -/
theorem setIntegral_valuationBox_addChar_dotProduct {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) (r : ℤ) (x : ι → F) :
    ∫ y in (valuationBox F ι r : Set (ι → F)), (ψ (y ⬝ᵥ x) : ℂ) ∂μ =
      (valuationBox F ι (-ψ.conductorExponent - r) : Set (ι → F)).indicator
        (fun _ ↦ (μ.real (valuationBox F ι r) : ℂ)) x := by
  set U := valuationBox F ι r
  have hUm : MeasurableSet (U : Set (ι → F)) := (isOpen_valuationBox r).measurableSet
  have hU : (U.characterAnnihilator ψ⁻¹ (dotProductBilin F F) : Set (ι → F)) =
      valuationBox F ι (-ψ.conductorExponent - r) := by
    ext y
    simpa [U, AddSubgroup.mem_characterAnnihilator, AddChar.map_neg_eq_inv] using
      AddChar.forall_dotProduct_eq_one_iff_forall_valuation_le
        (AddChar.setOf_eq_one_mem_nhds_zero hψ) hψ1 r y
  -- the integral is the Fourier transform of the indicator of the box, for the character `ψ⁻¹`
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ⁻¹ μ
    (dotProductBilin F F) hUm (1 : ℂ)) x
  have hpt (y : ι → F) : (U : Set (ι → F)).indicator (fun y ↦ (ψ (y ⬝ᵥ x) : ℂ)) y =
      ψ (x ⬝ᵥ y) • (U : Set (ι → F)).indicator (fun _ ↦ (1 : ℂ)) y := by
    rw [dotProduct_comm x, ← Set.indicator_const_smul_apply]
    exact Set.indicator_eq_indicator Iff.rfl (by rw [Circle.smul_def, smul_eq_mul, mul_one])
  rw [hU, VectorFourier.fourierIntegral_inv_dotProductBilin] at h
  rw [← integral_indicator hUm, integral_congr_ae (.of_forall hpt), h]
  simp only [Complex.real_smul, mul_one]

/-- **Stability of oscillatory integrals.** Let `f` be integrable on the subgroup `L`. Suppose that
for all `c ∈ (P ^ r)^ι` the linear map `x ↦ x + (c ⬝ᵥ x) eᵢ` is given by a matrix `g` with
`|det g| = 1`, which preserves `L` and the values of `f` on `L`. Then the integral of `ψ (xᵢ) f x`
over `L` is the integral over the intersection of `L` with the box `(P ^ (-ν(ψ) - r))^ι`. -/
theorem setIntegral_addChar_mul_eq_setIntegral_inter {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) (i : ι) (r : ℤ) {L : AddSubgroup (ι → F)} (hL : MeasurableSet (L : Set (ι → F)))
    {f : (ι → F) → ℂ} (hf : IntegrableOn f L μ)
    (h : ∀ c ∈ valuationBox F ι r, ∃ g : GL ι F, absDet g = 1 ∧
      (∀ x, g • x = x + Pi.single (M := fun _ ↦ F) i (c ⬝ᵥ x)) ∧ (∀ x, g • x ∈ L ↔ x ∈ L) ∧
        ∀ x ∈ L, f (g • x) = f x) :
    ∫ x in (L : Set (ι → F)), (ψ (x i) : ℂ) * f x ∂μ =
      ∫ x in (L ∩ valuationBox F ι (-ψ.conductorExponent - r) : Set (ι → F)),
        (ψ (x i) : ℂ) * f x ∂μ := by
  have hBm (m : ℤ) : MeasurableSet (valuationBox F ι m : Set (ι → F)) :=
    (isOpen_valuationBox m).measurableSet
  have hb : μ.real (valuationBox F ι r) ≠ 0 := by
    refine (ENNReal.toReal_pos ?_ (isCompact_valuationBox r).measure_lt_top.ne).ne'
    exact ((isOpen_valuationBox r).measure_pos μ ⟨0, zero_mem _⟩).ne'
  -- the substitution `x ↦ g • x`
  have hc : ∀ c ∈ valuationBox F ι r, ∫ x in (L : Set (ι → F)), (ψ (x i) : ℂ) * f x ∂μ =
      ∫ x in (L : Set (ι → F)), (ψ (c ⬝ᵥ x) : ℂ) * ((ψ (x i) : ℂ) * f x) ∂μ := by
    intro c hc
    obtain ⟨g, hg, hgx, hgL, hgf⟩ := h c hc
    have h1 := setIntegral_comp_smul_addHaar g μ (fun x ↦ (ψ (x i) : ℂ) * f x) L
    rw [show (g • ·) ⁻¹' (L : Set (ι → F)) = L from Set.ext hgL, ← absDet_apply, hg, inv_one,
      one_smul] at h1
    rw [← h1]
    refine setIntegral_congr_fun hL fun x hx ↦ ?_
    rw [hgf x hx]
    simp only [hgx, Pi.add_apply, Pi.single_eq_same, AddChar.map_add_eq_mul,
      Circle.coe_mul]
    ring
  have : IsFiniteMeasure (μ.restrict (valuationBox F ι r : Set (ι → F))) :=
    isFiniteMeasure_restrict.2 (isCompact_valuationBox r).measure_lt_top.ne
  have hint : Integrable (Function.uncurry fun c x : ι → F ↦
      (ψ (c ⬝ᵥ x) : ℂ) * ((ψ (x i) : ℂ) * f x))
      ((μ.restrict (valuationBox F ι r)).prod (μ.restrict L)) := by
    have hm1 : Continuous fun p : (ι → F) × (ι → F) ↦ (ψ (p.1 ⬝ᵥ p.2) : ℂ) := by fun_prop
    have hm2 : Continuous fun p : (ι → F) × (ι → F) ↦ (ψ (p.2 i) : ℂ) := by fun_prop
    exact ((hf.comp_snd _).bdd_mul (c := 1) hm2.aestronglyMeasurable (by simp)).bdd_mul (c := 1)
      hm1.aestronglyMeasurable (by simp)
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hb) ?_
  calc (μ.real (valuationBox F ι r) : ℂ) * ∫ x in (L : Set (ι → F)), (ψ (x i) : ℂ) * f x ∂μ
      = ∫ c in (valuationBox F ι r : Set (ι → F)),
          ∫ x in (L : Set (ι → F)), (ψ (c ⬝ᵥ x) : ℂ) * ((ψ (x i) : ℂ) * f x) ∂μ ∂μ := by
        rw [← setIntegral_congr_fun (hBm r) hc]
        simp
    _ = ∫ x in (L : Set (ι → F)), (valuationBox F ι (-ψ.conductorExponent - r) :
          Set (ι → F)).indicator (fun x ↦ (μ.real (valuationBox F ι r) : ℂ) *
            ((ψ (x i) : ℂ) * f x)) x ∂μ := by
        rw [integral_integral_swap hint]
        congr 1 with x
        rw [integral_mul_const, setIntegral_valuationBox_addChar_dotProduct μ hψ hψ1]
        by_cases hx : x ∈ valuationBox F ι (-ψ.conductorExponent - r) <;> simp [Set.indicator, hx]
    _ = _ := by
        rw [setIntegral_indicator (hBm _), integral_const_mul]

end TauCeti
