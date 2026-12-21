/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.SignCube
public import TauCeti.Probability.RandomSums.AngularProfile
public import TauCeti.Probability.RandomSums.Realization
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Probability.HasLawExists
import TauCeti.Analysis.Normed.Module.GaussianSum.Complex
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Circular random sums on sign cubes

The coordinate signs, regarded as vectors in the complex supremum-norm space of
functions on an `n`-dimensional sign cube, have Rademacher moment exactly `n`.
For a circular scalar law, the moment of the same synthesis divided by `n`
converges to the mean absolute real projection of one coefficient, at every
finite exponent at least one.

Consequently, a lower comparison multiplier valid for all complex Banach spaces
cannot exceed that mean projection. Testing only these finite sign-cube spaces
already imposes this restriction. The angular profile identity and the Banach-valued
law of large numbers handle unbounded coefficients with a finite moment directly.

With real coefficients of any law instead, the same synthesis has norm the `ℓ¹` norm of the
coefficients, so its first moment is `n` times the first absolute moment of the law. Comparing
the two growth rates gives `c * E|t| ≤ E|Re z|` for every lower multiplier `c` from real to
circular coefficients. For standard Gaussian coefficients the rates are `√(2 / π)` and
`1 / √π`, so `1 / √2` is the largest lower multiplier from real to circular Gaussian sums at
every finite exponent `p ≥ 1`; the comparison with this constant holds on every complex
normed space.

## Main results

* `TauCeti.tendsto_inv_mul_lawNorm_intCast_apply`: normalized circular moments on sign cubes.
* `TauCeti.mul_lintegral_enorm_le_integral_abs_re_of_forall_mul_lawNorm_le`: the obstruction
  to lower multipliers from real to circular coefficients.
* `TauCeti.forall_mul_lawNorm_gaussianReal_le_lawNorm_properComplexGaussianScalar_iff`: the
  optimal lower real-to-circular Gaussian comparison constant `1 / √2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 10–14 (comparison of circular coefficients with signs, and of real
  with circular Gaussian coefficients).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace TauCeti

variable {ν : Measure ℂ} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- For a circular law, the normalized moments of its coordinate-sign syntheses
converge to the mean absolute real projection of one coefficient. -/
theorem tendsto_inv_mul_lawNorm_intCast_apply (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hν : MemLp id p ν) (hs : SymmetricLaw ℂ id ν) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ *
      ν.lawNorm p (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)))
      atTop (𝓝 (ENNReal.ofReal (∫ z, |z.re| ∂ν))) := by
  obtain ⟨Ω, m, P, Z, hm, hZ, hi, hP⟩ := exists_iid ℕ ν
  have hmem (i : ℕ) : MemLp (Z i) p P := (hZ i).memLp hν
  have hid (i : ℕ) : IdentDistrib (Z i) (Z 0) P P := (hZ i).identDistrib (hZ 0)
  have hsym : SymmetricLaw ℂ (Z 0) P := hs.of_identDistrib ((hZ 0).identDistrib HasLaw.id)
  have hlim := tendsto_eLpNorm_angularProfile_average hp hp' (hmem 0)
    (fun _ _ hij ↦ hi.indepFun hij) hid hsym
  have hmean : (∫ ω, |(Z 0 ω).re| ∂P) = ∫ z, |z.re| ∂ν :=
    ((hZ 0).identDistrib HasLaw.id).comp
      (by fun_prop : Measurable fun z : ℂ ↦ |z.re|) |>.integral_eq
  rw [hmean] at hlim
  have heq (n : ℕ) : ν.lawNorm p
      (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) =
      eLpNorm (fun ω ↦ ∑ i : Fin n, Complex.angularProfile (Z i ω)) p P := by
    rw [← (hi.precomp Fin.val_injective).eLpNorm_sum_smul_eq_lawNorm
      (fun i : Fin n ↦ hZ i) p]
    exact eLpNorm_congr_norm_ae (by fun_prop)
      (Finset.aestronglyMeasurable_fun_sum _
        fun i _ ↦ (hmem i).angularProfile.aestronglyMeasurable)
      (.of_forall fun ω ↦ (norm_sum_angularProfile_eq_norm_sum_smul_intCast_apply
        (fun i : Fin n ↦ Z i ω)).symm)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [heq]
  have hsum : (fun ω ↦ (n : ℝ)⁻¹ •
      ∑ j ∈ Finset.range n, Complex.angularProfile (Z j ω)) =
      (n : ℝ)⁻¹ • (fun ω ↦ ∑ i : Fin n, Complex.angularProfile (Z i ω)) := by
    funext ω
    rw [Pi.smul_apply, Fin.sum_univ_eq_sum_range (fun j ↦ Complex.angularProfile (Z j ω))]
  rw [hsum]
  simpa only [← ofReal_norm, norm_inv, Real.norm_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn : 0 < (n : ℝ))] using
    eLpNorm_const_smul (n : ℝ)⁻¹
      (fun ω ↦ ∑ i : Fin n, Complex.angularProfile (Z i ω)) p P

/-- A lower circular-law comparison tested just on the complex coordinate-sign
families forces its multiplier to be at most the mean absolute real projection.
In particular, this bounds every multiplier valid on all complex Banach spaces. -/
theorem le_integral_abs_re_of_forall_mul_le_lawNorm_intCast_apply (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hν : MemLp id p ν) (hs : SymmetricLaw ℂ id ν) {a : ℝ≥0∞}
    (ha : ∀ n : ℕ, a * n ≤
      ν.lawNorm p (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ))) :
    a ≤ ENNReal.ofReal (∫ z, |z.re| ∂ν) := by
  apply ge_of_tendsto (tendsto_inv_mul_lawNorm_intCast_apply hp hp' hν hs)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    a = (n : ℝ≥0∞)⁻¹ * (a * n) := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hn0 (by simp), mul_one]
    _ ≤ (n : ℝ≥0∞)⁻¹ * ν.lawNorm p
        (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) := by
      gcongr
      exact ha n

/-- Any lower circular-to-sign multiplier that works for all finite families in the
complex sign-cube spaces is at most the mean absolute real projection of the circular law.
In particular this is necessary for a multiplier valid on all complex Banach spaces. -/
theorem le_integral_abs_re_of_forall_rademacherMoment_le_lawNorm
    {q : ℝ} (hq : 1 ≤ q) (hν : MemLp id (.ofReal q) ν)
    (hs : SymmetricLaw ℂ id ν) {C : ℝ≥0}
    (hC : ∀ (n : ℕ) (x : Fin n → (Fin n → ℤˣ) → ℂ),
      (C : ℝ≥0∞) * ENNReal.ofReal (rademacherMoment q x) ≤ ν.lawNorm (.ofReal q) x) :
    (C : ℝ) ≤ ∫ z, |z.re| ∂ν := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have h := le_integral_abs_re_of_forall_mul_le_lawNorm_intCast_apply
    (by simpa using ENNReal.ofReal_le_ofReal hq) ENNReal.ofReal_ne_top hν hs
    (a := C) fun n ↦ by
      simpa [rademacherMoment_intCast_apply_eq_card hq0] using
        hC n fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z : ℂ ↦ abs_nonneg z.re)).mp
    (by simpa only [ENNReal.ofReal_coe_nnreal] using h)

/-! ### Real coefficients against circular coefficients -/

section Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With real coefficients of a probability law `μ`, the first moment of the complex
coordinate-sign synthesis is the number of coordinates times the first absolute moment of
`μ`, finite or not. -/
@[simp] theorem _root_.MeasureTheory.Measure.lawNorm_one_intCast_apply
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.lawNorm 1 (fun i (ε : ι → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) =
      Fintype.card ι * ∫⁻ t, ‖t‖ₑ ∂μ := by
  have hnorm (z : ι → ℝ) :
      ‖∑ i, z i • (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℂ))‖ₑ = ∑ i, ‖z i‖ₑ := by
    rw [← ofReal_norm, norm_sum_real_smul_intCast_apply,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg (z i)]
    simp only [Real.eNorm_eq_ofReal_abs]
  rw [Measure.lawNorm_def,
    eLpNorm_one_eq_lintegral_eNorm (by fun_prop : StronglyMeasurable _).aestronglyMeasurable]
  simp_rw [hnorm]
  rw [lintegral_finsetSum _ fun i _ ↦ (measurable_pi_apply i).eNorm]
  simp_rw [(measurePreserving_eval (fun _ : ι ↦ μ) _).lintegral_comp measurable_eNorm]
  simp

/-- A lower multiplier from real coefficients of law `μ` to circular coefficients of law `ν`,
tested only on the complex coordinate-sign families, satisfies `c * E|t| ≤ E|Re z|`, where
`t` has law `μ` and `z` has law `ν`. In particular this inequality holds for every such
multiplier valid on all complex Banach spaces. -/
theorem mul_lintegral_enorm_le_integral_abs_re_of_forall_mul_lawNorm_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hν : MemLp id p ν) (hs : SymmetricLaw ℂ id ν) {c : ℝ≥0∞}
    (hc : ∀ n : ℕ, c * μ.lawNorm p (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) ≤
      ν.lawNorm p (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ))) :
    c * ∫⁻ t, ‖t‖ₑ ∂μ ≤ ENNReal.ofReal (∫ z, |z.re| ∂ν) := by
  refine le_integral_abs_re_of_forall_mul_le_lawNorm_intCast_apply hp hp' hν hs fun n ↦ ?_
  calc
    c * (∫⁻ t, ‖t‖ₑ ∂μ) * n = c * μ.lawNorm 1 (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) := by
      rw [μ.lawNorm_one_intCast_apply, Fintype.card_fin, mul_assoc, mul_comm (∫⁻ t, ‖t‖ₑ ∂μ)]
    _ ≤ c * μ.lawNorm p (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) := by
      gcongr
      exact Measure.lawNorm_mono_exponent hp _
    _ ≤ _ := hc n

end Real

/-! ### Real against circular Gaussian coefficients -/

section Gaussian

open Probability Real

universe u

/-- **Optimal lower real-to-circular Gaussian comparison.** Fix a finite exponent `p ≥ 1`.
A multiplier `c ≥ 0` satisfies `c * Gₚ(x) ≤ Γₚ(x)` for every finite family `x` in every complex
normed space, where `Gₚ` and `Γₚ` are the moment norms of the sums with independent real
standard and standard circular Gaussian coefficients, exactly when `c ≤ 1 / √2`.

Sufficiency is the comparison `Gₚ ≤ √2 Γₚ`. For necessity, on the complex coordinate-sign
families the real Gaussian norm is at least the number of coordinates times `√(2 / π)`,
while the circular Gaussian norm divided by that number tends to `1 / √π`. -/
theorem forall_mul_lawNorm_gaussianReal_le_lawNorm_properComplexGaussianScalar_iff
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (c : ℝ≥0) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (x : Fin n → E),
      c * (gaussianReal 0 1).lawNorm p x ≤ properComplexGaussianScalar.lawNorm p x) ↔
      (c : ℝ) ≤ (√2)⁻¹ := by
  constructor
  · intro h
    have hγ := Measure.isStandardGaussianLaw_properComplexGaussianScalar
    -- Test on the coordinate-sign families, lifted to the universe of the statement. The real
    -- module structure of the lift is the restriction of its complex one up to defeq.
    have hc (n : ℕ) : (c : ℝ≥0∞) * (gaussianReal 0 1).lawNorm p
        (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) ≤ properComplexGaussianScalar.lawNorm p
        (fun i (ε : Fin n → ℤˣ) ↦ ((ε i : ℤ) : ℂ)) := by
      rw [← LinearIsometry.lawNorm_comp
          (LinearIsometryEquiv.ulift.{_, _, u} ℝ ((Fin n → ℤˣ) → ℂ)).symm.toLinearIsometry,
        ← LinearIsometry.lawNorm_comp
          (LinearIsometryEquiv.ulift.{_, _, u} ℂ ((Fin n → ℤˣ) → ℂ)).symm.toLinearIsometry]
      exact h _ n _
    have key := mul_lintegral_enorm_le_integral_abs_re_of_forall_mul_lawNorm_le hp hp'
      (hγ.memLp_id hp') hγ.symmetricLaw hc
    -- The first absolute moments of the two scalar laws.
    have hg : ∫⁻ t, ‖t‖ₑ ∂gaussianReal 0 1 = ENNReal.ofReal (√2 / √π) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (f := fun t : ℝ ↦ t)
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)]
      simp [Real.norm_eq_abs, integral_abs_gaussianReal, Real.sqrt_div' _ pi_pos.le]
    rw [hg, show ∫ z, |z.re| ∂properComplexGaussianScalar = 1 / √π by
        simpa using Complex.integral_abs_re_mul_properComplexGaussianScalar 1,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by positivity)] at key
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact key
  · intro hc E _ _ n x
    calc
      (c : ℝ≥0∞) * (gaussianReal 0 1).lawNorm p x ≤ ENNReal.ofReal (√2)⁻¹ *
          (ENNReal.ofReal √2 * properComplexGaussianScalar.lawNorm p x) := by
        gcongr
        · rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hc
        · simpa only [Measure.lawNorm_def] using eLpNorm_realGaussianSum_le_sqrt_two_mul x hp
      _ = properComplexGaussianScalar.lawNorm p x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

end Gaussian

end TauCeti
