/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Operator.RBounded.Integral
public import TauCeti.MeasureTheory.Function.Lp.Operator.Orbit
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Coefficients.UnitLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.DualNorming
import TauCeti.Analysis.Normed.Module.TypeCotype.Duality
import TauCeti.Analysis.Normed.Operator.RBounded.BoundedWeight
import TauCeti.Analysis.Normed.Operator.RBounded.TypeCotype
import TauCeti.Data.ENNReal.Holder.Split
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Factorization
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.IntegralPairing
import TauCeti.Probability.RandomSums.Norm.Integral
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Integral means of operator fields under type and cotype

Let `u` be a unit probability law on `𝕜 = ℝ` or `ℂ`, such as uniform signs or phases, let `r` and
`s` be conjugate exponents and let `A` be a field of bounded operators `X →L[𝕜] Y` on a measure
space. The integral means of `A` against weights in the unit ball of `Lˢ` are the operators
`T x = ∫ φ(t) • A(t) x dμ(t)` with `‖φ‖_s ≤ 1` (`TauCeti.RBounded.integralMeans`). This file bounds
their R-bound, that is, the family bound for `u` at second moments, by an `Lʳ` norm of the field.
The constants depend on `u`, the exponents and the spaces, but not on the field or its measure.

* `TauCeti.RBounded.exists_familyBound_integralMeans_le_mul_eLpNorm_norm`: if `X` has cotype `q` and
  `Y` has type `p`, and either `1 / p < 1 / q + 1 / r` or `p = 1`, `q = r = 2`, then the R-bound is
  at most `C ‖t ↦ ‖A(t)‖‖_r`.
* `TauCeti.RBounded.exists_familyBound_integralMeans_le_mul`: if `Y` has type `p > 1`, and either
  `1 ≤ r < p` or `r = p = 2`, then the R-bound is at most `C B` whenever `‖t ↦ A(t) x‖_r ≤ B ‖x‖`
  for every `x`. No integrability of the operator norms is needed, and `C` does not depend on `X`.
  For Banach spaces `B` can be the norm of the orbit map `X → Lʳ(μ; Y)`
  (`TauCeti.RBounded.exists_familyBound_integralMeans_le_mul_eNorm_orbitLpCLM`).
* `TauCeti.RBounded.exists_familyBound_le_mul_eNorm_of_forall_eq_integral_smul`: the second bound
  holds more generally for the means `T x = ∫ φ(t) • (D x)(t) dμ(t)` of a bounded operator
  `D : X → Lʳ(μ; Y)`, which need not come from a field of operators.
* `TauCeti.RBounded.familyBound_integralMeans_le_tau_mul_cot`: if `X` has cotype `2` and `Y` has
  type `2`, then for all conjugate `r` and `s`, including `r = ∞`, the R-bound is at most `C B`
  whenever `‖t ↦ A(t) x‖_r ≤ B ‖x‖` for every `x`, where `C` is the product of the type and cotype
  constants.

In the second result `r = 1` means bounded weights, and then the norm of `D` bounds the family of
means up to a comparison of moments
(`TauCeti.RBounded.familyBound_le_mul_eNorm_of_forall_eq_integral_smul`). In the other cases with
`p > 1` it suffices to pair the means `Tᵢ xᵢ` with a tuple of functionals `gᵢ` on `Y`
(`TauCeti.TypeCotype.exists_forall_lawNorm_le_mul_of_tau_lt_top`). At each `t` the pairing
`∑ i, φᵢ(t) gᵢ(A(t) xᵢ)` is at most a product of two random norms, and Hölder's inequality in `t`
applies (`MeasureTheory.Measure.IsUnitLaw.enorm_sum_apply_integral_smul_le` and
`MeasureTheory.Measure.IsUnitLaw.enorm_sum_apply_integral_mul_smul_le`). For the second result
these are the norms of `(A(t) xᵢ)ᵢ` and `(φᵢ(t) gᵢ)ᵢ`, of orders `r` and `s`. By Fubini's theorem
the first one has `Lʳ` norm at most `B` times the random norm of the `xᵢ`. Since the dual of `Y` has
cotype `p'`, the second one is controlled in `Lˢ` by the random norm of the `gᵢ`
(`TauCeti.TypeCotype.exists_eLpNorm_lawNorm_smul_le`). For the first result split
`φᵢ = χᵢ ψᵢ` with `χᵢ ∈ Lᶜ`, `ψᵢ ∈ Lᵇ` and `1 / b + 1 / c = 1 / s`, where `b > q` or `b = ∞`, and
`c > p'` or `c = ∞`, and use the cotype of `X` for the `ψᵢ xᵢ` and that of the dual of `Y` for the
`χᵢ gᵢ`. For `p = 1` one has `s > q` or `s = q = 2`, and Minkowski's integral inequality reduces the
first result to the cotype of `X`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 8.5.12, Corollary 8.5.13 and Remark 8.5.15, pp. 225–229.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

universe v w

variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {u : Measure 𝕜} [IsProbabilityMeasure u] {p q r s : ℝ≥0∞}

section Dual

variable (s) in
/-- The conditions on the exponents in the second bound force `p > 1`. -/
private theorem one_lt_of_lt_or_eq_two [r.HolderConjugate s] (hr : r < p ∨ (r = 2 ∧ p = 2)) :
    1 < p := by
  rcases hr with h | ⟨-, rfl⟩
  exacts [(ENNReal.HolderConjugate.one_le r s).trans_lt h, ENNReal.one_lt_two]

/-- The dual of `Y` has cotype `p'`, and `s > p'` if `r < p` and `s = p' = 2` if `r = p = 2`. -/
private theorem cotype_dual_of_type [r.HolderConjugate s] (hu : IsUnitLaw u)
    (ht : TypeCotype.tau Y u p p < ∞) (hr : r < p ∨ (r = 2 ∧ p = 2)) :
    (1 ≤ p.conjExponent ∧ p.conjExponent < s ∧
        TypeCotype.cot (StrongDual 𝕜 Y) u p.conjExponent p.conjExponent < ∞) ∨
      s = ∞ ∨ (s = 2 ∧ TypeCotype.cot (StrongDual 𝕜 Y) u 2 2 < ∞) := by
  have hp : 1 < p := one_lt_of_lt_or_eq_two s hr
  rcases hr with h | ⟨rfl, rfl⟩
  · have : p.HolderConjugate p.conjExponent := .conjExponent hp.le
    refine .inl ⟨ENNReal.HolderConjugate.one_le _ p, ?_, hu.cot_dual_lt_top ht⟩
    by_contra! hs
    have h₁ := ENNReal.add_lt_add_of_lt_of_le
      (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero p.conjExponent p))
      (ENNReal.inv_lt_inv.2 h) (ENNReal.inv_le_inv.2 hs)
    rw [ENNReal.HolderConjugate.inv_add_inv_eq_one p p.conjExponent,
      ENNReal.HolderConjugate.inv_add_inv_eq_one r s] at h₁
    exact h₁.false
  · exact .inr (.inr ⟨ENNReal.HolderConjugate.unique 2 s 2, hu.cot_dual_lt_top ht⟩)

end Dual

variable [NormedSpace ℝ Y]

section Strong

variable (Y) in
/-- **Integral means along an operator into `Lʳ`.** Let `u` be a unit probability law, let `Y` have
finite type constant for `u` at `p`, and let `r` and `s` be conjugate exponents with `r < p` or
`r = p = 2`, so that `p > 1`. Then there is a finite constant `C` such that for all normed spaces
`X`, measures `μ` and bounded operators `D : X → Lʳ(μ; Y)`, every family of means
`F x = ∫ φ(t) • (D x)(t) dμ(t)` with `‖φ‖_s ≤ 1` has family bound at most `C ‖D‖` at second
moments. -/
theorem exists_familyBound_le_mul_eNorm_of_forall_eq_integral_smul [Fact (1 ≤ r)]
    [r.HolderConjugate s] (hu : IsUnitLaw u) (ht : TypeCotype.tau Y u p p < ∞)
    (hr : r < p ∨ (r = 2 ∧ p = 2)) :
    ∃ C : ℝ≥0, ∀ {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Ω : Type w}
      [MeasurableSpace Ω] {μ : Measure Ω} (D : X →L[𝕜] Lp Y r μ) {T : Set (X →L[𝕜] Y)},
      (∀ F ∈ T, ∃ φ : Ω → 𝕜, eLpNorm φ s μ ≤ 1 ∧ ∀ x, F x = ∫ t, φ t • D x t ∂μ) →
        familyBound u 2 2 T ≤ C * ‖D‖ₑ := by
  have hp : 1 < p := one_lt_of_lt_or_eq_two s hr
  rcases (Fact.out : 1 ≤ r).eq_or_lt with rfl | hr₁
  · -- For `r = 1` the weights are bounded, and only a comparison of moments on `Y` is needed.
    obtain rfl : s = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one s 1).2 rfl
    obtain ⟨K, hK⟩ := hu.exists_forall_momentBound (p := 2) ENNReal.ofNat_ne_top one_ne_zero
    refine ⟨K, fun {X _ _ Ω _ μ} D T hT ↦ familyBound_le_mul_eNorm_of_forall_eq_integral_smul
      hu.symmetricLaw one_le_two (hK Y) D fun F hF ↦ ?_⟩
    obtain ⟨φ, hφ, hF⟩ := hT F hF
    refine ⟨φ, ?_, hF⟩
    rw [eLpNorm_exponent_top (aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hφ))] at hφ
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := μ)] with t ht
    simpa [← ofReal_norm] using ht.trans hφ
  have hr' : r ≠ ∞ := by
    rcases hr with h | ⟨rfl, -⟩
    exacts [h.ne_top, ENNReal.ofNat_ne_top]
  have hs' : s ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one s r).2 hr₁.ne'
  obtain ⟨C, hC⟩ := TypeCotype.exists_eLpNorm_lawNorm_smul_le.{0, w} (StrongDual 𝕜 Y)
    (a := s) hu hs' (cotype_dual_of_type (s := s) hu ht hr)
  obtain ⟨K, hK⟩ := TypeCotype.exists_forall_lawNorm_le_mul_of_tau_lt_top (E := Y) (q := 2)
    (r := 2) hu hp (one_pos.trans hp).ne' ht ENNReal.one_lt_two ENNReal.ofNat_ne_top
  obtain ⟨M, hM⟩ := hu.exists_forall_momentBound hr' two_ne_zero
  refine ⟨K * C * M, fun {X _ _ Ω _ μ} D T hT ↦ familyBound_le_of_forall fun k F hF x ↦ ?_⟩
  choose φ hφ hFφ using fun i ↦ hT (F i) (hF i)
  have hφm (i : Fin k) : MemLp (φ i) s μ :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero s r)).2
      ((hφ i).trans_lt ENNReal.one_lt_top)
  calc lawNorm u 2 (fun i ↦ F i (x i)) ≤ K * (C * (‖D‖ₑ * lawNorm u r x)) := by
        refine hK k _ _ fun g ↦ ?_
        have hg := hC μ φ g 1 (by simpa using hφ)
        simp only [hFφ]
        refine (hu.enorm_sum_apply_integral_smul_le hr' D hφm x g).trans ?_
        refine (mul_le_mul_left hg _).trans_eq ?_
        simp only [ENNReal.coe_one]
        ring
    _ ≤ K * (C * (‖D‖ₑ * (M * lawNorm u 2 x))) := by
        gcongr
        simpa only [lawNorm_def] using (hM X).eLpNorm_sum_smul_le x
    _ = _ := by push_cast; ring

variable (Y) in
/-- **Integral means of a field with bounded orbits.** Let `u` be a unit probability law, let `Y`
have finite type constant for `u` at `p`, and let `r` and `s` be conjugate exponents with `r < p` or
`r = p = 2`, so that `p > 1`. Then there is a finite constant `C` such that for all normed spaces
`X`, measures `μ` and operator fields `A` with `‖t ↦ A(t) x‖_r ≤ B ‖x‖` for every `x`, the integral
means of `A` against weights in the unit ball of `Lˢ` have family bound at most `C B` at second
moments. -/
theorem exists_familyBound_integralMeans_le_mul [r.HolderConjugate s] (hu : IsUnitLaw u)
    (ht : TypeCotype.tau Y u p p < ∞) (hr : r < p ∨ (r = 2 ∧ p = 2)) :
    ∃ C : ℝ≥0, ∀ {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Ω : Type w}
      [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → X →L[𝕜] Y} {B : ℝ≥0∞},
      (∀ x, eLpNorm (fun t ↦ A t x) r μ ≤ B * ‖x‖ₑ) →
        familyBound u 2 2 (integralMeans s μ A) ≤ C * B := by
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  obtain ⟨C, hC⟩ := exists_familyBound_le_mul_eNorm_of_forall_eq_integral_smul (s := s) Y hu ht hr
  refine ⟨C + 1, fun {X _ _ Ω _ μ A B} hA ↦ ?_⟩
  rcases eq_or_ne B ∞ with rfl | hB
  · simp [ENNReal.mul_top]
  obtain ⟨D, hD, hDB⟩ := exists_clm_coeFn_ae_eq_of_forall_eLpNorm_le hB hA
  refine (hC D fun F hF ↦ ?_).trans (mul_le_mul' (by simp) hDB)
  obtain ⟨φ, -, hφ, hF⟩ := (mem_integralMeans_iff_exists_memLp A F).1 hF
  refine ⟨φ, hφ, fun x ↦ (hF x).2.trans (integral_congr_ae ?_)⟩
  filter_upwards [hD x] with t ht
  rw [ht]

variable (Y) in
/-- **Integral means and the orbit map.** Let `u` be a unit probability law, let `Y` be a Banach
space with finite type constant for `u` at `p`, and let `r` and `s` be conjugate exponents with
`r < p` or `r = p = 2`, so that `p > 1`. Then there is a finite constant `C` such that for all
Banach spaces `X`, measures `μ` and operator fields `A` with orbits in `Lʳ`, the integral means of
`A` against weights in the unit ball of `Lˢ` have family bound at most `C` times the norm of the
orbit map `X → Lʳ(μ; Y)` at second moments. -/
theorem exists_familyBound_integralMeans_le_mul_eNorm_orbitLpCLM [CompleteSpace Y]
    [Fact (1 ≤ r)] [r.HolderConjugate s] (hu : IsUnitLaw u) (ht : TypeCotype.tau Y u p p < ∞)
    (hr : r < p ∨ (r = 2 ∧ p = 2)) :
    ∃ C : ℝ≥0, ∀ {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      {Ω : Type w} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → X →L[𝕜] Y}
      (hA : ∀ x, MemLp (fun t ↦ A t x) r μ),
        familyBound u 2 2 (integralMeans s μ A) ≤ C * ‖orbitLpCLM A hA‖ₑ := by
  obtain ⟨C, hC⟩ := exists_familyBound_integralMeans_le_mul (s := s) Y hu ht hr
  refine ⟨C, fun hA ↦ hC fun x ↦ ?_⟩
  simpa only [orbitLpCLM_apply, Lp.eNorm_toLp] using (orbitLpCLM _ hA).le_opENorm x

omit [IsProbabilityMeasure u] in
/-- **Integral means at a common type and cotype exponent.** Let `r` and `s` be conjugate exponents
and let `A` be an operator field with `‖t ↦ A(t) x‖_r ≤ B ‖x‖` for every `x`. Then the integral
means of `A` against weights in the unit ball of `Lˢ` have family bound at most `B` times the type
constant of `Y` and the cotype constant of `X` at a common sequence exponent `a`. For
`a = p = q = 2` this is an R-bound for a space `X` of cotype `2` and a space `Y` of type `2`. The
case `r = ∞`, `s = 1` of essentially bounded orbits, with an exceptional null set that may depend on
`x`, is included. -/
theorem familyBound_integralMeans_le_tau_mul_cot {a : ℝ≥0∞} [Fact (1 ≤ a)] [r.HolderConjugate s]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → X →L[𝕜] Y} {B : ℝ≥0∞}
    (hA : ∀ x, eLpNorm (fun t ↦ A t x) r μ ≤ B * ‖x‖ₑ) :
    familyBound u p q (integralMeans s μ A) ≤
      TypeCotype.tau Y u a p * TypeCotype.cot X u a q * B := by
  refine familyBound_le_tau_mul_cot.trans (mul_le_mul_right (iSup₂_le fun T hT ↦ ?_) _)
  obtain ⟨φ, -, hφ, hT⟩ := (mem_integralMeans_iff_exists_memLp A T).1 hT
  refine T.opENorm_le_bound fun x ↦ ?_
  rw [(hT x).2]
  calc _ ≤ eLpNorm φ s μ * eLpNorm (fun t ↦ A t x) r μ := enorm_integral_smul_le
    _ ≤ 1 * (B * ‖x‖ₑ) := mul_le_mul' hφ (hA x)
    _ = _ := one_mul _

end Strong

section Norm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The bound by the norm of the field if `X` has cotype `q < s`, or if `s = ∞`, or if `X` has
cotype `2 = s`: Minkowski's integral inequality and the cotype of `X`. No type of `Y` is needed. -/
private theorem exists_familyBound_integralMeans_le_of_cotype [r.HolderConjugate s]
    (hu : IsUnitLaw u) (h : (1 ≤ q ∧ q < s ∧ TypeCotype.cot X u q q < ∞) ∨ s = ∞ ∨
      (s = 2 ∧ TypeCotype.cot X u 2 2 < ∞)) :
    ∃ C : ℝ≥0, ∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → X →L[𝕜] Y),
      familyBound u 2 2 (integralMeans s μ A) ≤ C * eLpNorm (fun t ↦ ‖A t‖) r μ := by
  obtain ⟨C, hC⟩ := TypeCotype.exists_eLpNorm_lawNorm_smul_le.{0, w} X (a := 2) hu
    ENNReal.ofNat_ne_top h
  refine ⟨C, fun {Ω _} μ A ↦ familyBound_le_of_forall fun k F hF x ↦ ?_⟩
  choose φ _ hφ hFφ using fun i ↦ (mem_integralMeans_iff_exists_memLp A (F i)).1 (hF i)
  let H (t : Ω) : ℝ≥0∞ := lawNorm u 2 (fun i ↦ φ i t • x i)
  calc lawNorm u 2 (fun i ↦ F i (x i))
      = lawNorm u 2 (fun i ↦ ∫ t, φ i t • A t (x i) ∂μ) := by simp only [(hFφ _ _).2]
    _ ≤ ∫⁻ t, lawNorm u 2 (fun i ↦ φ i t • A t (x i)) ∂μ :=
        lawNorm_integral_le_lintegral_lawNorm one_le_two fun i ↦ (hFφ i (x i)).1
    _ ≤ ∫⁻ t, ‖‖‖A t‖‖ₑ * H t‖ₑ ∂μ := by
        refine lintegral_mono fun t ↦ ?_
        simpa only [map_smul, eNorm_eq_self, eNorm_norm] using
          (A t).lawNorm_comp_le fun i ↦ φ i t • x i
    _ ≤ eLpNorm (fun t ↦ ‖A t‖) r μ * eLpNorm H s μ := by
        refine lintegral_eNorm_le_eLpNorm_one.trans ?_
        simpa only [ENNReal.coe_one, one_mul] using
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (p := r) (q := s) (μ := μ)
            (f := fun t ↦ ‖A t‖) (g := H) (fun (y : ℝ) (z : ℝ≥0∞) ↦ ‖y‖ₑ * z) 1
            (fun hA hH ↦ (hA.eNorm.mul hH.aemeasurable).aestronglyMeasurable) (by simp) one_pos
    _ ≤ eLpNorm (fun t ↦ ‖A t‖) r μ * (C * (1 : ℝ≥0) * lawNorm u 2 x) := by
        gcongr
        exact hC μ φ x 1 (by simpa using hφ)
    _ = _ := by push_cast; ring

/-- The bound by the norm of the field if `X` has cotype `q`, `Y` has type `p > 1` and
`1 / p < 1 / q + 1 / r`: factor the weights and use the cotype of `X` and of the dual of `Y`. -/
private theorem exists_familyBound_integralMeans_le_of_type [r.HolderConjugate s]
    (hu : IsUnitLaw u) (hp : 1 < p) (hq : 1 ≤ q) (ht : TypeCotype.tau Y u p p < ∞)
    (hc : TypeCotype.cot X u q q < ∞) (h : p⁻¹ < q⁻¹ + r⁻¹) :
    ∃ C : ℝ≥0, ∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → X →L[𝕜] Y),
      familyBound u 2 2 (integralMeans s μ A) ≤ C * eLpNorm (fun t ↦ ‖A t‖) r μ := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  have hp' : 1 ≤ p.conjExponent := ENNReal.HolderConjugate.one_le _ p
  have hs : s ≠ 0 := ENNReal.HolderConjugate.ne_zero s r
  -- The gap condition says `1 / s < 1 / p' + 1 / q`.
  have hgap : s⁻¹ < p.conjExponent⁻¹ + q⁻¹ := by
    have h₁ : r⁻¹ + s⁻¹ = p⁻¹ + p.conjExponent⁻¹ := by
      rw [ENNReal.HolderConjugate.inv_add_inv_eq_one r s,
        ENNReal.HolderConjugate.inv_add_inv_eq_one p p.conjExponent]
    have h₂ : p⁻¹ + p.conjExponent⁻¹ < q⁻¹ + r⁻¹ + p.conjExponent⁻¹ :=
      ENNReal.add_lt_add_right (ENNReal.inv_ne_top.2 (one_pos.trans_le hp').ne') h
    rw [← h₁, show q⁻¹ + r⁻¹ + p.conjExponent⁻¹ = r⁻¹ + (p.conjExponent⁻¹ + q⁻¹) by ring] at h₂
    exact lt_of_add_lt_add_left h₂
  obtain ⟨c, b, hcb, hc', hb'⟩ := ENNReal.HolderTriple.exists_of_inv_lt_inv_add_inv hgap
  obtain ⟨C₁, hC₁⟩ := TypeCotype.exists_eLpNorm_lawNorm_smul_le.{0, w} (StrongDual 𝕜 Y)
    (a := 2) (b := c) hu ENNReal.ofNat_ne_top
    (hc'.imp (fun h ↦ ⟨hp', h, hu.cot_dual_lt_top ht⟩) .inl)
  obtain ⟨C₂, hC₂⟩ := TypeCotype.exists_eLpNorm_lawNorm_smul_le.{0, w} X
    (a := 2) (b := b) hu ENNReal.ofNat_ne_top (hb'.imp (fun h ↦ ⟨hq, h, hc⟩) .inl)
  obtain ⟨K, hK⟩ := TypeCotype.exists_forall_lawNorm_le_mul_of_tau_lt_top (E := Y) (q := 2)
    (r := 2) hu hp (one_pos.trans hp).ne' ht ENNReal.one_lt_two ENNReal.ofNat_ne_top
  refine ⟨K * C₁ * C₂, fun μ A ↦ familyBound_le_of_forall fun k F hF x ↦ ?_⟩
  choose φ _ hφ hFφ using fun i ↦ (mem_integralMeans_iff_exists_memLp A (F i)).1 (hF i)
  choose χ ψ hχψ hχ hψ using fun i ↦
    exists_smul_eq_of_eLpNorm_le_one 𝕜 (p := c) (q := b) hs (hφ i)
  simp only [smul_eq_mul] at hχψ
  have hx := hC₂ μ ψ x 1 (by simpa using hψ)
  calc lawNorm u 2 (fun i ↦ F i (x i))
      ≤ K * (eLpNorm (fun t ↦ ‖A t‖) r μ * (C₁ * C₂ * lawNorm u 2 x)) := by
        refine hK k _ _ fun g ↦ ?_
        have hg := hC₁ μ χ g 1 (by simpa using hχ)
        simp only [(hFφ _ _).2, ← hχψ]
        refine (hu.enorm_sum_apply_integral_mul_smul_le (r := r) (s := s) (a := 2) (a' := 2)
          (b := b) (c := c) x g fun i ↦ by simpa only [hχψ] using (hFφ i (x i)).1).trans ?_
        refine (mul_le_mul_right (mul_le_mul' hg hx) _).trans_eq ?_
        simp only [ENNReal.coe_one]
        ring
    _ = _ := by push_cast; ring

variable (X Y) in
/-- **Integral means under a norm bound.** Let `u` be a unit probability law, let `X` and `Y` have
finite cotype and type constants for `u` at `q, p ≥ 1`, and let `r` and `s` be conjugate exponents.
Suppose that `1 / p < 1 / q + 1 / r`, or that `p = 1` and `q = r = 2`. Then there is a finite
constant `C` such that for all measures `μ` and operator fields `A : Ω → X →L[𝕜] Y`, the integral
means of `A` against weights in the unit ball of `Lˢ` have family bound at most `C ‖t ↦ ‖A(t)‖‖_r`
at second moments. The orbits need not be measurable. If `t ↦ ‖A(t)‖` is not almost everywhere
strongly measurable, its `Lʳ` seminorm is infinite by convention. For `r = 1` the bound holds with
`C = 1` for all `X` and `Y`, by
`TauCeti.RBounded.familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul`. -/
theorem exists_familyBound_integralMeans_le_mul_eLpNorm_norm [r.HolderConjugate s]
    (hu : IsUnitLaw u) (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : TypeCotype.tau Y u p p < ∞)
    (hc : TypeCotype.cot X u q q < ∞) (h : p⁻¹ < q⁻¹ + r⁻¹ ∨ (p = 1 ∧ q = 2 ∧ r = 2)) :
    ∃ C : ℝ≥0, ∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → X →L[𝕜] Y),
      familyBound u 2 2 (integralMeans s μ A) ≤ C * eLpNorm (fun t ↦ ‖A t‖) r μ := by
  rcases h with h | ⟨rfl, rfl, rfl⟩
  · rcases hp.eq_or_lt with rfl | hp
    · refine exists_familyBound_integralMeans_le_of_cotype hu (.inl ⟨hq, ?_, hc⟩)
      rw [← ENNReal.inv_lt_inv]
      rw [inv_one, ← ENNReal.HolderConjugate.inv_add_inv_eq_one r s, add_comm q⁻¹] at h
      exact lt_of_add_lt_add_left h
    · exact exists_familyBound_integralMeans_le_of_type hu hp hq ht hc h
  · obtain rfl : s = 2 := ENNReal.HolderConjugate.unique 2 s 2
    exact exists_familyBound_integralMeans_le_of_cotype (q := 2) hu (.inr (.inr ⟨rfl, hc⟩))

end Norm

end TauCeti.RBounded
