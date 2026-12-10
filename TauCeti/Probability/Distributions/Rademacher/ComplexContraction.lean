/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Normed.Module.RademacherSum.ComplexSignHull

/-!
# Complex contraction for real signs with the constant `π / 2`

For independent real random signs `rᵢ`, vectors `xᵢ` of a complex normed space and complex
coefficients `cᵢ` in the closed unit disc, the contraction principle holds with the constant
`π / 2`: for `1 ≤ p ≤ ∞`,
`‖∑ i, (cᵢ rᵢ) • xᵢ‖_{Lᵖ} ≤ (π / 2) ‖∑ i, rᵢ • xᵢ‖_{Lᵖ}`.
The constant is optimal over complex Banach spaces. For real coefficients the constant is `1`
(`TauCeti.rademacherMoment_smul_le` on the sign cube), and so it is for complex coefficients
acting on independent unit-circle variables whose laws are invariant under all rotations, that
is, Haar-distributed Steinhaus variables (`TauCeti.IndependentPhases.eLpNorm_sum_mul_smul_le`).

The inequality reduces to a deterministic one. The vector `c` is a complex combination
`c = ∑ ε, w ε • ε` of real sign vectors `ε : ι → ℤˣ` with `∑ ε, ‖w ε‖ ≤ π / 2`
(`TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one`). Changing the signs of
the `rᵢ` coordinatewise does not change their joint law, so each sum `∑ i, (εᵢ rᵢ) • xᵢ` has the
same `Lᵖ` norm as `∑ i, rᵢ • xᵢ`, and the triangle inequality in `Lᵖ` gives the bound. Only the
invariance of the joint law under sign changes is used, so the inequality holds for any
family of independent real random variables with symmetric laws. Rademacher signs, with law
`TauCeti.Probability.rademacherMeasure`, are such a family.

For the optimality let `ζⱼ = exp (2πij / n)` and let `xⱼ` be the function `e ↦ eⱼ ζⱼ` in the
space of complex functions on the sign cube `Fin n → ℤˣ` with the supremum norm. For every
choice of signs the uncontracted sum has norm at most `2n / π + 2π`
(`TauCeti.norm_sum_units_smul_exp_le`), while the multipliers `cⱼ = ζⱼ⁻¹` turn the sum
evaluated at the signs themselves into `n`. The ratio tends to `π / 2`, at every exponent.

## Main declarations

* `ProbabilityTheory.iIndepFun.map_units_smul_eq`: the joint law of independent random
  variables with symmetric laws is invariant under coordinatewise sign changes.
* `TauCeti.eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq`: so is the `Lᵖ` norm of a
  sum of vectors weighted by such scalar variables.
* `TauCeti.eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq`,
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul`: the contraction
  principle with constant `π / 2`.
* `TauCeti.exists_mul_eLpNorm_sum_smul_lt_eLpNorm_sum_mul_smul`: no constant below `π / 2`
  works, at any exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 181–186.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Changing the signs of independent random variables with symmetric laws does not change
their joint law. -/
theorem _root_.ProbabilityTheory.iIndepFun.map_units_smul_eq [Finite ι] {E : Type*}
    [AddCommGroup E] [MeasurableSpace E] [MeasurableNeg E] {μ : Measure Ω} {r : ι → Ω → E}
    (hind : iIndepFun r μ) (hr : ∀ i, AEMeasurable (r i) μ)
    (hsymm : ∀ i, (μ.map (r i)).IsNegInvariant) (ε : ι → ℤˣ) :
    μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω) := by
  have := Fintype.ofFinite ι
  have := hind.isProbabilityMeasure
  have hsmul (i : ι) : Measurable (ε i • · : E → E) := by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp only [h, one_smul, Units.neg_smul]
    exacts [measurable_id, measurable_neg]
  rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => ε i • r i ω)
      fun i => (hsmul i).comp_aemeasurable (hr i)).1 (hind.comp _ hsmul),
    (iIndepFun_iff_map_fun_eq_pi_map hr).1 hind]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with h | h
  · simp [h]
  · -- the law of `-rᵢ` is the image of the law of `rᵢ` under negation
    have := hsymm i
    simpa [h, Function.comp_def] using
      ((AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hr i)).symm.trans
        (Measure.map_neg_eq_self _))

/-- If changing the signs of random scalars `rᵢ` by `εᵢ` does not change their joint law, then it
does not change the `Lᵖ` norm of `∑ i, rᵢ • xᵢ` for any vectors `xᵢ`. -/
theorem eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq [Fintype ι] {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} {r : ι → Ω → 𝕜}
    (hr : ∀ i, AEMeasurable (r i) μ) {ε : ι → ℤˣ}
    (hε : μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω)) (x : ι → E) (p : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ i, (ε i • r i ω) • x i) p μ =
      eLpNorm (fun ω => ∑ i, r i ω • x i) p μ := by
  let F : (ι → 𝕜) → E := fun y => ∑ i, y i • x i
  have hF : Continuous F := by fun_prop
  have key (δ : ι → ℤˣ) :
      eLpNorm (fun ω => ∑ i, (δ i • r i ω) • x i) p μ =
        eLpNorm F p (μ.map fun ω i => δ i • r i ω) :=
    (eLpNorm_map_measure hF.aestronglyMeasurable
      (AEMeasurable.of_eval fun i => (hr i).const_smul (δ i))).symm
  have h₁ := key 1
  simp only [Pi.one_apply, one_smul] at h₁
  rw [key ε, h₁, hε]

/-- **Contraction principle for real signs with complex coefficients.** If the joint law of
real random variables `rᵢ` is invariant under coordinatewise sign changes, then for vectors `xᵢ`
of a complex normed space, complex coefficients `cᵢ` in the closed unit disc and `1 ≤ p ≤ ∞`,
`‖∑ i, (cᵢ rᵢ) • xᵢ‖_{Lᵖ} ≤ (π / 2) ‖∑ i, rᵢ • xᵢ‖_{Lᵖ}`. -/
theorem eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Measure Ω} {r : ι → Ω → ℝ}
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (x : ι → X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ ≤
      ENNReal.ofReal (π / 2) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ := by
  classical
  obtain ⟨w, hw, hwc⟩ := exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one c hc
  -- the sum splits along `c = ∑ ε, w ε • ε` into sign-changed copies of the real sum
  have hdecomp : (fun ω => ∑ i, (c i * r i ω) • x i) =
      ∑ ε, w ε • fun ω => ∑ i, (ε i • r i ω) • x i := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hwc i, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, Units.smul_def, Units.smul_def,
      zsmul_eq_mul, zsmul_eq_mul]
    congr 1
    simp only [RCLike.ofReal_mul, RCLike.ofReal_intCast, Complex.coe_algebraMap]
    ring
  have hreal : eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ =
      eLpNorm (fun ω => ∑ i, r i ω • x i) p μ := by
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.coe_algebraMap]
  have hw' : ∑ ε, ‖w ε‖ₑ ≤ ENNReal.ofReal (π / 2) := by
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ε _ => norm_nonneg (w ε)]
    exact ENNReal.ofReal_le_ofReal hw
  rw [hdecomp, hreal]
  calc eLpNorm (∑ ε, w ε • fun ω => ∑ i, (ε i • r i ω) • x i) p μ
      ≤ ∑ ε, eLpNorm (w ε • fun ω => ∑ i, (ε i • r i ω) • x i) p μ := eLpNorm_sum_le hp
    _ = (∑ ε, ‖w ε‖ₑ) * eLpNorm (fun ω => ∑ i, r i ω • x i) p μ := by
        simp_rw [eLpNorm_const_smul,
          eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq hr (hsign _), Finset.sum_mul]
    _ ≤ ENNReal.ofReal (π / 2) * eLpNorm (fun ω => ∑ i, r i ω • x i) p μ := by gcongr

/-- **Contraction principle for independent symmetric real random variables with complex
coefficients.** For independent real random variables `rᵢ` with symmetric laws (for instance
independent Rademacher signs), vectors `xᵢ` of a complex normed space, complex coefficients
`cᵢ` in the closed unit disc and `1 ≤ p ≤ ∞`,
`‖∑ i, (cᵢ rᵢ) • xᵢ‖_{Lᵖ} ≤ (π / 2) ‖∑ i, rᵢ • xᵢ‖_{Lᵖ}`. The constant `π / 2` is optimal
(`TauCeti.exists_mul_eLpNorm_sum_smul_lt_eLpNorm_sum_mul_smul`). -/
theorem _root_.ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul [Fintype ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Measure Ω} {r : ι → Ω → ℝ}
    (hind : iIndepFun r μ) (hr : ∀ i, AEMeasurable (r i) μ)
    (hsymm : ∀ i, (μ.map (r i)).IsNegInvariant) (x : ι → X) {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ ≤
      ENNReal.ofReal (π / 2) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ :=
  eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq hr (hind.map_units_smul_eq hr hsymm)
    x hc hp

/-- Given `C < π / 2`, a dimension `n > 0` with `C (2n / π + 2π) < n`. -/
private theorem exists_natCast_pos_and_mul_lt {C : ℝ} (hC : C < π / 2) :
    ∃ n : ℕ, (0 : ℝ) < n ∧ C * (2 * n / π + 2 * π) < n := by
  have hδ : 0 < 1 - 2 * C / π := by
    rw [sub_pos, div_lt_one pi_pos]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * π * C / (1 - 2 * C / π)) 0)
  refine ⟨n, (le_max_right _ _).trans_lt hn, ?_⟩
  have h := (div_lt_iff₀ hδ).1 ((le_max_left _ _).trans_lt hn)
  have : C * (2 * n / π + 2 * π) = n - (n * (1 - 2 * C / π) - 2 * π * C) := by
    field_simp
    ring
  rw [this]
  linarith

/-- The functions `e ↦ eⱼ exp (2πij / n)` on the sign cube `Fin n → ℤˣ`, with values in a
complex space with the supremum norm. -/
private def signedRoots (n : ℕ) (j : Fin n) (e : Fin n → ℤˣ) : ℂ :=
  e j • Complex.exp ((2 * π * j / n : ℝ) * Complex.I)

private theorem exists_units_eq {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, t i = 1 ∨ t i = -1) :
    ∃ s : Fin n → ℤˣ, ∀ i, t i = ((s i : ℤ) : ℝ) := by
  refine ⟨fun i => if t i = 1 then 1 else -1, fun i => ?_⟩
  rcases ht i with h | h <;> norm_num [h]

/-- For signs `tᵢ`, the sum `∑ i, tᵢ • signedRoots n i` has supremum norm at most
`2n / π + 2π`. -/
private theorem norm_sum_smul_signedRoots_le {n : ℕ} {t : Fin n → ℝ}
    (ht : ∀ i, t i = 1 ∨ t i = -1) :
    ‖∑ i, (t i : ℂ) • signedRoots n i‖ ≤ 2 * n / π + 2 * π := by
  obtain ⟨s, hs⟩ := exists_units_eq ht
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => ?_
  convert norm_sum_units_smul_exp_le (s * e) using 2
  simp only [signedRoots, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, hs, Units.smul_def,
    Units.val_mul, smul_eq_mul, zsmul_eq_mul]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For signs `tᵢ`, the multipliers `exp (-2πij / n)` turn the value of
`∑ i, tᵢ • signedRoots n i` at the sign vector `t` itself into `n`. -/
private theorem natCast_le_norm_sum_mul_smul_signedRoots {n : ℕ} {t : Fin n → ℝ}
    (ht : ∀ i, t i = 1 ∨ t i = -1) :
    (n : ℝ) ≤
      ‖∑ i : Fin n, (Complex.exp ((-(2 * π * i / n) : ℝ) * Complex.I) * t i) •
        signedRoots n i‖ := by
  obtain ⟨s, hs⟩ := exists_units_eq ht
  refine le_of_eq_of_le ?_ (norm_le_pi_norm _ s)
  have hterm (i : Fin n) : Complex.exp ((-(2 * π * i / n) : ℝ) * Complex.I) * (s i : ℂ) *
      ((s i : ℂ) * Complex.exp ((2 * π * i / n : ℝ) * Complex.I)) = 1 := by
    have h : Complex.exp ((-(2 * π * i / n) : ℝ) * Complex.I) *
        Complex.exp ((2 * π * i / n : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    linear_combination ((s i : ℂ) * (s i : ℂ)) * h + Int.cast_units_mul_self (R := ℂ) (s i)
  simp only [signedRoots, Finset.sum_apply, Pi.smul_apply, hs, Units.smul_def, smul_eq_mul,
    zsmul_eq_mul, Complex.ofReal_intCast, hterm]
  simp

/-- **The constant `π / 2` in the complex contraction principle for real signs is optimal.**
For every `C < π / 2` there are vectors `xᵢ` in a finite-dimensional complex space with the
supremum norm and complex coefficients `cᵢ` in the closed unit disc such that
`C ‖∑ i, rᵢ • xᵢ‖_{Lᵖ} < ‖∑ i, (cᵢ rᵢ) • xᵢ‖_{Lᵖ}` for every family of random signs `rᵢ` on a
probability space and every exponent `p > 0`. -/
theorem exists_mul_eLpNorm_sum_smul_lt_eLpNorm_sum_mul_smul {C : ℝ≥0} (hC : (C : ℝ) < π / 2) :
    ∃ (n : ℕ) (x : Fin n → (Fin n → ℤˣ) → ℂ) (c : Fin n → ℂ), (∀ i, ‖c i‖ ≤ 1) ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Fin n → Ω → ℝ),
        (∀ i, AEMeasurable (r i) μ) → (∀ i, ∀ᵐ ω ∂μ, r i ω = 1 ∨ r i ω = -1) →
        ∀ p : ℝ≥0∞, p ≠ 0 →
          (C : ℝ≥0∞) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ <
            eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ := by
  obtain ⟨n, hn₀, hnC⟩ := exists_natCast_pos_and_mul_lt hC
  refine ⟨n, signedRoots n, fun j => Complex.exp ((-(2 * π * j / n) : ℝ) * Complex.I),
    fun j => (Complex.norm_exp_ofReal_mul_I _).le, ?_⟩
  intro μ _ r hr hsign p hp
  have hsign' := ae_all_iff.2 hsign
  have hmeas : AEStronglyMeasurable (fun ω => ∑ i, (r i ω : ℂ) • signedRoots n i) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (Complex.measurable_ofReal.comp_aemeasurable (hr i)).aestronglyMeasurable.smul
        aestronglyMeasurable_const
  calc (C : ℝ≥0∞) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • signedRoots n i) p μ
      ≤ C * ENNReal.ofReal (2 * n / π + 2 * π) := by
        gcongr
        simpa using eLpNorm_le_of_ae_bound (p := p) hmeas
          (hsign'.mono fun ω hω => norm_sum_smul_signedRoots_le hω)
    _ = ENNReal.ofReal (C * (2 * n / π + 2 * π)) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal n := (ENNReal.ofReal_lt_ofReal_iff hn₀).2 hnC
    _ = eLpNorm (fun _ : Ω => (n : ℝ)) p μ := by
        rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero μ)]
        simp
    _ ≤ eLpNorm (fun ω => ∑ i : Fin n, (Complex.exp ((-(2 * π * i / n) : ℝ) * Complex.I) * r i ω) •
          signedRoots n i) p μ :=
        eLpNorm_mono_ae aestronglyMeasurable_const (hsign'.mono fun ω hω => by
          simpa using natCast_le_norm_sum_mul_smul_signedRoots hω)

end TauCeti
