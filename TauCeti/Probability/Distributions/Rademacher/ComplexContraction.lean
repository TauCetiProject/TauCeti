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
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Normed.Module.RademacherSum.ComplexSignHull
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Statistics.Learning.Risk.Basic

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

For the optimality the example lives on the sign cube `Fin n → Bool` with its uniform probability
measure, whose coordinates are independent fair signs. Let `ζⱼ = exp (2πj i / n)` and take the
vectors `xⱼ(e) = ±ζⱼ`, the sign being that of `eⱼ`, in the space of complex functions on the sign
cube with the supremum norm, and the coefficients `cⱼ = ζⱼ⁻¹ = exp (-2πj i / n)`, so that
`cⱼ ζⱼ = 1`.

* For every choice of signs `r`, the coordinate of `∑ⱼ rⱼ cⱼ xⱼ` at `e = r` is `n`, and no
  coordinate exceeds `n` in modulus; so this sum has norm exactly `n`.
* Every coordinate of `∑ⱼ rⱼ xⱼ` is a real sign sum of the roots of unity `ζⱼ`, of modulus at most
  `2n / π + 2π` (`TauCeti.norm_sum_units_smul_exp_le`).

Both norms are independent of the signs, so the two `Lᵖ` norms are `n` and at most `2n / π + 2π`,
whose ratio tends to `π / 2`, at every exponent `0 < p ≤ ∞`.

## Main declarations

* `ProbabilityTheory.iIndepFun.map_units_smul_eq`: the joint law of independent random
  variables with symmetric laws is invariant under coordinatewise sign changes.
* `TauCeti.eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq`: so is the `Lᵖ` norm of a
  sum of vectors weighted by such scalar variables.
* `TauCeti.eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq`,
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul`: the contraction
  principle with constant `π / 2`.
* `TauCeti.exists_complex_contraction_counterexample`: no constant below `π / 2` works in the
  contraction principle for complex coefficients and real signs, at any exponent `0 < p ≤ ∞`; so
  `π / 2` is optimal for every `1 ≤ p ≤ ∞`, where the principle holds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 181–186.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Real ENNReal NNReal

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
(`TauCeti.exists_complex_contraction_counterexample`). -/
theorem _root_.ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul [Fintype ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Measure Ω} {r : ι → Ω → ℝ}
    (hind : iIndepFun r μ) (hr : ∀ i, AEMeasurable (r i) μ)
    (hsymm : ∀ i, (μ.map (r i)).IsNegInvariant) (x : ι → X) {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ ≤
      ENNReal.ofReal (π / 2) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ :=
  eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq hr (hind.map_units_smul_eq hr hsymm)
    x hc hp

/-- The `n`-th root of unity `ζⱼ = exp (2πj i / n)`, the `j`-th power of `exp (2π i / n)`. -/
private def rootOfUnity (n : ℕ) (j : Fin n) : Circle :=
  Circle.exp (2 * π * j / n)

/-- The test vector `xⱼ`: the function `e ↦ ±ζⱼ` on the sign cube, with the sign `labelUnit eⱼ`. -/
private def signedRootOfUnity (n : ℕ) (j : Fin n) (e : Fin n → Bool) : ℂ :=
  labelUnit (e j) • (rootOfUnity n j : ℂ)

/-- The coordinate at `e` of the Rademacher sum of the test vectors with coefficients `cⱼ`: the
`j`-th term is `cⱼ ζⱼ` times the product of the unit signs of `rⱼ` and `eⱼ`. -/
private lemma sum_ite_smul_signedRootOfUnity_apply (n : ℕ) (c : Fin n → ℂ) (r e : Fin n → Bool) :
    (∑ j, (if r j then c j else -c j) • signedRootOfUnity n j) e =
      ∑ j, (labelUnit (r j) * labelUnit (e j)) • (c j * rootOfUnity n j) := by
  simp only [Finset.sum_apply, Pi.smul_apply, signedRootOfUnity]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, ← smul_mul_smul_comm]
  congr 1
  cases r j <;> simp

/-- The coordinates of the Rademacher sum with coefficients `1` are real sign sums of the
`n`-th roots of unity, so its supremum norm is at most `2n / π + 2π` for every choice of signs. -/
private lemma norm_sum_ite_smul_signedRootOfUnity_le (n : ℕ) (r : Fin n → Bool) :
    ‖∑ j, (if r j then (1 : ℂ) else -1) • signedRootOfUnity n j‖ ≤ 2 * n / π + 2 * π := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e ↦ ?_
  have h := sum_ite_smul_signedRootOfUnity_apply n 1 r e
  simp only [Pi.one_apply, one_mul] at h
  rw [h]
  simpa only [rootOfUnity, Circle.coe_exp] using
    norm_sum_units_smul_exp_le fun j ↦ labelUnit (r j) * labelUnit (e j)

/-- With the inverse roots of unity `ζⱼ⁻¹` as coefficients, every coordinate of the Rademacher sum
is a sum of `n` signs, and the coordinate at the signs themselves is `n`; so its supremum norm is
exactly `n` for every choice of signs. -/
private lemma norm_sum_ite_inv_rootOfUnity_smul_signedRootOfUnity_eq (n : ℕ) (r : Fin n → Bool) :
    ‖∑ j, (if r j then (rootOfUnity n j : ℂ)⁻¹ else -(rootOfUnity n j : ℂ)⁻¹) •
      signedRootOfUnity n j‖ = n := by
  -- each term at the coordinate `e` is the sign comparing `r j` with `e j`, acting on `1`
  have hcoord (e : Fin n → Bool) :
      (∑ j, (if r j then (rootOfUnity n j : ℂ)⁻¹ else -(rootOfUnity n j : ℂ)⁻¹) •
        signedRootOfUnity n j) e = ∑ j, (labelUnit (r j) * labelUnit (e j)) • (1 : ℂ) := by
    rw [sum_ite_smul_signedRootOfUnity_apply]
    simp
  refine le_antisymm ((pi_norm_le_iff_of_nonneg n.cast_nonneg).2 fun e ↦ ?_) ?_
  · rw [hcoord]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_units_zsmul]
  · refine le_of_eq_of_le ?_ (norm_le_pi_norm _ r)
    rw [hcoord]
    simp

/-- **The constant `π / 2` in the complex contraction principle for real signs is optimal** for
every exponent `1 ≤ p ≤ ∞`. More precisely, for every `C < π / 2` there are `n`, vectors `xᵢ` of
the complex space of functions on the sign cube `Fin n → Bool` with the supremum norm, and complex
coefficients `cᵢ` with `‖cᵢ‖ = 1` such that, under the uniform probability measure on the sign cube
and for every exponent `p ≠ 0` (including `p = ∞`), the `Lᵖ` norm of `r ↦ ∑ i, (±cᵢ) • xᵢ` exceeds
`C` times that of `r ↦ ∑ i, (±1) • xᵢ`, the signs being those of the coordinates `rᵢ`; the
coordinates of a uniform point of the sign cube are independent fair signs. -/
theorem exists_complex_contraction_counterexample {C : ℝ≥0} (hC : (C : ℝ) < π / 2) :
    ∃ (n : ℕ) (x : Fin n → (Fin n → Bool) → ℂ) (c : Fin n → ℂ), (∀ i, ‖c i‖ = 1) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 →
        (C : ℝ≥0∞) * eLpNorm (fun r : Fin n → Bool ↦ ∑ i, (if r i then (1 : ℂ) else -1) • x i) p
            (Measure.uniformOfFinset univ) <
          eLpNorm (fun r : Fin n → Bool ↦ ∑ i, (if r i then c i else -c i) • x i) p
            (Measure.uniformOfFinset univ) := by
  -- choose `n` with `C (2n / π + 2π) < n`
  have hπ := Real.pi_pos
  have ha : 0 < 1 - 2 * C / π := by
    rw [sub_pos, div_lt_one hπ]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π * C / (1 - 2 * C / π))
  have hnpos : (0 : ℝ) < n := (div_nonneg (by positivity) ha.le).trans_lt hn
  have hCn : (C : ℝ) * (2 * n / π + 2 * π) < n := by
    have h := (div_lt_iff₀ ha).1 hn
    have hexpand : (C : ℝ) * (2 * n / π + 2 * π) = n - n * (1 - 2 * C / π) + 2 * π * C := by
      field_simp
      ring
    linarith
  refine ⟨n, signedRootOfUnity n, fun j ↦ (rootOfUnity n j : ℂ)⁻¹, fun j ↦ by simp,
    fun p hp ↦ ?_⟩
  set μ := Measure.uniformOfFinset (univ : Finset (Fin n → Bool))
  -- the sum with coefficients `1` is at most `2n / π + 2π` in every `Lᵖ`
  have hle : eLpNorm (fun r : Fin n → Bool ↦
      ∑ j, (if r j then (1 : ℂ) else -1) • signedRootOfUnity n j) p μ ≤
        ENNReal.ofReal (2 * n / π + 2 * π) := by
    simpa using eLpNorm_le_of_ae_bound (μ := μ) (p := p) .of_discrete
      (.of_forall (norm_sum_ite_smul_signedRootOfUnity_le n))
  -- the sum with the inverse coefficients has norm `n` everywhere, hence `Lᵖ` norm `n`
  have heq : eLpNorm (fun r : Fin n → Bool ↦
      ∑ j, (if r j then (rootOfUnity n j : ℂ)⁻¹ else -(rootOfUnity n j : ℂ)⁻¹) •
        signedRootOfUnity n j) p μ = n := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ (n : ℝ)) .of_discrete aestronglyMeasurable_const
      (.of_forall fun r ↦ by
        rw [norm_sum_ite_inv_rootOfUnity_smul_signedRootOfUnity_eq, Real.norm_natCast])]
    simpa using eLpNorm_const (n : ℝ) hp (IsProbabilityMeasure.ne_zero μ)
  rw [heq]
  calc (C : ℝ≥0∞) * _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * n / π + 2 * π) := by gcongr
    _ = ENNReal.ofReal (C * (2 * n / π + 2 * π)) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < n := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hnpos).2 hCn

end TauCeti
