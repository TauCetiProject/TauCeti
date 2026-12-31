/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units

/-!
# Derivatives of convolutions on the unitary group of a form

Let `G = U(A)` be the unitary group of a square matrix `A` over `𝕜 = ℝ` or `ℂ`, indexed by `n`. Let
`V` be a function on `G` with right derivatives `V' a b`: along a curve `γ` in `G` with `γ' = γ X`,
the derivative of `V ∘ γ` is `∑ X a b • V' a b ∘ γ`. This file computes the derivative along a curve
of the convolution `g ↦ ∫ φ(y) V(g y) dy`. It is a linear combination of convolutions of the
`V' a b` with new weights.

For fixed `y`, the curve `s ↦ γ(s) y` has logarithmic derivative `y⁻¹ X y`, whose entry `(a, b)` is
`∑ (y⁻¹)_{a d} X_{d c} y_{c b}`, so the derivative replaces the weight `φ(y)` by its products with
an entry of `y⁻¹` and an entry of `y`. Repeated derivatives give a weight for each word in the
letters `((a, b), c, d)`: the pair `(a, b)` selects the derivative of `V`, and `(c, d)` the entries.
The weights are divided by `R ^ 2` for each letter. If `A` is unitary and `φ` is supported in
`‖y‖ ≤ R`, they are all at most `|φ|`.

The derivative is taken under the integral. This needs `R ≠ 0`, that `V` and the `V' a b` are
bounded, that their translates are a.e. strongly measurable, that the weights of the word and of its
extensions by one letter are integrable, and that near the given time the curve satisfies
`γ' = γ X` with `X` bounded.

## Main definitions and results

* `Matrix.unitaryGroupOf.convolutionWeight R φ w`: the weight of the word `w`.
* `Matrix.unitaryGroupOf.norm_convolutionWeight_le`: it is at most `|φ|` if `A` is unitary and `φ`
  is supported in `‖y‖ ≤ R`.
* `Matrix.unitaryGroupOf.aestronglyMeasurable_convolutionWeight`: the weights of an almost
  everywhere strongly measurable function are almost everywhere strongly measurable.
* `Matrix.unitaryGroupOf.hasDerivAt_integral_convolutionWeight_smul`: under the hypotheses above,
  the derivative along a curve of the convolution of `V` for the word `w` is a linear combination of
  the convolutions of the `V' a b` for the words with one more letter. For iterated derivatives of
  `V`, it applies again to each `V' a b`.

## References

* Ported from the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  file `src/New/Spanning/Bessel/SobolevBound.lean`, declarations
  `New.RealPlace.convolutionWeight`, `New.RealPlace.norm_convolutionWeight_le` and
  `New.RealPlace.hasDerivWords_integral`; that
  project descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
  There `A` is the split form of a Bessel datum, the values lie in `ℂ^I`, the measure is Haar
  measure, and the conclusion is a bound for the norm of the derivative; here `A` is any real or
  complex matrix, the values lie in any normed space, the measure is arbitrary, and one derivative
  is computed.
-/

public section

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

local notation "mat(" g ")" => (Units.val (Subtype.val g) : Matrix n n 𝕜)

/-- The weight on `U(A)` attached to a word: `φ` for the empty word, and the letter `((a, b), c, d)`
multiplies the weight at `y` by `(y⁻¹)_{a d} y_{c b} / R ^ 2`. -/
noncomputable def convolutionWeight (R : ℝ) (φ : unitaryGroupOf A → 𝕜) :
    List ((n × n) × n × n) → unitaryGroupOf A → 𝕜
  | [] => φ
  | ((a, b), c, d) :: w => fun y ↦
      convolutionWeight R φ w y * (mat(y⁻¹) a d * mat(y) c b / (R : 𝕜) ^ 2)

/-- The weight of the empty word is the starting function. -/
@[simp]
theorem convolutionWeight_nil (R : ℝ) (φ : unitaryGroupOf A → 𝕜) :
    convolutionWeight R φ [] = φ := by
  rw [convolutionWeight]

/-- One more letter `l = ((a, b), c, d)` multiplies the weight at `y` by
`(y⁻¹)_{a d} y_{c b} / R ^ 2`. -/
@[simp]
theorem convolutionWeight_cons (R : ℝ) (φ : unitaryGroupOf A → 𝕜) (l : (n × n) × n × n)
    (w : List ((n × n) × n × n)) (y : unitaryGroupOf A) :
    convolutionWeight R φ (l :: w) y =
      convolutionWeight R φ w y * (mat(y⁻¹) l.1.1 l.2.2 * mat(y) l.2.1 l.1.2 / (R : 𝕜) ^ 2) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := l
  rw [convolutionWeight]

/-- For a unitary matrix `A`, if `φ` vanishes at every `y` with `‖y‖ > R`, then every weight is at
most `|φ|`: the entries of `y` and of `y⁻¹` are at most `‖y‖ = ‖y⁻¹‖`. -/
theorem norm_convolutionWeight_le {R : ℝ} (hA : A ∈ unitary (Matrix n n 𝕜))
    {φ : unitaryGroupOf A → 𝕜} (hφ : ∀ y, φ y ≠ 0 → ‖mat(y)‖ ≤ R)
    (w : List ((n × n) × n × n)) (y : unitaryGroupOf A) :
    ‖convolutionWeight R φ w y‖ ≤ ‖φ y‖ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [convolutionWeight_cons, norm_mul]
    by_cases hy : φ y = 0
    · have h0 : convolutionWeight R φ w y = 0 := norm_le_zero_iff.1 (by simpa [hy] using ih)
      simp [h0]
    have hR : 0 ≤ R := (norm_nonneg _).trans (hφ y hy)
    have h₁ : ‖mat(y) l.2.1 l.1.2‖ ≤ R := (norm_apply_le_l2_opNorm _ _ _).trans (hφ y hy)
    have h₂ : ‖mat(y⁻¹) l.1.1 l.2.2‖ ≤ R := by
      refine (norm_apply_le_l2_opNorm _ _ _).trans ?_
      rw [Subgroup.coe_inv, norm_val_inv_of_mem_unitaryGroupOf hA y.property]
      exact hφ y hy
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ih
    rw [norm_div, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hR]
    exact div_le_one_of_le₀ (by rw [sq]; gcongr) (by positivity)

/-- The weights of an almost everywhere strongly measurable function are almost everywhere
strongly measurable. -/
theorem aestronglyMeasurable_convolutionWeight [MeasurableSpace (unitaryGroupOf A)]
    [OpensMeasurableSpace (unitaryGroupOf A)] {μ : Measure (unitaryGroupOf A)} (R : ℝ)
    {φ : unitaryGroupOf A → 𝕜} (hφ : AEStronglyMeasurable φ μ) (w : List ((n × n) × n × n)) :
    AEStronglyMeasurable (convolutionWeight R φ w) μ := by
  induction w with
  | nil => simpa using hφ
  | cons l w ih =>
    have hc : Continuous fun y : unitaryGroupOf A ↦
        mat(y⁻¹) l.1.1 l.2.2 * mat(y) l.2.1 l.1.2 / (R : 𝕜) ^ 2 := by
      refine Continuous.div_const (Continuous.mul ?_ ?_) _
      · exact (continuous_apply_apply _ _).comp (continuous_val.comp continuous_inv)
      · exact (continuous_apply_apply _ _).comp continuous_val
    rw [show convolutionWeight R φ (l :: w) = convolutionWeight R φ w *
        fun y ↦ mat(y⁻¹) l.1.1 l.2.2 * mat(y) l.2.1 l.1.2 / (R : 𝕜) ^ 2 from
      funext fun y ↦ convolutionWeight_cons R φ l w y]
    exact ih.mul hc.aestronglyMeasurable

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [SMulCommClass ℝ 𝕜 F]

/-- Along a curve with `γ' = γ X` at `t`, the integrand of the convolution of `V` for the word `w`
has as derivative at `t` the sum of the integrands of the convolutions of the `V' a b` for the words
`l :: w`, with coefficients `R ^ 2 * X d c` for `l = ((a, b), c, d)`. -/
private theorem hasDerivAt_convolutionWeight_smul {R : ℝ} (hR : R ≠ 0)
    {φ : unitaryGroupOf A → 𝕜} {V : unitaryGroupOf A → F} {V' : n → n → unitaryGroupOf A → F}
    {t : ℝ} (hV : ∀ (γ : ℝ → unitaryGroupOf A) (X : Matrix n n 𝕜),
      HasDerivAt (fun s ↦ mat(γ s)) (mat(γ t) * X) t →
        HasDerivAt (V ∘ γ) (∑ a, ∑ b, X a b • V' a b (γ t)) t)
    (w : List ((n × n) × n × n)) {γ : ℝ → unitaryGroupOf A} {X : Matrix n n 𝕜}
    (hγ : HasDerivAt (fun s ↦ mat(γ s)) (mat(γ t) * X) t) (y : unitaryGroupOf A) :
    HasDerivAt (fun s ↦ convolutionWeight R φ w y • V (γ s * y))
      (∑ l : (n × n) × n × n, ((R : 𝕜) ^ 2 * X l.2.2 l.2.1) •
        convolutionWeight R φ (l :: w) y • V' l.1.1 l.1.2 (γ t * y)) t := by
  have hR' : (R : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hR
  let Y : Matrix n n 𝕜 := mat(y⁻¹) * X * mat(y)
  have hy : HasDerivAt (fun s ↦ mat(γ s * y)) (mat(γ t * y) * Y) t := by
    have h : mat(y) * mat(y⁻¹) = 1 := Units.mul_inv y.val
    have hmat : mat(γ t * y) * Y = mat(γ t) * X * mat(y) := by
      simp only [Y, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc mat(y), h, Matrix.one_mul]
    rw [hmat]
    refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply (N := mat(y))]
    exact .fun_sum fun k _ ↦ (hasDerivAt_pi.1 (hasDerivAt_pi.1 hγ i) k).mul_const _
  have hY (a b : n) : convolutionWeight R φ w y * Y a b =
      ∑ c, ∑ d, (R : 𝕜) ^ 2 * X d c * convolutionWeight R φ (((a, b), c, d) :: w) y := by
    simp only [Y, convolutionWeight_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    field_simp
  refine ((hV (fun s ↦ γ s * y) Y hy).const_smul
    (convolutionWeight R φ w y)).congr_deriv ?_
  simp only [Fintype.sum_prod_type, Finset.smul_sum, smul_smul, hY, Finset.sum_smul]

/-- **Derivatives of convolutions.** Let `V` and `V' a b` be bounded functions on `U(A)` such that
along every curve with `γ' = γ X` at a time `s` the derivative of `V ∘ γ` at `s` is
`∑ X a b • V' a b (γ s)`. Let `R ≠ 0`, let `convolutionWeight R φ` be integrable for the word `w`
and its extensions `l :: w` by one letter, and let the functions `y ↦ V (g y)` and
`y ↦ V' a b (g y)` be a.e. strongly measurable. Along a curve with `γ' = γ X` and `‖X‖ ≤ C` near
`t`, the convolution `s ↦ ∫ convolutionWeight R φ w y • V (γ s y) dy` has as derivative at `t` the
sum over the letters `l = ((a, b), c, d)` of `R ^ 2 * X t d c` times the convolution of `V' a b` for
the word `l :: w`. -/
theorem hasDerivAt_integral_convolutionWeight_smul [MeasurableSpace (unitaryGroupOf A)]
    {μ : Measure (unitaryGroupOf A)} {R : ℝ} (hR : R ≠ 0)
    {φ : unitaryGroupOf A → 𝕜} {V : unitaryGroupOf A → F} {V' : n → n → unitaryGroupOf A → F}
    (hV : ∀ (γ : ℝ → unitaryGroupOf A) (X : Matrix n n 𝕜) (s : ℝ),
      HasDerivAt (fun s ↦ mat(γ s)) (mat(γ s) * X) s →
        HasDerivAt (V ∘ γ) (∑ a, ∑ b, X a b • V' a b (γ s)) s)
    {w : List ((n × n) × n × n)} (hφ : Integrable (convolutionWeight R φ w) μ)
    (hφ' : ∀ l, Integrable (convolutionWeight R φ (l :: w)) μ)
    (hmeas : ∀ g, AEStronglyMeasurable (fun y ↦ V (g * y)) μ)
    (hmeas' : ∀ a b g, AEStronglyMeasurable (fun y ↦ V' a b (g * y)) μ)
    (hbdd : ∃ M, ∀ g, ‖V g‖ ≤ M) (hbdd' : ∀ a b, ∃ M, ∀ g, ‖V' a b g‖ ≤ M)
    {γ : ℝ → unitaryGroupOf A} {X : ℝ → Matrix n n 𝕜} {C t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ mat(γ s)) (mat(γ s) * X s) s ∧ ‖X s‖ ≤ C) :
    HasDerivAt (fun s ↦ ∫ y, convolutionWeight R φ w y • V (γ s * y) ∂μ)
      (∑ l : (n × n) × n × n, ((R : 𝕜) ^ 2 * X t l.2.2 l.2.1) •
        ∫ y, convolutionWeight R φ (l :: w) y • V' l.1.1 l.1.2 (γ t * y) ∂μ) t := by
  obtain ⟨M, hM⟩ := hbdd
  choose M' hM' using hbdd'
  have hint (g : unitaryGroupOf A) :
      Integrable (fun y ↦ convolutionWeight R φ w y • V (g * y)) μ :=
    hφ.smul_bdd M (hmeas g) (.of_forall fun y ↦ hM _)
  have hF' (l : (n × n) × n × n) : Integrable (fun y ↦ ((R : 𝕜) ^ 2 * X t l.2.2 l.2.1) •
      convolutionWeight R φ (l :: w) y • V' l.1.1 l.1.2 (γ t * y)) μ :=
    ((hφ' l).smul_bdd (M' l.1.1 l.1.2) (hmeas' _ _ _) (.of_forall fun y ↦ hM' _ _ _)).smul _
  have hC : 0 ≤ C := (norm_nonneg _).trans hγ.self_of_nhds.2
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun y ↦ ∑ l : (n × n) × n × n,
      R ^ 2 * C * (‖convolutionWeight R φ (l :: w) y‖ * M' l.1.1 l.1.2))
    hγ (.of_forall fun s ↦ (hint (γ s)).aestronglyMeasurable) (hint (γ t))
    (integrable_finsetSum _ fun l _ ↦ hF' l).aestronglyMeasurable ?_
    (integrable_finsetSum _ fun l _ ↦ ((hφ' l).norm.mul_const _).const_mul _)
    (.of_forall fun y s hs ↦ hasDerivAt_convolutionWeight_smul hR
      (fun γ X ↦ hV γ X s) w hs.1 y)).2
  · refine h.congr_deriv ?_
    rw [integral_finsetSum _ fun l _ ↦ hF' l]
    simp only [integral_smul]
  · refine .of_forall fun y s hs ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_smul, norm_smul, norm_mul, norm_pow, RCLike.norm_ofReal, sq_abs]
    gcongr
    · exact (norm_apply_le_l2_opNorm _ _ _).trans hs.2
    · exact hM' _ _ _

end Matrix.unitaryGroupOf
