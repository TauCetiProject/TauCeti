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

/-!
# Derivatives of convolutions on the unitary group of a form

Let `G = U(A)` be the unitary group of a complex matrix `A` indexed by `n`, and let `V w` be
functions on `G`, one for each word `w` in pairs of indices, that are the iterated right derivatives
of `V []`: along a curve `γ` in `G` with `γ' = γ X`, the derivative of `V w ∘ γ` is
`∑ X a b • V ((a, b) :: w) ∘ γ`. This file shows that the convolutions `g ↦ ∫ φ(y) V [](g y) dy`
have iterated right derivatives of the same form.

For fixed `y`, the curve `s ↦ γ(s) y` has logarithmic derivative `y⁻¹ X y`, whose entry `(a, b)` is
`∑ (y⁻¹)_{a d} X_{d c} y_{c b}`, so one derivative replaces the weight `φ(y)` by its products with
an entry of `y⁻¹` and an entry of `y`. The words for the convolution therefore have the letters
`((a, b), c, d)`: the pair `(a, b)` is the letter for `V`, and `(c, d)` selects the entries. The
weights are divided by `R ^ 2` for each letter, so that for `φ` supported in `‖y‖ ≤ R` they are all
at most `|φ|`.

## Main definitions and results

* `Matrix.unitaryGroupOf.convolutionWeight R φ w`: the weight of the word `w`.
* `Matrix.unitaryGroupOf.norm_convolutionWeight_le`: it is at most `|φ|` if `φ` is supported in
  `‖y‖ ≤ R`.
* `Matrix.unitaryGroupOf.hasDerivAt_integral_convolutionWeight_smul`: the derivative of a
  convolution along a curve is a linear combination of the convolutions for the words with one more
  letter.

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
  measure, and the conclusion is a bound for the norm of the derivative; here `A` is any matrix, the
  values lie in any complex normed space, the measure is arbitrary, and the derivative is computed.
-/

public section

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "mat(" g ")" => (Units.val (Subtype.val g) : Matrix n n ℂ)

/-- The weight on `U(A)` attached to a word: `φ` for the empty word, and the letter `((a, b), c, d)`
multiplies the weight at `y` by `(y⁻¹)_{a d} y_{c b} / R ^ 2`. -/
noncomputable def convolutionWeight (R : ℝ) (φ : unitaryGroupOf A → ℂ) :
    List ((n × n) × n × n) → unitaryGroupOf A → ℂ
  | [] => φ
  | ((a, b), c, d) :: w => fun y ↦
      convolutionWeight R φ w y * (mat(y⁻¹) a d * mat(y) c b / (R : ℂ) ^ 2)

/-- The weight of the empty word is the starting function. -/
@[simp]
theorem convolutionWeight_nil (R : ℝ) (φ : unitaryGroupOf A → ℂ) :
    convolutionWeight R φ [] = φ := by
  rw [convolutionWeight]

/-- One more letter `((a, b), c, d)` multiplies the weight at `y` by
`(y⁻¹)_{a d} y_{c b} / R ^ 2`. -/
@[simp]
theorem convolutionWeight_cons (R : ℝ) (φ : unitaryGroupOf A → ℂ) (a b c d : n)
    (w : List ((n × n) × n × n)) (y : unitaryGroupOf A) :
    convolutionWeight R φ (((a, b), c, d) :: w) y =
      convolutionWeight R φ w y * (mat(y⁻¹) a d * mat(y) c b / (R : ℂ) ^ 2) := by
  rw [convolutionWeight]

/-- For a unitary matrix `A`, if `φ` vanishes at every `y` with `‖y‖ > R`, then every weight is at
most `|φ|`: the entries of `y` and of `y⁻¹` are at most `‖y‖ = ‖y⁻¹‖`. -/
theorem norm_convolutionWeight_le {R : ℝ} (hA : A ∈ unitary (Matrix n n ℂ))
    {φ : unitaryGroupOf A → ℂ} (hφ : ∀ y, φ y ≠ 0 → ‖mat(y)‖ ≤ R)
    (w : List ((n × n) × n × n)) (y : unitaryGroupOf A) :
    ‖convolutionWeight R φ w y‖ ≤ ‖φ y‖ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨⟨a, b⟩, c, d⟩ := l
    rw [convolutionWeight_cons, norm_mul]
    by_cases hy : φ y = 0
    · have h0 : convolutionWeight R φ w y = 0 := norm_le_zero_iff.1 (by simpa [hy] using ih)
      simp [h0]
    have hR : 0 ≤ R := (norm_nonneg _).trans (hφ y hy)
    have h₁ : ‖mat(y) c b‖ ≤ R := (norm_apply_le_l2_opNorm _ c b).trans (hφ y hy)
    have h₂ : ‖mat(y⁻¹) a d‖ ≤ R := by
      refine (norm_apply_le_l2_opNorm _ a d).trans ?_
      rw [Subgroup.coe_inv, norm_val_inv_of_mem_unitaryGroupOf hA y.property]
      exact hφ y hy
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ih
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR]
    exact div_le_one_of_le₀ (by rw [sq]; gcongr) (by positivity)

/-- Along a curve with `γ' = γ X` at `t`, the integrand of the convolution for the word `w` has as
derivative at `t` the sum of the integrands for the words `l :: w`, with coefficients
`R ^ 2 * X d c` for `l = ((a, b), c, d)`. -/
private theorem hasDerivAt_convolutionWeight_smul {R : ℝ} (hR : R ≠ 0)
    {φ : unitaryGroupOf A → ℂ} {V : List (n × n) → unitaryGroupOf A → F}
    (hV : ∀ (w : List (n × n)) (γ : ℝ → unitaryGroupOf A) (X : Matrix n n ℂ) (t : ℝ),
      HasDerivAt (fun s ↦ mat(γ s)) (mat(γ t) * X) t →
        HasDerivAt (V w ∘ γ) (∑ a, ∑ b, X a b • V ((a, b) :: w) (γ t)) t)
    (w : List ((n × n) × n × n)) {γ : ℝ → unitaryGroupOf A} {X : Matrix n n ℂ} {t : ℝ}
    (hγ : HasDerivAt (fun s ↦ mat(γ s)) (mat(γ t) * X) t) (y : unitaryGroupOf A) :
    HasDerivAt (fun s ↦ convolutionWeight R φ w y • V (w.map Prod.fst) (γ s * y))
      (∑ l : (n × n) × n × n, ((R : ℂ) ^ 2 * X l.2.2 l.2.1) •
        convolutionWeight R φ (l :: w) y • V ((l :: w).map Prod.fst) (γ t * y)) t := by
  let Y : Matrix n n ℂ := mat(y⁻¹) * X * mat(y)
  have hy : HasDerivAt (fun s ↦ mat(γ s * y)) (mat(γ t * y) * Y) t := by
    have h : mat(y) * mat(y⁻¹) = 1 := Units.mul_inv y.val
    have hmat : mat(γ t * y) * Y = mat(γ t) * X * mat(y) := by
      simp only [Y, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc mat(y), h, Matrix.one_mul]
    rw [hmat]
    simpa only [Subgroup.coe_mul, Units.val_mul] using hγ.mul_const mat(y)
  have hY (a b : n) : convolutionWeight R φ w y * Y a b =
      ∑ c, ∑ d, (R : ℂ) ^ 2 * X d c * convolutionWeight R φ (((a, b), c, d) :: w) y := by
    simp only [Y, convolutionWeight_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    field_simp
  refine ((hV (w.map Prod.fst) (fun s ↦ γ s * y) Y t hy).const_smul
    (convolutionWeight R φ w y)).congr_deriv ?_
  simp only [Fintype.sum_prod_type, List.map_cons, Finset.smul_sum, smul_smul, hY, Finset.sum_smul]

/-- **Derivatives of convolutions along words.** Let `V w` be bounded functions on `U(A)`, indexed
by words in pairs of indices, such that along every curve with `γ' = γ X` at `t` the derivative of
`V w ∘ γ` at `t` is `∑ X a b • V ((a, b) :: w) (γ t)`. Let `R ≠ 0`, let the weights
`convolutionWeight R φ w` be integrable, and let the functions `y ↦ V w (g y)` be a.e. strongly
measurable. Along a curve with `γ' = γ X` and `‖X‖ ≤ C` near `t`, the convolution
`s ↦ ∫ convolutionWeight R φ w y • V w₁ (γ s y) dy`, for `w₁` the word of the first pairs of the
letters of `w`, has as derivative at `t` the sum of the convolutions for the words `l :: w`, with
coefficients `R ^ 2 * X t d c` for `l = ((a, b), c, d)`. -/
theorem hasDerivAt_integral_convolutionWeight_smul [MeasurableSpace (unitaryGroupOf A)]
    {μ : Measure (unitaryGroupOf A)} {R : ℝ} (hR : R ≠ 0)
    {φ : unitaryGroupOf A → ℂ} {V : List (n × n) → unitaryGroupOf A → F}
    (hV : ∀ (w : List (n × n)) (γ : ℝ → unitaryGroupOf A) (X : Matrix n n ℂ) (t : ℝ),
      HasDerivAt (fun s ↦ mat(γ s)) (mat(γ t) * X) t →
        HasDerivAt (V w ∘ γ) (∑ a, ∑ b, X a b • V ((a, b) :: w) (γ t)) t)
    (hφ : ∀ w, Integrable (convolutionWeight R φ w) μ)
    (hmeas : ∀ w g, AEStronglyMeasurable (fun y ↦ V w (g * y)) μ)
    (hbdd : ∀ w, ∃ M, ∀ g, ‖V w g‖ ≤ M)
    (w : List ((n × n) × n × n)) {γ : ℝ → unitaryGroupOf A} {X : ℝ → Matrix n n ℂ} {C t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ mat(γ s)) (mat(γ s) * X s) s ∧ ‖X s‖ ≤ C) :
    HasDerivAt (fun s ↦ ∫ y, convolutionWeight R φ w y • V (w.map Prod.fst) (γ s * y) ∂μ)
      (∑ l : (n × n) × n × n, ((R : ℂ) ^ 2 * X t l.2.2 l.2.1) •
        ∫ y, convolutionWeight R φ (l :: w) y • V ((l :: w).map Prod.fst) (γ t * y) ∂μ) t := by
  choose M hM using hbdd
  have hint (w : List ((n × n) × n × n)) (g : unitaryGroupOf A) :
      Integrable (fun y ↦ convolutionWeight R φ w y • V (w.map Prod.fst) (g * y)) μ :=
    (hφ w).smul_bdd (M (w.map Prod.fst)) (hmeas _ g) (.of_forall fun y ↦ hM _ _)
  have hF' (l : (n × n) × n × n) : Integrable (fun y ↦ ((R : ℂ) ^ 2 * X t l.2.2 l.2.1) •
      convolutionWeight R φ (l :: w) y • V ((l :: w).map Prod.fst) (γ t * y)) μ :=
    (hint (l :: w) (γ t)).smul _
  have hC : 0 ≤ C := (norm_nonneg _).trans hγ.self_of_nhds.2
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun y ↦ ∑ l : (n × n) × n × n,
      R ^ 2 * C * (‖convolutionWeight R φ (l :: w) y‖ * M ((l :: w).map Prod.fst)))
    hγ (.of_forall fun s ↦ (hint w (γ s)).aestronglyMeasurable) (hint w (γ t))
    (integrable_finsetSum _ fun l _ ↦ hF' l).aestronglyMeasurable ?_
    (integrable_finsetSum _ fun l _ ↦ ((hφ (l :: w)).norm.mul_const _).const_mul _)
    (.of_forall fun y s hs ↦ hasDerivAt_convolutionWeight_smul hR hV w hs.1 y)).2
  · refine h.congr_deriv ?_
    rw [integral_finsetSum _ fun l _ ↦ hF' l]
    simp only [integral_smul]
  · refine .of_forall fun y s hs ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_smul, norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    gcongr
    · exact (norm_apply_le_l2_opNorm _ _ _).trans hs.2
    · exact hM _ _

end Matrix.unitaryGroupOf
