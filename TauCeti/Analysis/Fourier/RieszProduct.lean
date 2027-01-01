/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Entropy.SecondMoment

/-!
# Riesz products and square sums of Fourier coefficients

Let `ψ i`, for `i` in a finite set `s`, be functions bounded by `1` on a finite measure space. A
Riesz product is a function `∏ i ∈ s, (1 + Re (d i * ψ i))` with `‖d i‖ ≤ 1`. If all Riesz products
have integral at most `M`, then the coefficients `∫ f * ψ i` of a function `f` satisfy a bound that
depends only logarithmically on the second moment of `f`: for `f ≥ 0`,
`∑ i ∈ s, ‖∫ f * ψ i‖ ^ 2 ≤ 4 * (∫ f) ^ 2 * log (M * (∫ f ^ 2) / (∫ f) ^ 2)`.
The proof applies the entropy inequality to `f` and the logarithm of a Riesz product.

The integral of a Riesz product of characters is controlled by the integrals of the quotients
`(∏ ψ ∈ t, ψ) / ∏ ψ ∈ u, ψ` over disjoint sets `t` and `u`. If these are at most `δ` in absolute
value, except for `t = u = ∅`, then it exceeds the total mass by at most `(2 ^ #Δ - 1) * δ`. The
case `δ = 0` is that of a dissociated set of characters and an invariant measure. The case of a
small positive `δ` occurs for measures that are only approximately invariant, such as smoothed
uniform measures on Bohr sets.

## Main results

* `TauCeti.sum_norm_integral_mul_sq_le_of_nonneg`: the bound above, for `f ≥ 0`.
* `TauCeti.sum_norm_integral_mul_sq_le`: the same for complex `f`, with constant `64` and an
  additional factor `e` in the logarithm.
* `AddChar.integral_prod_one_add_re_mul_le`: the bound for the integral of a Riesz product of
  characters.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Section 4.5, for
  Riesz products.
* R. Impagliazzo, C. Moore and A. Russell, *An entropic proof of Chang's inequality*, SIAM J.
  Discrete Math. 28 (2014), 173–176, for the use of entropy.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655, Section 6, for
  approximately dissociated characters.
-/

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace TauCeti

section Coefficients

variable {X ι : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {s : Finset ι}
  {ψ : ι → X → ℂ} {M : ℝ}

omit [IsFiniteMeasure ν] in
/-- The factors of a Riesz product differ from `1` by at most `‖d i‖`. -/
private theorem ae_abs_re_mul_le (hψ : ∀ i ∈ s, ∀ᵐ x ∂ν, ‖ψ i x‖ ≤ 1) (d : ι → ℂ) :
    ∀ᵐ x ∂ν, ∀ i ∈ s, |(d i * ψ i x).re| ≤ ‖d i‖ := by
  refine (Finset.eventually_all s).2 fun i hi ↦ (hψ i hi).mono fun x hx ↦ ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

omit [IsFiniteMeasure ν] in
/-- The logarithm of a Riesz product with coefficients of absolute value at most `1 / 2` is
bounded. -/
private theorem ae_norm_sum_log_le (hψ : ∀ i ∈ s, ∀ᵐ x ∂ν, ‖ψ i x‖ ≤ 1) {d : ι → ℂ}
    (hd : ∀ i ∈ s, ‖d i‖ ≤ 1 / 2) :
    ∀ᵐ x ∂ν, ‖∑ i ∈ s, log (1 + (d i * ψ i x).re)‖ ≤ #s := by
  filter_upwards [ae_abs_re_mul_le hψ d] with x hx
  refine (norm_sum_le_of_le s (n := fun _ ↦ (1 : ℝ)) fun i hi ↦ ?_).trans (by simp)
  have h := abs_le.1 ((hx i hi).trans (hd i hi))
  have h1 := sub_sq_le_log_one_add (x := (d i * ψ i x).re) (by linarith)
  have h2 := log_le_sub_one_of_pos (x := 1 + (d i * ψ i x).re) (by linarith)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

omit [IsFiniteMeasure ν] in
/-- The pairing of `f ≥ 0` with the logarithm of a Riesz product, bounded from below by
`log (1 + u) ≥ u - u ^ 2` for `u = Re (d i * ψ i)`. -/
private theorem sum_re_mul_integral_sub_le_integral
    (hψm : ∀ i ∈ s, AEStronglyMeasurable (ψ i) ν) (hψ : ∀ i ∈ s, ∀ᵐ x ∂ν, ‖ψ i x‖ ≤ 1)
    {f : X → ℝ} (hf0 : 0 ≤ᵐ[ν] f) (hf : Integrable f ν) {d : ι → ℂ}
    (hd : ∀ i ∈ s, ‖d i‖ ≤ 1 / 2)
    (hWf : Integrable (fun x ↦ (∑ i ∈ s, log (1 + (d i * ψ i x).re)) * f x) ν) :
    ∑ i ∈ s, ((d i * ∫ x, f x * ψ i x ∂ν).re - ‖d i‖ ^ 2 * ∫ x, f x ∂ν) ≤
      ∫ x, (∑ i ∈ s, log (1 + (d i * ψ i x).re)) * f x ∂ν := by
  have hint (i) (hi : i ∈ s) : Integrable (fun x ↦ d i * (f x * ψ i x)) ν :=
    (hf.ofReal.mul_bdd (hψm i hi) (hψ i hi)).const_mul (d i)
  have hre (i) (hi : i ∈ s) : Integrable (fun x ↦ (d i * (f x * ψ i x)).re) ν := (hint i hi).re
  have hint' (i) (hi : i ∈ s) :
      Integrable (fun x ↦ (d i * (f x * ψ i x)).re - ‖d i‖ ^ 2 * f x) ν :=
    (hre i hi).sub (hf.const_mul _)
  calc _ = ∫ x, ∑ i ∈ s, ((d i * (f x * ψ i x)).re - ‖d i‖ ^ 2 * f x) ∂ν := by
        rw [integral_finsetSum _ hint']
        refine sum_congr rfl fun i hi ↦ ?_
        rw [integral_sub (hre i hi) (hf.const_mul _), integral_const_mul, ← integral_const_mul]
        congr 1
        exact (integral_re (hint i hi)).symm
    _ ≤ _ := by
        refine integral_mono_ae (integrable_finsetSum _ hint') hWf ?_
        filter_upwards [ae_abs_re_mul_le hψ d, hf0] with x hx (hfx : 0 ≤ f x)
        rw [sum_mul]
        refine sum_le_sum fun i hi ↦ ?_
        have hxi := abs_le.1 (hx i hi)
        have h := sub_sq_le_log_one_add (x := (d i * ψ i x).re) (by linarith [hd i hi])
        have hsq : (d i * ψ i x).re ^ 2 ≤ ‖d i‖ ^ 2 := sq_le_sq' hxi.1 hxi.2
        rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm (f x), ← sub_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hfx

/-- The entropy inequality for `f` and the logarithm of the Riesz product with coefficients
`d i`. -/
private theorem sum_re_mul_integral_sub_le (hψm : ∀ i ∈ s, AEStronglyMeasurable (ψ i) ν)
    (hψ : ∀ i ∈ s, ∀ᵐ x ∂ν, ‖ψ i x‖ ≤ 1)
    (hM : ∀ d : ι → ℂ, (∀ i ∈ s, ‖d i‖ ≤ 1) → ∫ x, ∏ i ∈ s, (1 + (d i * ψ i x).re) ∂ν ≤ M)
    {f : X → ℝ} (hf0 : 0 ≤ᵐ[ν] f) (hf : MemLp f 2 ν) (hp : 0 < ∫ x, f x ∂ν) {d : ι → ℂ}
    (hd : ∀ i ∈ s, ‖d i‖ ≤ 1 / 2) :
    ∑ i ∈ s, ((d i * ∫ x, f x * ψ i x ∂ν).re - ‖d i‖ ^ 2 * ∫ x, f x ∂ν) ≤
      (∫ x, f x ∂ν) * log (M * (∫ x, f x ^ 2 ∂ν) / (∫ x, f x ∂ν) ^ 2) := by
  have hfi : Integrable f ν := hf.integrable one_le_two
  have hν : NeZero ν := ⟨fun h ↦ by simp [h] at hp⟩
  let W (x : X) : ℝ := ∑ i ∈ s, log (1 + (d i * ψ i x).re)
  have hWm : AEStronglyMeasurable W ν :=
    Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦ (measurable_log.comp_aemeasurable
      ((Complex.measurable_re.comp_aemeasurable
        ((hψm i hi).const_mul (d i)).aemeasurable).const_add 1)).aestronglyMeasurable
  have hWb : ∀ᵐ x ∂ν, ‖W x‖ ≤ #s := ae_norm_sum_log_le hψ hd
  have hWi : Integrable (fun x ↦ exp (W x)) ν :=
    .of_bound (continuous_exp.comp_aestronglyMeasurable hWm) (exp #s) <| hWb.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_exp]
      exact exp_le_exp.2 ((le_abs_self _).trans hx)
  have hWf : Integrable (fun x ↦ W x * f x) ν := hfi.bdd_mul hWm hWb
  refine (sum_re_mul_integral_sub_le_integral hψm hψ hf0 hfi hd hWf).trans
    ((ν.integral_mul_le_integral_mul_log_integral_exp_mul hf0 hf hWi hWf).trans ?_)
  have hWexp : (fun x ↦ exp (W x)) =ᵐ[ν] fun x ↦ ∏ i ∈ s, (1 + (d i * ψ i x).re) := by
    filter_upwards [ae_abs_re_mul_le hψ d] with x hx
    simp only [W, exp_sum]
    exact prod_congr rfl fun i hi ↦ exp_log (by linarith [abs_le.1 (hx i hi), hd i hi])
  have hZ : ∫ x, exp (W x) ∂ν ≤ M :=
    (integral_congr_ae hWexp).trans_le (hM d fun i hi ↦ (hd i hi).trans (by norm_num))
  have hE := hf.integral_sq_pos_of_integral_ne_zero hp.ne'
  have hexp := integral_exp_pos hWi
  gcongr

/-- **Square sums of coefficients of a nonnegative function.** Let `ψ i` be functions bounded by `1`
such that every Riesz product `∏ i ∈ s, (1 + Re (d i * ψ i))` with `‖d i‖ ≤ 1` has integral at most
`M`. Then every nonnegative square-integrable `f` satisfies
`∑ i ∈ s, ‖∫ f * ψ i‖ ^ 2 ≤ 4 * (∫ f) ^ 2 * log (M * (∫ f ^ 2) / (∫ f) ^ 2)`. -/
theorem sum_norm_integral_mul_sq_le_of_nonneg (hψm : ∀ i ∈ s, AEStronglyMeasurable (ψ i) ν)
    (hψ : ∀ i ∈ s, ∀ᵐ x ∂ν, ‖ψ i x‖ ≤ 1)
    (hM : ∀ d : ι → ℂ, (∀ i ∈ s, ‖d i‖ ≤ 1) → ∫ x, ∏ i ∈ s, (1 + (d i * ψ i x).re) ∂ν ≤ M)
    {f : X → ℝ} (hf0 : 0 ≤ᵐ[ν] f) (hf : MemLp f 2 ν) :
    ∑ i ∈ s, ‖∫ x, f x * ψ i x ∂ν‖ ^ 2 ≤
      4 * (∫ x, f x ∂ν) ^ 2 * log (M * (∫ x, f x ^ 2 ∂ν) / (∫ x, f x ∂ν) ^ 2) := by
  have hfi : Integrable f ν := hf.integrable one_le_two
  have hF (i) (hi : i ∈ s) : ‖∫ x, f x * ψ i x ∂ν‖ ≤ ∫ x, f x ∂ν := by
    refine norm_integral_le_of_norm_le hfi ?_
    filter_upwards [hψ i hi, hf0] with x hx (hfx : 0 ≤ f x)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfx]
    exact mul_le_of_le_one_right hfx hx
  rcases (integral_nonneg_of_ae hf0).eq_or_lt with hp | hp
  · rw [← hp] at hF ⊢
    simpa using (sum_eq_zero fun i hi ↦ by simp [norm_le_zero_iff.1 (hF i hi)]).le
  set p := ∫ x, f x ∂ν
  set F : ι → ℂ := fun i ↦ ∫ x, f x * ψ i x ∂ν
  -- The optimal choice is `d i = conj (F i) / (2 p)`.
  have h := sum_re_mul_integral_sub_le hψm hψ hM hf0 hf hp (d := fun i ↦ conj (F i) / (2 * p : ℝ))
    fun i hi ↦ by
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_le_iff₀ (by positivity)]
      linarith [hF i hi]
  have hterm (i : ι) : ((conj (F i) / (2 * p : ℝ)) * F i).re -
      ‖conj (F i) / (2 * p : ℝ)‖ ^ 2 * p = ‖F i‖ ^ 2 / (4 * p) := by
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  rw [sum_congr rfl fun i _ ↦ hterm i, ← sum_div, div_le_iff₀ (by positivity)] at h
  linarith

/-- The bound for a nonnegative function `h` dominated by `‖f‖`, in terms of `f`. -/
private theorem sum_norm_integral_mul_sq_le_of_le_norm
    (hψm : ∀ i ∈ s, AEStronglyMeasurable (ψ i) ν) (hψ : ∀ i ∈ s, ∀ᵐ x ∂ν, ‖ψ i x‖ ≤ 1)
    (hM : ∀ d : ι → ℂ, (∀ i ∈ s, ‖d i‖ ≤ 1) → ∫ x, ∏ i ∈ s, (1 + (d i * ψ i x).re) ∂ν ≤ M)
    {f : X → ℂ} (hf : MemLp f 2 ν) (hP : 0 < ∫ x, ‖f x‖ ∂ν) {h : X → ℝ}
    (hm : AEStronglyMeasurable h ν) (h0 : ∀ x, 0 ≤ h x) (hhf : ∀ x, h x ≤ ‖f x‖) :
    ∑ i ∈ s, ‖∫ x, h x * ψ i x ∂ν‖ ^ 2 ≤
      4 * (∫ x, ‖f x‖ ∂ν) ^ 2 *
        log (exp 1 * (M * (∫ x, ‖f x‖ ^ 2 ∂ν) / (∫ x, ‖f x‖ ∂ν) ^ 2)) := by
  have hh : MemLp h 2 ν := hf.mono hm (.of_forall fun x ↦ by
    simpa [abs_of_nonneg (h0 x)] using hhf x)
  refine (sum_norm_integral_mul_sq_le_of_nonneg hψm hψ hM (.of_forall h0) hh).trans ?_
  set P := ∫ x, ‖f x‖ ∂ν
  set E := ∫ x, ‖f x‖ ^ 2 ∂ν
  set p := ∫ x, h x ∂ν
  set e := ∫ x, h x ^ 2 ∂ν
  have hpP : p ≤ P := integral_mono (hh.integrable one_le_two) (hf.integrable one_le_two).norm hhf
  have heE : e ≤ E := integral_mono hh.integrable_sq hf.norm.integrable_sq
    fun x ↦ pow_le_pow_left₀ (h0 x) (hhf x) 2
  have hp0 : 0 ≤ p := integral_nonneg h0
  have hmass : ν.real Set.univ ≤ M := by simpa using hM 0 (by simp)
  -- By the Cauchy–Schwarz inequality `P ^ 2 ≤ M * E`, so the last logarithm is at least `1`.
  have hCS : P ^ 2 ≤ M * E := by
    have h := sq_integral_mul_le_integral_sq_mul_integral_sq hf.norm (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, smul_eq_mul] at h
    have hE : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have hME : 0 < M * E := (pow_pos hP 2).trans_le hCS
  have hlog : 0 ≤ log (M * E / P ^ 2) := log_nonneg ((one_le_div (pow_pos hP 2)).2 hCS)
  rw [log_mul (exp_pos 1).ne' (by positivity), log_exp, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_four
  rcases hp0.eq_or_lt with hp | hp
  · rw [← hp, zero_pow two_ne_zero, zero_mul]
    positivity
  have he : 0 < e := hh.integral_sq_pos_of_integral_ne_zero hp.ne'
  have hM0 : 0 < M := pos_of_mul_pos_left hME (he.le.trans heE)
  -- Compare the logarithms: `log (P ^ 2 / p ^ 2) ≤ P ^ 2 / p ^ 2 - 1`.
  have h1 : log (M * e / p ^ 2) ≤ log (M * E / P ^ 2) + (P ^ 2 / p ^ 2 - 1) := by
    refine le_trans ?_ (add_le_add_right (log_le_sub_one_of_pos (by positivity)) _)
    rw [← log_mul (by positivity) (by positivity), div_mul_div_cancel₀ (by positivity)]
    gcongr
  calc p ^ 2 * log (M * e / p ^ 2)
      ≤ p ^ 2 * (log (M * E / P ^ 2) + (P ^ 2 / p ^ 2 - 1)) := by gcongr
    _ = p ^ 2 * log (M * E / P ^ 2) + (P ^ 2 - p ^ 2) := by field_simp
    _ ≤ P ^ 2 * log (M * E / P ^ 2) + P ^ 2 := by gcongr; linarith [sq_nonneg p]
    _ = P ^ 2 * (1 + log (M * E / P ^ 2)) := by ring

omit [IsFiniteMeasure ν] in
/-- The decomposition of a complex function into the positive and negative parts of its real and
imaginary parts. -/
private theorem exists_eq_sum_four_mul {f : X → ℂ} (hf : AEStronglyMeasurable f ν) :
    ∃ (c : Fin 4 → ℂ) (h : Fin 4 → X → ℝ), (∀ j, ‖c j‖ = 1) ∧
      (∀ j, AEStronglyMeasurable (h j) ν) ∧ (∀ j x, 0 ≤ h j x) ∧ (∀ j x, h j x ≤ ‖f x‖) ∧
      ∀ x, f x = ∑ j, c j * h j x := by
  have hre := Complex.continuous_re.comp_aestronglyMeasurable hf
  have him := Complex.continuous_im.comp_aestronglyMeasurable hf
  have hle {a b : ℝ} (h : |a| ≤ b) : a⁺ ≤ b ∧ a⁻ ≤ b := by
    rw [posPart_def, negPart_def]
    have := abs_le.1 h
    constructor <;> refine sup_le ?_ ?_ <;> linarith
  refine ⟨![1, -1, Complex.I, -Complex.I], ![fun x ↦ (f x).re⁺, fun x ↦ (f x).re⁻,
    fun x ↦ (f x).im⁺, fun x ↦ (f x).im⁻], ?_, ?_, ?_, ?_, fun x ↦ ?_⟩
  · simp [Fin.forall_fin_succ]
  · simp only [Fin.forall_fin_succ]
    exact ⟨continuous_posPart.comp_aestronglyMeasurable hre,
      continuous_negPart.comp_aestronglyMeasurable hre,
      continuous_posPart.comp_aestronglyMeasurable him,
      continuous_negPart.comp_aestronglyMeasurable him, fun j ↦ j.elim0⟩
  · simp [Fin.forall_fin_succ, posPart_nonneg, negPart_nonneg]
  · simp only [Fin.forall_fin_succ]
    exact ⟨fun x ↦ (hle (Complex.abs_re_le_norm (f x))).1,
      fun x ↦ (hle (Complex.abs_re_le_norm (f x))).2,
      fun x ↦ (hle (Complex.abs_im_le_norm (f x))).1,
      fun x ↦ (hle (Complex.abs_im_le_norm (f x))).2, fun j ↦ j.elim0⟩
  · have h1 := posPart_sub_negPart (f x).re
    have h2 := posPart_sub_negPart (f x).im
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    apply Complex.ext <;> simp <;> linarith

/-- **Square sums of coefficients.** Let `ψ i` be functions bounded by `1` such that every Riesz
product `∏ i ∈ s, (1 + Re (d i * ψ i))` with `‖d i‖ ≤ 1` has integral at most `M`. Then every
square-integrable complex function `f` satisfies
`∑ i ∈ s, ‖∫ f * ψ i‖ ^ 2 ≤ 64 * (∫ ‖f‖) ^ 2 * log (e * (M * (∫ ‖f‖ ^ 2) / (∫ ‖f‖) ^ 2))`. -/
theorem sum_norm_integral_mul_sq_le (hψm : ∀ i ∈ s, AEStronglyMeasurable (ψ i) ν)
    (hψ : ∀ i ∈ s, ∀ᵐ x ∂ν, ‖ψ i x‖ ≤ 1)
    (hM : ∀ d : ι → ℂ, (∀ i ∈ s, ‖d i‖ ≤ 1) → ∫ x, ∏ i ∈ s, (1 + (d i * ψ i x).re) ∂ν ≤ M)
    {f : X → ℂ} (hf : MemLp f 2 ν) :
    ∑ i ∈ s, ‖∫ x, f x * ψ i x ∂ν‖ ^ 2 ≤
      64 * (∫ x, ‖f x‖ ∂ν) ^ 2 *
        log (exp 1 * (M * (∫ x, ‖f x‖ ^ 2 ∂ν) / (∫ x, ‖f x‖ ∂ν) ^ 2)) := by
  have hfi : Integrable f ν := hf.integrable one_le_two
  rcases (show 0 ≤ ∫ x, ‖f x‖ ∂ν from integral_nonneg fun _ ↦ norm_nonneg _).eq_or_lt with
    hP | hP
  · have h0 : f =ᵐ[ν] 0 := ((integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hfi.norm).1
      hP.symm).mono fun x hx ↦ norm_eq_zero.1 hx
    have hz (i : ι) : ∫ x, f x * ψ i x ∂ν = 0 :=
      integral_eq_zero_of_ae (h0.mono fun x hx ↦ by simp [hx])
    simp [hz, ← hP]
  obtain ⟨c, h, hc, hm, h0, hhf, hsum⟩ := exists_eq_sum_four_mul hf.aestronglyMeasurable
  have hhi (j : Fin 4) : Integrable (h j) ν :=
    hfi.norm.mono' (hm j) (.of_forall fun x ↦ by
      simpa [abs_of_nonneg (h0 j x)] using hhf j x)
  have hsplit (i) (hi : i ∈ s) : ‖∫ x, f x * ψ i x ∂ν‖ ^ 2 ≤
      4 * ∑ j, ‖∫ x, h j x * ψ i x ∂ν‖ ^ 2 := by
    have hint (j : Fin 4) : Integrable (fun x ↦ c j * (h j x * ψ i x)) ν :=
      ((hhi j).ofReal.mul_bdd (hψm i hi) (hψ i hi)).const_mul (c j)
    have h1 : ∫ x, f x * ψ i x ∂ν = ∑ j, c j * ∫ x, h j x * ψ i x ∂ν := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ ↦ hint j]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [show f x = _ from hsum x, sum_mul, mul_assoc])
    rw [h1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [hc] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4)))
      (f := fun j ↦ ‖∫ x, h j x * ψ i x ∂ν‖)
  calc ∑ i ∈ s, ‖∫ x, f x * ψ i x ∂ν‖ ^ 2
      ≤ ∑ i ∈ s, 4 * ∑ j, ‖∫ x, h j x * ψ i x ∂ν‖ ^ 2 := sum_le_sum hsplit
    _ = 4 * ∑ j, ∑ i ∈ s, ‖∫ x, h j x * ψ i x ∂ν‖ ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ 4 * ∑ _j : Fin 4, 4 * (∫ x, ‖f x‖ ∂ν) ^ 2 *
          log (exp 1 * (M * (∫ x, ‖f x‖ ^ 2 ∂ν) / (∫ x, ‖f x‖ ∂ν) ^ 2)) := by
        gcongr with j _
        exact sum_norm_integral_mul_sq_le_of_le_norm hψm hψ hM hf hP (hm j) (h0 j) (hhf j)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Coefficients

end TauCeti

/-- One step of the induction for Riesz products: a factor `1 + Re (a * φ)` with `‖a‖ ≤ 1` at most
doubles a bound for the integrals of `g`, `φ * g` and `conj φ * g`. -/
private theorem norm_integral_mul_one_add_re_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g φ : X → ℂ} {a : ℂ} {B : ℝ} (ha : ‖a‖ ≤ 1) (i0 : Integrable g ν)
    (i1 : Integrable (fun x ↦ φ x * g x) ν) (i2 : Integrable (fun x ↦ conj (φ x) * g x) ν)
    (h0 : ‖∫ x, g x ∂ν‖ ≤ B) (h1 : ‖∫ x, φ x * g x ∂ν‖ ≤ B)
    (h2 : ‖∫ x, conj (φ x) * g x ∂ν‖ ≤ B) :
    ‖∫ x, g x * ((1 + (a * φ x).re : ℝ) : ℂ) ∂ν‖ ≤ 2 * B := by
  have hexp (x : X) : g x * ((1 + (a * φ x).re : ℝ) : ℂ) =
      g x + a / 2 * (φ x * g x) + conj a / 2 * (conj (φ x) * g x) := by
    push_cast
    rw [Complex.re_eq_add_conj, map_mul]
    ring
  have i1' : Integrable (fun x ↦ a / 2 * (φ x * g x)) ν := i1.const_mul _
  have i01 : Integrable (fun x ↦ g x + a / 2 * (φ x * g x)) ν := i0.add i1'
  simp_rw [hexp]
  rw [integral_add i01 (i2.const_mul _), integral_add i0 i1', integral_const_mul,
    integral_const_mul]
  have hn1 : ‖a / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hn2 : ‖conj a / 2‖ ≤ 1 / 2 := by
    rwa [norm_div, RCLike.norm_conj, ← norm_div]
  refine (norm_add₃_le ..).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_mul hn1 h1 (norm_nonneg _) (by norm_num),
    mul_le_mul hn2 h2 (norm_nonneg _) (by norm_num)]

namespace AddChar

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] {ν : Measure G} [IsFiniteMeasure ν]
  {Δ : Finset (AddChar G Circle)} {δ : ℝ}

/-- The Riesz product of finitely many measurable characters is integrable. -/
private theorem integrable_prod_one_add_re
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) ν) {d : AddChar G Circle → ℂ}
    (hd : ∀ ψ ∈ Δ, ‖d ψ‖ ≤ 1) :
    Integrable (fun x ↦ ∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re)) ν := by
  refine .of_bound (Finset.aestronglyMeasurable_fun_prod _ fun ψ hψ ↦ ?_) (∏ _ψ ∈ Δ, 2)
    (.of_forall fun x ↦ ?_)
  · exact (Complex.continuous_re.comp_aestronglyMeasurable
      ((hmeas ψ hψ).const_mul (d ψ))).const_add 1
  · rw [norm_prod]
    gcongr with ψ hψ
    refine (norm_add_le _ _).trans ?_
    have h : |(d ψ * ψ x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by simpa using hd ψ hψ)
    rw [norm_one, Real.norm_eq_abs]
    linarith

/-- The integral of a character `χ` times a Riesz product is at most `2 ^ #Δ * δ`, if the integrals
of all products of `χ` with a signed product of elements of `Δ` are at most `δ`. -/
private theorem norm_integral_mul_prod_one_add_re_le
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) ν) {χ : AddChar G Circle}
    (hχ : AEStronglyMeasurable (fun x ↦ (χ x : ℂ)) ν)
    (h : ∀ t u : Finset (AddChar G Circle), t ⊆ Δ → u ⊆ Δ → Disjoint t u →
      ‖∫ x, ((χ * ((∏ ψ ∈ t, ψ) / ∏ ψ ∈ u, ψ) : AddChar G Circle) x : ℂ) ∂ν‖ ≤ δ)
    {d : AddChar G Circle → ℂ} (hd : ∀ ψ ∈ Δ, ‖d ψ‖ ≤ 1) :
    ‖∫ x, (χ x : ℂ) * ((∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) : ℝ) : ℂ) ∂ν‖ ≤ 2 ^ #Δ * δ := by
  classical
  induction Δ using Finset.induction_on generalizing χ with
  | empty => simpa using h ∅ ∅ subset_rfl subset_rfl (disjoint_empty_left _)
  | insert φ Δ hφ ih =>
    simp only [mem_insert, forall_eq_or_imp] at hmeas hd
    have hconj := Complex.continuous_conj.comp_aestronglyMeasurable hmeas.1
    -- The products of `χ` with `φ` and with its inverse are again characters.
    have e1 (x : G) : ((χ * φ : AddChar G Circle) x : ℂ) = φ x * χ x := by
      rw [mul_apply, Circle.coe_mul, mul_comm]
    have e2 (x : G) : ((χ / φ : AddChar G Circle) x : ℂ) = conj (φ x : ℂ) * χ x := by
      rw [div_apply', div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, mul_comm]
    have hχ1 : AEStronglyMeasurable (fun x ↦ ((χ * φ : AddChar G Circle) x : ℂ)) ν :=
      (hmeas.1.mul hχ).congr (.of_forall fun x ↦ (e1 x).symm)
    have hχ2 : AEStronglyMeasurable (fun x ↦ ((χ / φ : AddChar G Circle) x : ℂ)) ν :=
      (hconj.mul hχ).congr (.of_forall fun x ↦ (e2 x).symm)
    have h0 := ih hmeas.2 hχ (fun t u ht hu ↦ h t u (ht.trans (subset_insert _ _))
      (hu.trans (subset_insert _ _))) hd.2
    have h1 := ih hmeas.2 hχ1 (fun t u ht hu htu ↦ by
      simpa only [prod_insert fun h ↦ hφ (ht h), mul_assoc, mul_div_assoc] using h (insert φ t) u
        (insert_subset_insert _ ht) (hu.trans (subset_insert _ _))
        (disjoint_insert_left.2 ⟨fun h ↦ hφ (hu h), htu⟩)) hd.2
    have h2 := ih hmeas.2 hχ2 (fun t u ht hu htu ↦ by
      have he : χ / φ * ((∏ ψ ∈ t, ψ) / ∏ ψ ∈ u, ψ) =
          χ * ((∏ ψ ∈ t, ψ) / ∏ ψ ∈ insert φ u, ψ) := by
        rw [prod_insert fun h ↦ hφ (hu h), div_mul_div_comm, mul_div_assoc]
      rw [he]
      exact h t (insert φ u) (ht.trans (subset_insert _ _)) (insert_subset_insert _ hu)
        (disjoint_insert_right.2 ⟨fun h ↦ hφ (ht h), htu⟩)) hd.2
    simp only [e1, e2, mul_assoc] at h1 h2
    have i0 : Integrable
        (fun x ↦ (χ x : ℂ) * ((∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) : ℝ) : ℂ)) ν :=
      (integrable_prod_one_add_re hmeas.2 hd.2).ofReal.bdd_mul hχ
        (.of_forall fun x ↦ (Circle.norm_coe _).le)
    have hstep := norm_integral_mul_one_add_re_le hd.1 i0
      (i0.bdd_mul hmeas.1 (.of_forall fun x ↦ (Circle.norm_coe _).le))
      (i0.bdd_mul (c := 1) hconj (.of_forall fun x ↦ by simp)) h0 h1 h2
    rw [card_insert_of_notMem hφ, pow_succ', mul_assoc]
    simpa only [prod_insert hφ, mul_comm (1 + (d φ * φ _).re), Complex.ofReal_mul, mul_assoc]
      using hstep

/-- **The mass of a Riesz product of approximately dissociated characters.** Let `Δ` be a finite set
of characters such that `(∏ ψ ∈ t, ψ) / ∏ ψ ∈ u, ψ` has integral at most `δ` in absolute value for
all disjoint `t, u ⊆ Δ` that are not both empty. Then, for `‖d ψ‖ ≤ 1`, the Riesz product
`∏ ψ ∈ Δ, (1 + Re (d ψ * ψ))` has integral at most `ν(G) + (2 ^ #Δ - 1) * δ`. -/
theorem integral_prod_one_add_re_mul_le
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) ν)
    (h : ∀ t u : Finset (AddChar G Circle), t ⊆ Δ → u ⊆ Δ → Disjoint t u →
      (t.Nonempty ∨ u.Nonempty) →
        ‖∫ x, (((∏ ψ ∈ t, ψ) / ∏ ψ ∈ u, ψ : AddChar G Circle) x : ℂ) ∂ν‖ ≤ δ)
    {d : AddChar G Circle → ℂ} (hd : ∀ ψ ∈ Δ, ‖d ψ‖ ≤ 1) :
    ∫ x, ∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) ∂ν ≤ ν.real Set.univ + (2 ^ #Δ - 1) * δ := by
  classical
  induction Δ using Finset.induction_on with
  | empty => simp
  | insert φ Δ hφ ih =>
    simp only [mem_insert, forall_eq_or_imp] at hmeas hd
    have h0 := ih hmeas.2 (fun t u ht hu ↦ h t u (ht.trans (subset_insert _ _))
      (hu.trans (subset_insert _ _))) hd.2
    have h1 := norm_integral_mul_prod_one_add_re_le hmeas.2 hmeas.1 (δ := δ)
      (fun t u ht hu htu ↦ by
        simpa only [prod_insert fun h ↦ hφ (ht h), mul_div_assoc] using h (insert φ t) u
          (insert_subset_insert _ ht) (hu.trans (subset_insert _ _))
          (disjoint_insert_left.2 ⟨fun h ↦ hφ (hu h), htu⟩) (.inl (insert_nonempty _ _))) hd.2
    -- The Riesz product grows by the real part of `d φ * φ * ∏ ψ ∈ Δ, (1 + Re (d ψ * ψ))`.
    have i0 := integrable_prod_one_add_re hmeas.2 hd.2
    have i1 : Integrable
        (fun x ↦ d φ * ((φ x : ℂ) * ((∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) : ℝ) : ℂ))) ν :=
      (i0.ofReal.bdd_mul hmeas.1 (.of_forall fun x ↦ (Circle.norm_coe _).le)).const_mul (d φ)
    have i1' : Integrable
        (fun x ↦ (d φ * ((φ x : ℂ) * ((∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) : ℝ) : ℂ))).re) ν := i1.re
    have hexp (x : G) : ∏ ψ ∈ insert φ Δ, (1 + (d ψ * ψ x).re) =
        ∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) +
          (d φ * ((φ x : ℂ) * ((∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) : ℝ) : ℂ))).re := by
      rw [prod_insert hφ, ← mul_assoc, Complex.re_mul_ofReal]
      ring
    simp_rw [hexp]
    rw [integral_add i0 i1', card_insert_of_notMem hφ, pow_succ]
    have h2 : ∫ x, (d φ * ((φ x : ℂ) * ((∏ ψ ∈ Δ, (1 + (d ψ * ψ x).re) : ℝ) : ℂ))).re ∂ν ≤
        2 ^ #Δ * δ := by
      refine (integral_re i1).trans_le ((RCLike.re_le_norm _).trans ?_)
      rw [integral_const_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hd.1).trans h1
    linarith

end AddChar
