/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `L²` pairings, membership and pointwise bounds

The `L²` inner product of real functions `f` and `d` is `∫ f g` for any `g` equal to `d` almost
everywhere (`MeasureTheory.L2.inner_eq_integral_mul`). In real or complex `L²`, if a real function
`h` represents `u`, then `⟪u, f⟫ = ∫ h f dμ` (`MeasureTheory.L2.inner_eq_integral_algebraMap_mul`).

For functions into real Hilbert spaces with Hölder-conjugate integrability exponents,
`MeasureTheory.MemLp.inner_integral_inner_smul_comm` proves that the two uncentred
cross-covariance operators are adjoint.

A real function bounded in `L¹ ∩ L^∞` is
in `L²`, with `‖f‖₂ ≤ √(M A)` when `∫ |f| ≤ A` and `|f| ≤ M` almost everywhere
(`TauCeti.memLp_two_of_bounds`). A bounded function on a set of finite measure, extended by zero,
is in `L²` (`TauCeti.memLp_two_indicator`). If `C ≥ 0`, `g² ≤ C ∫_s g²` on `s`, and `∫_s g² = g a`
for some `a ∈ s`, then `|g x| ≤ C` for every `x ∈ s` (`TauCeti.abs_apply_le_of_setIntegral_sq_eq`).
For functions with values in a real or complex inner product space, the integral of the pointwise
inner product is recovered from integrals of squared norms by polarization
(`MeasureTheory.MemLp.integral_inner_eq_sum_integral_norm_sq_div_four`, and for products of real
functions `MeasureTheory.MemLp.integral_mul_eq_integral_sq_sub_integral_sq_div_four`), and a bound
`c ‖f x‖² ≤ Re ⟪g x, f x⟫` for almost every `x` gives `c ‖f‖² ≤ Re ⟪g, f⟫` in `L²`
(`MeasureTheory.L2.mul_norm_sq_le_re_inner_of_ae`).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Let `φ` and `ψ` take values in real Hilbert spaces and have Hölder-conjugate integrability
exponents. The uncentred cross-covariance operators `h ↦ ∫ ⟪h, φ⟫ • ψ dμ` and
`g ↦ ∫ ⟪g, ψ⟫ • φ dμ` are adjoint to each other. -/
theorem MeasureTheory.MemLp.inner_integral_inner_smul_comm {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {p q : ℝ≥0∞} [p.HolderConjugate q] {φ : α → H} {ψ : α → G}
    (hφ : MemLp φ p μ) (hψ : MemLp ψ q μ) (h : H) (g : G) :
    ⟪g, ∫ ω, ⟪h, φ ω⟫_ℝ • ψ ω ∂μ⟫_ℝ = ⟪h, ∫ ω, ⟪g, ψ ω⟫_ℝ • φ ω ∂μ⟫_ℝ := by
  have h₁ : Integrable (fun ω ↦ ⟪h, φ ω⟫_ℝ • ψ ω) μ := (hφ.const_inner h).integrable_smul hψ
  have : q.HolderConjugate p := ENNReal.HolderTriple.symm
  have h₂ : Integrable (fun ω ↦ ⟪g, ψ ω⟫_ℝ • φ ω) μ := (hψ.const_inner g).integrable_smul hφ
  rw [← integral_inner h₁, ← integral_inner h₂]
  simp only [real_inner_smul_right, mul_comm]

/-- The `L²` pairing with an element equal almost everywhere to `g` is `∫ f g`. -/
theorem MeasureTheory.L2.inner_eq_integral_mul {f d : Lp ℝ 2 μ} {g : α → ℝ}
    (hd : (d : α → ℝ) =ᵐ[μ] g) : ⟪f, d⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (hd.mono fun x hx ↦ ?_)
  simp [hx, mul_comm]

/-- If `u` agrees almost everywhere with a real function `h` in `L²(μ; 𝕜)`, then
`⟪u, f⟫ = ∫ h f dμ` for every `f` in that space. Conjugation fixes the real values of `h`. -/
theorem MeasureTheory.L2.inner_eq_integral_algebraMap_mul {𝕜 : Type*} [RCLike 𝕜]
    {h : α → ℝ} {u : Lp 𝕜 2 μ}
    (hu : u =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (h x)) (f : Lp 𝕜 2 μ) :
    ⟪u, f⟫_𝕜 = ∫ x, algebraMap ℝ 𝕜 (h x) * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  rw [hx, RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]

/-- If `c ‖f x‖² ≤ Re ⟪g x, f x⟫` for almost every `x`, then `c ‖f‖² ≤ Re ⟪g, f⟫` in `L²`, for
functions `f`, `g` in `L²` with values in a real or complex inner product space and a real `c` of
any sign. -/
theorem MeasureTheory.L2.mul_norm_sq_le_re_inner_of_ae {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f g : Lp E 2 μ} {c : ℝ}
    (h : ∀ᵐ x ∂μ, c * ‖f x‖ ^ 2 ≤ RCLike.re ⟪g x, f x⟫_𝕜) :
    c * ‖f‖ ^ 2 ≤ RCLike.re ⟪g, f⟫_𝕜 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul, L2.inner_def,
    ← integral_re (L2.integrable_inner g f)]
  exact integral_mono_ae (((Lp.memLp f).integrable_norm_pow two_ne_zero).const_mul c)
    (L2.integrable_inner g f).re h

namespace TauCeti

/-- A real function bounded in `L¹ ∩ L^∞` is in `L²`, with `‖f‖₂ ≤ √(M A)`. -/
theorem memLp_two_of_bounds {f : α → ℝ} {A M : ℝ} (hM0 : 0 ≤ M) (hf : Integrable f μ)
    (hA : ∫ y, ‖f y‖ ∂μ ≤ A) (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) :
    ∃ hm : MemLp f 2 μ, ‖hm.toLp f‖ ≤ √(M * A) := by
  have hM' : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ENNReal.ofReal M := hM.mono fun y hy ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy
  refine ⟨hf.1.memLp_two_of_ae_enorm_le_of_lintegral_ne_top hM' ENNReal.ofReal_ne_top
    hf.hasFiniteIntegral.ne, (le_abs_self _).trans (Real.abs_le_sqrt ?_)⟩
  have h := hf.1.eLpNorm_two_sq_le_mul_lintegral_of_ae_enorm_le hM'
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hf, ← ENNReal.ofReal_mul hM0] at h
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow]
  calc (eLpNorm f 2 μ ^ 2).toReal ≤ M * ∫ y, ‖f y‖ ∂μ :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (integral_nonneg fun _ ↦ norm_nonneg _)) h
    _ ≤ M * A := mul_le_mul_of_nonneg_left hA hM0

/-- A bounded function on a set of finite measure, extended by zero, is in `L²`. -/
theorem memLp_two_indicator {g : α → ℝ} {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ y ∈ s, ‖g y‖ ≤ C) :
    MemLp (s.indicator g) 2 μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).2
    (MemLp.of_bound hg.restrict C (ae_restrict_of_forall_mem hs hC))

/-- Suppose `C ≥ 0` and the square of a real function at every point of a set is bounded
by `C` times the integral of its square over that set. If this integral equals the function's
value at a point of the set, its absolute value is at most `C` at every point of the set. -/
theorem abs_apply_le_of_setIntegral_sq_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {g : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ s, (g x) ^ 2 ≤ C * ∫ y in s, (g y) ^ 2 ∂μ)
    {a : X} (ha : a ∈ s) (hrep : (∫ x in s, (g x) ^ 2 ∂μ) = g a)
    {x : X} (hx : x ∈ s) : |g x| ≤ C := by
  have ha' := hbound a ha
  have hga := mul_le_mul_of_nonneg_left (le_abs_self (g a)) hC
  rw [hrep, ← sq_abs] at ha'
  have haC : |g a| ≤ C := by nlinarith [abs_nonneg (g a)]
  apply (sq_le_sq₀ (abs_nonneg _) hC).mp
  rw [sq_abs]
  calc
    (g x) ^ 2 ≤ C * g a := hrep ▸ hbound x hx
    _ ≤ C * |g a| := hga
    _ ≤ C ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left haC hC

end TauCeti

open RCLike in
/-- **Polarization for integrals of inner products**: for `f, g ∈ L²`, the integral of the
pointwise inner product is the combination of the integrals of `‖f ± g‖ ^ 2` and `‖f ± I • g‖ ^ 2`
given by the polarization identity. Over `ℝ` the terms with `I` vanish. -/
theorem MeasureTheory.MemLp.integral_inner_eq_sum_integral_norm_sq_div_four {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f g : α → E} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ∫ x, ⟪f x, g x⟫_𝕜 ∂μ =
      (((∫ x, ‖f x + g x‖ ^ 2 ∂μ : ℝ) : 𝕜) - (∫ x, ‖f x - g x‖ ^ 2 ∂μ : ℝ) +
        ((∫ x, ‖f x - (I : 𝕜) • g x‖ ^ 2 ∂μ : ℝ) -
          (∫ x, ‖f x + (I : 𝕜) • g x‖ ^ 2 ∂μ : ℝ)) * I) / 4 := by
  have hI := hg.const_smul (I : 𝕜)
  have h₁ := (hf.add hg).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  have h₂ := (hf.sub hg).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  have h₃ := (hf.sub hI).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  have h₄ := (hf.add hI).norm.integrable_sq.ofReal (𝕜 := 𝕜)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h₁ h₂ h₃ h₄
  simp only [inner_eq_sum_norm_sq_div_four (𝕜 := 𝕜), ← ofReal_pow]
  rw [integral_div, integral_add (by exact h₁.sub h₂) (by exact (h₃.sub h₄).mul_const _),
    integral_sub h₁ h₂, integral_mul_const, integral_sub h₃ h₄]
  simp only [integral_ofReal]

/-- **Polarization for integrals of products**: for real functions `f, g ∈ L²`, the integral of
`f g` is a quarter of the difference of the integrals of `(f + g) ^ 2` and `(f - g) ^ 2`. -/
theorem MeasureTheory.MemLp.integral_mul_eq_integral_sq_sub_integral_sq_div_four {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = (∫ x, (f x + g x) ^ 2 ∂μ - ∫ x, (f x - g x) ^ 2 ∂μ) / 4 := by
  simpa [mul_comm] using hf.integral_inner_eq_sum_integral_norm_sq_div_four (𝕜 := ℝ) hg
