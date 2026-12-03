/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Diffusion triples

A `DiffusionTriple` packages a measure, a dense non-unital test algebra, a carré du champ
and its generator. Its diffusion axiom uses Mathlib's Fréchet derivative, and its
integration-by-parts axiom fixes the nonpositive sign convention for the generator.
The diffusion axiom gives the Leibniz rule `DiffusionTriple.gamma_mul`. Together with
integration by parts, this gives the fundamental identity `DiffusionTriple.generator_mul`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TauCeti.MarkovDiffusionOperators

/-- An exhaustion of `μ` by functions in `A₀` increases to `1` almost everywhere. -/
structure _root_.MeasureTheory.Measure.IsExhaustion {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (A₀ : NonUnitalSubalgebra ℝ (E → ℝ)) (u : ℕ → E → ℝ) : Prop where
  /-- Each function belongs to the test algebra. -/
  mem (n : ℕ) : u n ∈ A₀
  /-- Almost everywhere, the sequence is monotone and converges to `1`. -/
  ae_monotone_tendsto : ∀ᵐ x ∂μ, Monotone (fun n => u n x) ∧
    Tendsto (fun n => u n x) atTop (𝓝 1)

/-- A diffusion triple in the sense of Bakry–Gentil–Ledoux, Definitions 3.1.1, 3.1.3 and 3.1.8.
The test algebra `A₀` consists of actual functions, not almost-everywhere equivalence classes.
The total operators `Γ` and `L` are constrained only on this algebra, with their algebraic
and diffusion identities holding almost everywhere for `μ`. -/
structure DiffusionTriple (E : Type*) [MeasurableSpace E] where
  /-- The reference measure. -/
  μ : Measure E
  /-- The reference measure is σ-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- A finite reference measure is normalized to have mass one. -/
  isProbabilityMeasure_of_isFiniteMeasure : IsFiniteMeasure μ → IsProbabilityMeasure μ
  /-- The reference measure has a countable measure-dense family of measurable sets. -/
  isSeparable : IsSeparable μ
  /-- The non-unital algebra of test functions. -/
  A₀ : NonUnitalSubalgebra ℝ (E → ℝ)
  /-- Test functions are measurable, not just almost everywhere measurable. -/
  measurable : ∀ {f}, f ∈ A₀ → Measurable f
  /-- Test functions are bounded pointwise. -/
  bounded : ∀ {f}, f ∈ A₀ → ∃ C : ℝ, ∀ x, |f x| ≤ C
  /-- Test functions belong to every finite-exponent `Lp` with exponent at least one. -/
  memLp : ∀ {f}, f ∈ A₀ → ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → MemLp f p μ
  /-- The test functions are dense in every finite-exponent `Lp` with exponent at least one. -/
  dense : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense {u : Lp ℝ p μ | ∃ f ∈ A₀, (u : E → ℝ) =ᵐ[μ] f}
  /-- Smooth compositions that vanish at the origin preserve the test algebra. -/
  comp_mem : ∀ {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ {f : Fin k → E → ℝ}, (∀ i, f i ∈ A₀) → (fun x => ψ (fun i => f i x)) ∈ A₀
  /-- An exhaustion by test functions increasing to `1` almost everywhere. -/
  exhaustion : ∃ u, μ.IsExhaustion A₀ u
  /-- The carré du champ. -/
  Γ : (E → ℝ) → (E → ℝ) → E → ℝ
  /-- The generator on test functions. -/
  L : (E → ℝ) → E → ℝ
  /-- The carré du champ of two test functions is a test function. -/
  gamma_mem : ∀ {f g}, f ∈ A₀ → g ∈ A₀ → Γ f g ∈ A₀
  /-- The generator preserves the test algebra. -/
  generator_mem : ∀ {f}, f ∈ A₀ → L f ∈ A₀
  /-- The carré du champ is symmetric on the test algebra. -/
  gamma_comm : ∀ {f g}, f ∈ A₀ → g ∈ A₀ → Γ f g =ᵐ[μ] Γ g f
  /-- The carré du champ is additive in its first argument. -/
  gamma_add_left : ∀ {f f' g}, f ∈ A₀ → f' ∈ A₀ → g ∈ A₀ →
    Γ (f + f') g =ᵐ[μ] Γ f g + Γ f' g
  /-- The carré du champ is homogeneous in its first argument. -/
  gamma_smul_left : ∀ (c : ℝ) {f g}, f ∈ A₀ → g ∈ A₀ → Γ (c • f) g =ᵐ[μ] c • Γ f g
  /-- The carré du champ is nonnegative on the diagonal. -/
  gamma_nonneg : ∀ {f}, f ∈ A₀ → 0 ≤ᵐ[μ] Γ f f
  /-- The chain rule for `Γ`, with partial derivatives evaluated in coordinate directions. -/
  diffusion : ∀ {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ {f : Fin k → E → ℝ}, (∀ i, f i ∈ A₀) → ∀ {g}, g ∈ A₀ →
      Γ (fun x => ψ (fun i => f i x)) g =ᵐ[μ]
        fun x => ∑ i, fderiv ℝ ψ (fun j => f j x) (Pi.single i 1) * Γ (f i) g x
  /-- Integration by parts with the nonpositive generator convention. -/
  integral_mul_generator : ∀ {f g}, f ∈ A₀ → g ∈ A₀ →
    ∫ x, g x * L f x ∂μ = -∫ x, Γ f g x ∂μ
  /-- The reference measure is infinitesimally invariant under `L`. -/
  integral_generator : ∀ {f}, f ∈ A₀ → ∫ x, L f x ∂μ = 0

namespace DiffusionTriple

attribute [instance] sigmaFinite isSeparable

variable {E : Type*} [MeasurableSpace E]

/-- Every test function of a diffusion triple is integrable for its reference measure. -/
theorem integrable (T : DiffusionTriple E) {f : E → ℝ} (hf : f ∈ T.A₀) : Integrable f T.μ :=
  memLp_one_iff_integrable.mp (T.memLp hf le_rfl ENNReal.one_ne_top)

/-- The diffusion axiom gives the Leibniz rule for the carré du champ on test functions. -/
theorem gamma_mul (T : DiffusionTriple E)
    {f g h : E → ℝ} (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ (f * g) h =ᵐ[T.μ] f * T.Γ g h + g * T.Γ f h := by
  let ψ := (fun v : Fin 2 → ℝ => v 0) * (fun v => v 1)
  let u : Fin 2 → E → ℝ := ![f, g]
  have hu (i : Fin 2) : u i ∈ T.A₀ := by
    fin_cases i
    · exact hf
    · exact hg
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).mul
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)
  have hderiv (v w : Fin 2 → ℝ) : fderiv ℝ ψ v w = v 0 * w 1 + v 1 * w 0 := by
    have h₀ := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) v
    have h₁ := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) v
    simpa only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using
      DFunLike.congr_fun (h₀.mul h₁).fderiv w
  filter_upwards [T.diffusion hψ (by simp [ψ]) hu hh] with x hx
  have hψu : (fun y => ψ (fun i => u i y)) = f * g := by
    funext y
    simp only [ψ, u, Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, add_comm]
  simpa (disch := decide) only [hderiv, hψu, u, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.single_eq_same, Pi.single_eq_of_ne,
    mul_one, mul_zero, zero_add, add_zero] using hx

/-- The generator pairing is symmetric on the test algebra. -/
theorem integral_mul_generator_comm (T : DiffusionTriple E)
    {f g : E → ℝ} (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∫ x, f x * T.L g x ∂T.μ = ∫ x, g x * T.L f x ∂T.μ := by
  rw [T.integral_mul_generator hg hf, T.integral_mul_generator hf hg,
    integral_congr_ae (T.gamma_comm hg hf)]

/-- Integration by parts against a product, with the carré du champ arguments in cyclic order. -/
theorem integral_mul_mul_generator (T : DiffusionTriple E)
    {a b c : E → ℝ} (ha : a ∈ T.A₀) (hb : b ∈ T.A₀) (hc : c ∈ T.A₀) :
    ∫ x, b x * (c x * T.L a x) ∂T.μ =
      -(∫ x, b x * T.Γ c a x ∂T.μ) - ∫ x, c x * T.Γ a b x ∂T.μ := by
  have hΓ : T.Γ a (b * c) =ᵐ[T.μ] b * T.Γ c a + c * T.Γ a b :=
    ((T.gamma_comm ha (mul_mem hb hc)).trans (T.gamma_mul hb hc ha)).trans
      (Filter.EventuallyEq.rfl.add (Filter.EventuallyEq.rfl.mul (T.gamma_comm hb ha)))
  have h := T.integral_mul_generator ha (mul_mem hb hc)
  rw [integral_congr_ae hΓ, integral_add' (T.integrable (mul_mem hb (T.gamma_mem hc ha)))
    (T.integrable (mul_mem hc (T.gamma_mem ha hb))), neg_add, ← sub_eq_add_neg] at h
  simpa only [Pi.mul_apply, mul_assoc] using h

/-- The generator satisfies the fundamental product identity on test functions
(Bakry–Gentil–Ledoux, §3.1.4). -/
theorem generator_mul (T : DiffusionTriple E)
    {f g : E → ℝ} (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.L (f * g) =ᵐ[T.μ] f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g := by
  let r := f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g
  let d := T.L (f * g) - r
  have hfg : f * g ∈ T.A₀ := mul_mem hf hg
  have hd : d ∈ T.A₀ := sub_mem (T.generator_mem hfg)
    (add_mem (add_mem (mul_mem hf (T.generator_mem hg)) (mul_mem hg (T.generator_mem hf)))
      (T.A₀.smul_mem 2 (T.gamma_mem hf hg)))
  have h₀ := (T.integral_mul_generator_comm hd hfg).trans (by
    simpa only [Pi.mul_apply, mul_assoc] using T.integral_mul_mul_generator hd hf hg)
  have h₁ := T.integral_mul_mul_generator hg hd hf
  have h₂ : ∫ x, d x * (g x * T.L f x) ∂T.μ =
      -(∫ x, g x * T.Γ d f x ∂T.μ) - ∫ x, d x * T.Γ f g x ∂T.μ := by
    simpa only [mul_left_comm] using T.integral_mul_mul_generator hf hg hd
  have i₀ := T.integrable (mul_mem hd (T.generator_mem hfg))
  have i₁ := T.integrable (mul_mem hd (mul_mem hf (T.generator_mem hg)))
  have i₂ := T.integrable (mul_mem hd (mul_mem hg (T.generator_mem hf)))
  have iΓ := (T.integrable (mul_mem hd (T.gamma_mem hf hg))).const_mul 2
  have expand (x : E) : d x * d x =
      (d * T.L (f * g) - d * (f * T.L g) - d * (g * T.L f) -
        fun y => 2 * (d * T.Γ f g) y) x := by
    conv_lhs => arg 2; simp only [d, Pi.sub_apply]
    simp only [r, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hi : ∫ x, d x * d x ∂T.μ = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall expand),
      integral_sub' ((i₀.sub i₁).sub i₂) iΓ, integral_sub' (i₀.sub i₁) i₂, integral_sub' i₀ i₁]
    simp only [Pi.mul_apply, integral_const_mul]
    -- Subtract the mixed pairings from the product pairing to leave twice the carré du champ.
    linear_combination h₀ - h₁ - h₂
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_self_nonneg (d x))
    (T.integrable (mul_mem hd hd))).mp hi
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (by simpa only [d, Pi.sub_apply] using mul_self_eq_zero.mp hx)

end DiffusionTriple

end TauCeti.MarkovDiffusionOperators
