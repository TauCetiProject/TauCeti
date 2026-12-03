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
The diffusion axiom gives the Leibniz rule `DiffusionTriple.gamma_mul_left`. Together with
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
The stored operators act on this algebra, with their identities holding almost everywhere
for `μ`; the accessors `Γ` and `L` extend them by zero. -/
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
  /-- The carré du champ on the test algebra. -/
  gamma : A₀ → A₀ → A₀
  /-- The generator on the test algebra. -/
  generator : A₀ → A₀
  /-- The carré du champ is symmetric on the test algebra. -/
  gamma_comm (f g : A₀) : (gamma f g : E → ℝ) =ᵐ[μ] gamma g f
  /-- The carré du champ is additive in its first argument. -/
  gamma_add_left (f f' g : A₀) :
    (gamma (f + f') g : E → ℝ) =ᵐ[μ] (gamma f g : E → ℝ) + gamma f' g
  /-- The carré du champ is homogeneous in its first argument. -/
  gamma_smul_left (c : ℝ) (f g : A₀) :
    (gamma (c • f) g : E → ℝ) =ᵐ[μ] c • (gamma f g : E → ℝ)
  /-- The carré du champ is nonnegative on the diagonal. -/
  gamma_nonneg (f : A₀) : 0 ≤ᵐ[μ] (gamma f f : E → ℝ)
  /-- The chain rule for the carré du champ, with derivatives in coordinate directions. -/
  diffusion {k : ℕ} {ψ : (Fin k → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (h0 : ψ 0 = 0) {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ A₀) (g : A₀) :
    (gamma ⟨fun x => ψ (fun i => f i x), comp_mem hψ h0 hf⟩ g : E → ℝ) =ᵐ[μ]
      fun x => ∑ i, fderiv ℝ ψ (fun j => f j x) (Pi.single i 1) * (gamma ⟨f i, hf i⟩ g : E → ℝ) x
  /-- Integration by parts with the nonpositive generator convention. -/
  integral_mul_generator (f g : A₀) :
    ∫ x, (g : E → ℝ) x * (generator f : E → ℝ) x ∂μ =
      -∫ x, (gamma f g : E → ℝ) x ∂μ
  /-- The reference measure is infinitesimally invariant under the generator. -/
  integral_generator (f : A₀) : ∫ x, (generator f : E → ℝ) x ∂μ = 0

namespace DiffusionTriple

attribute [instance] sigmaFinite isSeparable

variable {E : Type*} [MeasurableSpace E]

open Classical in
/-- The carré du champ, extended by zero when either input is not a test function. -/
noncomputable def Γ (T : DiffusionTriple E) (f g : E → ℝ) : E → ℝ :=
  if h : f ∈ T.A₀ ∧ g ∈ T.A₀ then T.gamma ⟨f, h.1⟩ ⟨g, h.2⟩ else 0

open Classical in
/-- The generator, extended by zero outside the test algebra. -/
noncomputable def L (T : DiffusionTriple E) (f : E → ℝ) : E → ℝ :=
  if hf : f ∈ T.A₀ then T.generator ⟨f, hf⟩ else 0

/-- On test functions, `Γ` agrees with the stored carré du champ. -/
@[simp] theorem Γ_eq_gamma (T : DiffusionTriple E) {f g : E → ℝ} (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ f g = (T.gamma ⟨f, hf⟩ ⟨g, hg⟩ : E → ℝ) := by simp [Γ, hf, hg]

/-- On test functions, `L` agrees with the stored generator. -/
@[simp] theorem L_eq_generator (T : DiffusionTriple E) {f : E → ℝ} (hf : f ∈ T.A₀) :
    T.L f = (T.generator ⟨f, hf⟩ : E → ℝ) := by simp [L, hf]

/-- The carré du champ vanishes when its inputs are not both test functions. -/
@[simp] theorem Γ_eq_zero_of_not_mem (T : DiffusionTriple E) {f g : E → ℝ}
    (h : ¬ (f ∈ T.A₀ ∧ g ∈ T.A₀)) : T.Γ f g = 0 := by simp [Γ, h]

/-- The generator vanishes outside the test algebra. -/
@[simp] theorem L_eq_zero_of_not_mem (T : DiffusionTriple E) {f : E → ℝ} (hf : f ∉ T.A₀) :
    T.L f = 0 := by simp [L, hf]

/-- The zero-extended carré du champ always takes values in the test algebra. -/
theorem gamma_mem (T : DiffusionTriple E) (f g : E → ℝ) : T.Γ f g ∈ T.A₀ := by
  by_cases h : f ∈ T.A₀ ∧ g ∈ T.A₀
  · exact T.Γ_eq_gamma h.1 h.2 ▸ (T.gamma ⟨f, h.1⟩ ⟨g, h.2⟩).property
  · exact T.Γ_eq_zero_of_not_mem h ▸ zero_mem _

/-- The zero-extended generator always takes values in the test algebra. -/
theorem generator_mem (T : DiffusionTriple E) (f : E → ℝ) : T.L f ∈ T.A₀ := by
  by_cases hf : f ∈ T.A₀
  · exact T.L_eq_generator hf ▸ (T.generator ⟨f, hf⟩).property
  · exact T.L_eq_zero_of_not_mem hf ▸ zero_mem _

/-- Every test function of a diffusion triple is integrable for its reference measure. -/
theorem integrable (T : DiffusionTriple E) {f : E → ℝ} (hf : f ∈ T.A₀) : Integrable f T.μ :=
  memLp_one_iff_integrable.mp (T.memLp hf le_rfl ENNReal.one_ne_top)

/-- The diffusion axiom gives the Leibniz rule for the carré du champ on test functions. -/
theorem gamma_mul_left (T : DiffusionTriple E)
    {f g : E → ℝ} (h : E → ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (f * g) h =ᵐ[T.μ] f * T.Γ g h + g * T.Γ f h := by
  by_cases hh : h ∈ T.A₀
  case neg => simp [hh]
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
  filter_upwards [T.diffusion hψ (by simp [ψ]) hu ⟨h, hh⟩] with x hx
  simp only [← T.Γ_eq_gamma] at hx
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
  simp only [T.L_eq_generator hf, T.L_eq_generator hg]
  rw [T.integral_mul_generator ⟨g, hg⟩ ⟨f, hf⟩, T.integral_mul_generator ⟨f, hf⟩ ⟨g, hg⟩,
    integral_congr_ae (T.gamma_comm ⟨g, hg⟩ ⟨f, hf⟩)]

/-- Integration by parts against a product, with the carré du champ arguments in cyclic order. -/
theorem integral_mul_mul_generator (T : DiffusionTriple E)
    (a : E → ℝ) {b c : E → ℝ} (hb : b ∈ T.A₀) (hc : c ∈ T.A₀) :
    ∫ x, b x * (c x * T.L a x) ∂T.μ =
      -(∫ x, b x * T.Γ c a x ∂T.μ) - ∫ x, c x * T.Γ a b x ∂T.μ := by
  by_cases ha : a ∈ T.A₀
  case neg => simp [ha]
  have hΓ : T.Γ a (b * c) =ᵐ[T.μ] b * T.Γ c a + c * T.Γ a b := by
    have h₁ : T.Γ a (b * c) =ᵐ[T.μ] T.Γ (b * c) a := by
      simpa only [← T.Γ_eq_gamma] using T.gamma_comm ⟨a, ha⟩ ⟨b * c, mul_mem hb hc⟩
    have h₂ : T.Γ b a =ᵐ[T.μ] T.Γ a b := by
      simpa only [← T.Γ_eq_gamma] using T.gamma_comm ⟨b, hb⟩ ⟨a, ha⟩
    exact (h₁.trans (T.gamma_mul_left a hb hc)).trans
      (Filter.EventuallyEq.rfl.add (Filter.EventuallyEq.rfl.mul h₂))
  have h := T.integral_mul_generator ⟨a, ha⟩ ⟨b * c, mul_mem hb hc⟩
  simp only [← T.L_eq_generator, ← T.Γ_eq_gamma] at h
  rw [integral_congr_ae hΓ, integral_add' (T.integrable (mul_mem hb (T.gamma_mem c a)))
    (T.integrable (mul_mem hc (T.gamma_mem a b))), neg_add, ← sub_eq_add_neg] at h
  simpa only [Pi.mul_apply, mul_assoc] using h

/-- The generator satisfies the fundamental product identity on test functions
(Bakry–Gentil–Ledoux, §3.1.4). -/
theorem generator_mul (T : DiffusionTriple E)
    {f g : E → ℝ} (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.L (f * g) =ᵐ[T.μ] f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g := by
  let r := f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g
  let d := T.L (f * g) - r
  have hfg : f * g ∈ T.A₀ := mul_mem hf hg
  have hd : d ∈ T.A₀ := sub_mem (T.generator_mem (f * g))
    (add_mem (add_mem (mul_mem hf (T.generator_mem g)) (mul_mem hg (T.generator_mem f)))
      (T.A₀.smul_mem 2 (T.gamma_mem f g)))
  have h₀ := (T.integral_mul_generator_comm hd hfg).trans (by
    simpa only [Pi.mul_apply, mul_assoc] using T.integral_mul_mul_generator d hf hg)
  have h₁ := T.integral_mul_mul_generator g hd hf
  have h₂ : ∫ x, d x * (g x * T.L f x) ∂T.μ =
      -(∫ x, g x * T.Γ d f x ∂T.μ) - ∫ x, d x * T.Γ f g x ∂T.μ := by
    simpa only [mul_left_comm] using T.integral_mul_mul_generator f hg hd
  have i₀ := T.integrable (mul_mem hd (T.generator_mem (f * g)))
  have i₁ := T.integrable (mul_mem hd (mul_mem hf (T.generator_mem g)))
  have i₂ := T.integrable (mul_mem hd (mul_mem hg (T.generator_mem f)))
  have iΓ := (T.integrable (mul_mem hd (T.gamma_mem f g))).const_mul 2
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
