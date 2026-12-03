/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

open Filter MeasureTheory MeasurableSpace
open scoped BigOperators ENNReal Topology

namespace TauCeti.MarkovDiffusionOperators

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
  /-- The measurable sets are countably generated modulo null sets. -/
  countablyGenerated_ae : ∃ S : Set (Set E), S.Countable ∧ (∀ s ∈ S, MeasurableSet s) ∧
    ∀ s, MeasurableSet s → ∃ t, MeasurableSet[generateFrom S] t ∧ μ (symmDiff s t) = 0
  /-- The non-unital algebra of test functions. -/
  A₀ : NonUnitalSubalgebra ℝ (E → ℝ)
  /-- Test functions are measurable, not just almost everywhere measurable. -/
  measurable : ∀ {f}, f ∈ A₀ → Measurable f
  /-- Test functions are bounded pointwise. -/
  bounded : ∀ {f}, f ∈ A₀ → ∃ C : ℝ, ∀ x, |f x| ≤ C
  /-- Test functions belong to every `Lp` with exponent at least one. -/
  memLp : ∀ {f}, f ∈ A₀ → ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → MemLp f p μ
  /-- The test functions are dense in every finite-exponent `Lp` with exponent at least one. -/
  dense : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense {u : Lp ℝ p μ | ∃ f ∈ A₀, (u : E → ℝ) =ᵐ[μ] f}
  /-- Smooth compositions that vanish at the origin preserve the test algebra. -/
  comp_mem : ∀ {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ {f : Fin k → E → ℝ}, (∀ i, f i ∈ A₀) → (fun x => ψ (fun i => f i x)) ∈ A₀
  /-- An exhaustion by test functions increasing to `1` almost everywhere. -/
  exhaustion : ∃ u : ℕ → E → ℝ, (∀ n, u n ∈ A₀) ∧
    ∀ᵐ x ∂μ, Monotone (fun n => u n x) ∧ Tendsto (fun n => u n x) atTop (𝓝 1)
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
  gamma_add : ∀ {f f' g}, f ∈ A₀ → f' ∈ A₀ → g ∈ A₀ → Γ (f + f') g =ᵐ[μ] Γ f g + Γ f' g
  /-- The carré du champ is homogeneous in its first argument. -/
  gamma_smul : ∀ (c : ℝ) {f g}, f ∈ A₀ → g ∈ A₀ → Γ (c • f) g =ᵐ[μ] c • Γ f g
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

/-- The diffusion axiom gives the Leibniz rule for the carré du champ on test functions. -/
theorem gamma_mul {E : Type*} [MeasurableSpace E] (T : DiffusionTriple E)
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
    simpa only [add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul] using
      DFunLike.congr_fun (h₀.mul h₁).fderiv w
  filter_upwards [T.diffusion hψ (by simp [ψ]) hu hh] with x hx
  simp only [hderiv] at hx
  simpa [ψ, u, Fin.sum_univ_two, Pi.mul_def, add_comm] using hx

/-- The fundamental product identity for the generator, integrated against a test function. -/
theorem integral_mul_generator_mul {E : Type*} [MeasurableSpace E] (T : DiffusionTriple E)
    {f g a : E → ℝ} (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (ha : a ∈ T.A₀) :
    ∫ x, a x * T.L (f * g) x ∂T.μ =
      ∫ x, a x * (f x * T.L g x + g x * T.L f x + 2 * T.Γ f g x) ∂T.μ := by
  have hint {b : E → ℝ} (hb : b ∈ T.A₀) : Integrable b T.μ :=
    memLp_one_iff_integrable.mp (T.memLp hb le_rfl ENNReal.one_ne_top)
  have pair {b c : E → ℝ} (hb : b ∈ T.A₀) (hc : c ∈ T.A₀) :
      ∫ x, a x * (b x * T.L c x) ∂T.μ =
        -(∫ x, a x * T.Γ b c x ∂T.μ) - ∫ x, b x * T.Γ a c x ∂T.μ := by
    have hab := T.integral_mul_generator hc (mul_mem ha hb)
    rw [integral_congr_ae ((T.gamma_comm hc (mul_mem ha hb)).trans (T.gamma_mul ha hb hc))]
      at hab
    rw [integral_add' (hint (mul_mem ha (T.gamma_mem hb hc)))
      (hint (mul_mem hb (T.gamma_mem ha hc))), neg_add, ← sub_eq_add_neg] at hab
    simpa only [Pi.mul_apply, mul_assoc] using hab
  have hsymm {b c d : E → ℝ} (hc : c ∈ T.A₀) (hd : d ∈ T.A₀) :
      ∫ x, b x * T.Γ c d x ∂T.μ = ∫ x, b x * T.Γ d c x ∂T.μ :=
    integral_congr_ae (Filter.EventuallyEq.rfl.mul (T.gamma_comm hc hd))
  have h₀ : ∫ x, a x * T.L (f * g) x ∂T.μ =
      -(∫ x, f x * T.Γ g a x ∂T.μ) - ∫ x, g x * T.Γ f a x ∂T.μ := by
    rw [T.integral_mul_generator (mul_mem hf hg) ha, integral_congr_ae (T.gamma_mul hf hg ha)]
    simp only [integral_add' (hint (mul_mem hf (T.gamma_mem hg ha)))
      (hint (mul_mem hg (T.gamma_mem hf ha))), neg_add, ← sub_eq_add_neg, Pi.mul_apply]
  have h₁ := pair hf hg
  rw [hsymm (b := f) ha hg] at h₁
  have h₂ := pair hg hf
  rw [hsymm (b := a) hg hf, hsymm (b := g) ha hf] at h₂
  have i₁ := hint (mul_mem ha (mul_mem hf (T.generator_mem hg)))
  have i₂ := hint (mul_mem ha (mul_mem hg (T.generator_mem hf)))
  have iΓ := (hint (mul_mem ha (T.gamma_mem hf hg))).const_mul 2
  have expand (x : E) :
      a x * (f x * T.L g x + g x * T.L f x + 2 * T.Γ f g x) =
        (a * (f * T.L g) + a * (g * T.L f) + fun y => 2 * (a * T.Γ f g) y) x := by
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall expand), integral_add' (i₁.add i₂) iΓ,
    integral_add' i₁ i₂]
  simp only [Pi.mul_apply, integral_const_mul]
  linear_combination h₀ - h₁ - h₂

/-- The generator satisfies the fundamental product identity on test functions
(Bakry–Gentil–Ledoux, §3.1.4). -/
theorem generator_mul {E : Type*} [MeasurableSpace E] (T : DiffusionTriple E)
    {f g : E → ℝ} (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.L (f * g) =ᵐ[T.μ] f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g := by
  let r := f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g
  let d := T.L (f * g) - r
  have hint {a : E → ℝ} (ha : a ∈ T.A₀) : Integrable a T.μ :=
    memLp_one_iff_integrable.mp (T.memLp ha le_rfl ENNReal.one_ne_top)
  have hr : r ∈ T.A₀ := add_mem (add_mem (mul_mem hf (T.generator_mem hg))
    (mul_mem hg (T.generator_mem hf))) (T.A₀.smul_mem 2 (T.gamma_mem hf hg))
  have hd : d ∈ T.A₀ := sub_mem (T.generator_mem (mul_mem hf hg)) hr
  have hsub : (fun x => d x * d x) = d * T.L (f * g) - d * r := by
    funext x
    simp only [Pi.sub_apply, Pi.mul_apply, d, mul_sub]
  have hibp : ∫ x, (d * T.L (f * g)) x ∂T.μ = ∫ x, (d * r) x ∂T.μ := by
    simpa only [r, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      T.integral_mul_generator_mul hf hg hd
  have hi : ∫ x, d x * d x ∂T.μ = 0 := by
    rw [hsub, integral_sub' (hint (mul_mem hd (T.generator_mem (mul_mem hf hg))))
      (hint (mul_mem hd hr)), hibp, sub_self]
  have hn : 0 ≤ᵐ[T.μ] fun x => d x * d x :=
    Filter.Eventually.of_forall fun x => mul_self_nonneg (d x)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hint (mul_mem hd hd))).mp hi
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp ((mul_self_eq_zero.mp hx) : T.L (f * g) x - r x = 0)

end DiffusionTriple

end TauCeti.MarkovDiffusionOperators
