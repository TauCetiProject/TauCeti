/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
import TauCeti.Topology.Algebra.Order.QuadraticDiscriminant

/-!
# Diffusion triples

A *diffusion triple* `(E, μ, Γ)` in the sense of Bakry, Gentil and Ledoux is a σ-finite measure
space `(E, μ)` together with an algebra `A₀` of bounded test functions, a symmetric nonnegative
*carré du champ* `Γ` on `A₀` obeying the chain rule of first-order calculus (the *diffusion
property*), and a *generator* `L` related to `Γ` by integration by parts,
`∫ g Lf dμ = -∫ Γ(f, g) dμ`. This is the abstract setting of the Bakry–Émery `Γ`-calculus.

`Γ` and `L` are total functions `(E → ℝ) → (E → ℝ) → E → ℝ` and `(E → ℝ) → E → ℝ`. Every
hypothesis on them concerns arguments in `A₀` only; their values elsewhere are never used.
Equalities between functions hold `μ`-almost everywhere, while membership in `A₀` is literal.

This file defines the structure and develops the first-order calculus on `A₀`:

* the first-order chain rule makes `Γ` bilinear and gives the Leibniz rule
  `Γ(fg, h) = f Γ(g, h) + g Γ(f, h)`;
* `L` is linear on `A₀` and satisfies the chain rule
  `L ψ(f₁, …, f_k) = Σᵢ ∂ᵢψ(f) Lfᵢ + Σᵢⱼ ∂ᵢ∂ⱼψ(f) Γ(fᵢ, fⱼ)`, and in particular the fundamental
  identity `L(fg) = f Lg + g Lf + 2 Γ(f, g)`;
* `Γ` satisfies the pointwise Cauchy–Schwarz inequality `Γ(f, g)² ≤ Γ(f, f) Γ(g, g)`;
* the Dirichlet form `ℰ(f, g) = ∫ Γ(f, g) dμ = -∫ f Lg dμ` is a nonnegative symmetric bilinear
  form on `A₀`, bounded by `|ℰ(f, g)| ≤ ‖Lf‖₂ ‖g‖₂`.

The proofs never use the density of `A₀`: an element `F` of `A₀` with `∫ h F dμ = 0` for every
`h ∈ A₀` vanishes almost everywhere, as one sees by taking `h = F`.

## Main definitions

* `TauCeti.DiffusionTriple`: a diffusion triple.
* `TauCeti.DiffusionTriple.dirichletForm`: the Dirichlet form `ℰ` on `A₀`.

## Main statements

* `TauCeti.DiffusionTriple.Γ_mul_left`: the Leibniz rule for `Γ`.
* `TauCeti.DiffusionTriple.comp_mem_of_contDiff`, `TauCeti.DiffusionTriple.Γ_comp_left`,
  `TauCeti.DiffusionTriple.Γ_comp_self`: for a smooth `ψ` of one variable with `ψ 0 = 0`,
  `ψ(f) ∈ A₀`, `Γ(ψ(f), g) = ψ'(f) Γ(f, g)` and `Γ(ψ(f), ψ(f)) = ψ'(f)² Γ(f, f)`.
* `TauCeti.DiffusionTriple.comp_mul_mem`, `TauCeti.DiffusionTriple.Γ_comp_mul`:
  `φ(f₁, …, f_k) h ∈ A₀` for smooth `φ`, also when `φ 0 ≠ 0`, and its diffusion property.
* `TauCeti.DiffusionTriple.L_comp`: the chain rule for `L`.
* `TauCeti.DiffusionTriple.L_comp_of_contDiff`: `L ψ(f) = ψ'(f) Lf + ψ''(f) Γ(f, f)` for a smooth
  `ψ` of one variable with `ψ 0 = 0`.
* `TauCeti.DiffusionTriple.Γ_comp_mul_left`, `TauCeti.DiffusionTriple.L_comp_mul`: `Γ` and `L` on
  `φ(f) h` for a smooth `φ` of one variable, also when `φ 0 ≠ 0`.
* `TauCeti.DiffusionTriple.L_mul`: the fundamental identity `L(fg) = f Lg + g Lf + 2 Γ(f, g)`.
* `TauCeti.DiffusionTriple.Γ_sq_le`: the Cauchy–Schwarz inequality for `Γ`.
* `TauCeti.DiffusionTriple.abs_integral_Γ_le`: the `L²` estimate `|∫ Γ(f, g) dμ| ≤ ‖Lf‖₂ ‖g‖₂`.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definitions 3.1.1, 3.1.3
  and 3.1.8, formulas (3.1.1)–(3.1.8), and properties D1–D8 of §3.4.1.
* D. Chafaï, *MarkovDiffusionOperators*, a Lean formalization of Bakry–Gentil–Ledoux,
  [github.com/djalilchafai/MarkovDiffusionOperators](https://github.com/djalilchafai/MarkovDiffusionOperators)
  (Apache-2.0). The structure `TauCeti.DiffusionTriple` follows the design of its diffusion
  triples: total `Γ` and `L`, equalities holding almost everywhere, literal membership in `A₀`,
  and a calculus on `A₀` that does not use its density.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

/-- A *diffusion triple* (Bakry–Gentil–Ledoux, Definitions 3.1.1, 3.1.3 and 3.1.8, properties
D1–D3, D5, D6 and D8 of §3.4.1).

It consists of
* a σ-finite reference measure `μ`, normalized when finite, whose σ-algebra is countably
  generated up to `μ`-null sets (for a σ-finite measure this is Mathlib's `IsSeparable μ`);
* a non-unital algebra `A₀` of bounded measurable test functions, lying in and dense in every
  `Lᵖ(μ)` with `1 ≤ p < ∞`, and stable under `(f₁, …, f_k) ↦ ψ(f₁, …, f_k)` for every smooth
  `ψ : ℝᵏ → ℝ` with `ψ 0 = 0`;
* an exhaustion: an a.e. increasing sequence in `A₀` converging a.e. to `1`;
* the carré du champ `Γ`, mapping `A₀ × A₀` into `A₀`, symmetric, nonnegative on the diagonal,
  and satisfying the diffusion property
  `Γ(ψ(f₁, …, f_k), g) = Σᵢ ∂ᵢψ(f₁, …, f_k) Γ(fᵢ, g)`;
* the generator `L`, mapping `A₀` into `A₀`, with `∫ g Lf dμ = -∫ Γ(f, g) dμ` and
  `∫ Lf dμ = 0`.

`Γ` and `L` are total functions whose values outside `A₀` carry no meaning. Bilinearity of `Γ`,
linearity of `L` and the fundamental identity are theorems (`Γ_add_left`, `L_add`, `L_mul`). -/
structure DiffusionTriple (E : Type*) [MeasurableSpace E] where
  /-- The reference measure. -/
  μ : Measure E
  /-- The reference measure is σ-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- A finite reference measure is a probability measure. -/
  isProbabilityMeasure_of_isFiniteMeasure : IsFiniteMeasure μ → IsProbabilityMeasure μ
  /-- The σ-algebra is countably generated up to `μ`-null sets. -/
  isSeparable : IsSeparable μ
  /-- The algebra of test functions. -/
  A₀ : NonUnitalSubalgebra ℝ (E → ℝ)
  /-- Test functions are measurable. -/
  measurable_of_mem : ∀ f ∈ A₀, Measurable f
  /-- Test functions are bounded. -/
  bounded_of_mem : ∀ f ∈ A₀, ∃ C, ∀ x, |f x| ≤ C
  /-- Test functions lie in every `Lᵖ(μ)` with `1 ≤ p < ∞`. -/
  memLp_of_mem : ∀ f ∈ A₀, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → MemLp f p μ
  /-- `A₀` is dense in every `Lᵖ(μ)` with `1 ≤ p < ∞`. -/
  exists_mem_eLpNorm_sub_le : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ u : E → ℝ, MemLp u p μ →
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ f ∈ A₀, eLpNorm (u - f) p μ ≤ ε
  /-- `A₀` is stable under smooth functions vanishing at the origin. -/
  comp_mem : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A₀) → (fun x ↦ ψ fun i ↦ f i x) ∈ A₀
  /-- There is an exhaustion: an a.e. increasing sequence in `A₀` converging a.e. to `1`. -/
  exists_exhaustion : ∃ u : ℕ → E → ℝ, (∀ n, u n ∈ A₀) ∧ (∀ n, u n ≤ᵐ[μ] u (n + 1)) ∧
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 1)
  /-- The carré du champ. -/
  Γ : (E → ℝ) → (E → ℝ) → E → ℝ
  /-- The generator. -/
  L : (E → ℝ) → E → ℝ
  /-- `Γ` maps `A₀ × A₀` into `A₀`. -/
  Γ_mem : ∀ f ∈ A₀, ∀ g ∈ A₀, Γ f g ∈ A₀
  /-- `L` maps `A₀` into `A₀`. -/
  L_mem : ∀ f ∈ A₀, L f ∈ A₀
  /-- `Γ` is symmetric on `A₀`. -/
  Γ_comm : ∀ f ∈ A₀, ∀ g ∈ A₀, Γ f g =ᵐ[μ] Γ g f
  /-- `Γ` is nonnegative on the diagonal of `A₀`. -/
  Γ_self_nonneg : ∀ f ∈ A₀, 0 ≤ᵐ[μ] Γ f f
  /-- The diffusion property: `Γ(ψ(f₁, …, f_k), g) = Σᵢ ∂ᵢψ(f₁, …, f_k) Γ(fᵢ, g)`. -/
  Γ_comp : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A₀) → ∀ g ∈ A₀,
      Γ (fun x ↦ ψ fun i ↦ f i x) g =ᵐ[μ]
        fun x ↦ ∑ i, fderiv ℝ ψ (fun j ↦ f j x) (Pi.single i 1) * Γ (f i) g x
  /-- Integration by parts, which determines `L` on `A₀`. -/
  integral_mul_L : ∀ f ∈ A₀, ∀ g ∈ A₀, ∫ x, g x * L f x ∂μ = -∫ x, Γ f g x ∂μ
  /-- Invariance of `μ`. -/
  integral_L : ∀ f ∈ A₀, ∫ x, L f x ∂μ = 0

namespace DiffusionTriple

attribute [instance] sigmaFinite isSeparable

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {f g h : E → ℝ}

/-! ### Integrability of test functions -/

/-- Test functions are integrable. -/
theorem integrable_of_mem (hf : f ∈ T.A₀) : Integrable f T.μ :=
  memLp_one_iff_integrable.1 (T.memLp_of_mem f hf 1 le_rfl ENNReal.one_ne_top)

/-- Products of test functions are integrable. -/
theorem integrable_mul_of_mem (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    Integrable (fun x ↦ f x * g x) T.μ :=
  integrable_of_mem (mul_mem hf hg)

/-- Test functions are square integrable. -/
theorem memLp_two_of_mem (hf : f ∈ T.A₀) : MemLp f 2 T.μ :=
  T.memLp_of_mem f hf 2 one_le_two ENNReal.ofNat_ne_top

/-- An element of `A₀` is determined a.e. by its integrals against `A₀`. -/
theorem ae_eq_of_forall_integral_mul_eq {F G : E → ℝ} (hF : F ∈ T.A₀) (hG : G ∈ T.A₀)
    (h : ∀ h ∈ T.A₀, ∫ x, h x * F x ∂T.μ = ∫ x, h x * G x ∂T.μ) : F =ᵐ[T.μ] G := by
  have hD : F - G ∈ T.A₀ := sub_mem hF hG
  have h0 : ∫ x, (F - G) x * (F - G) x ∂T.μ = 0 := by
    have e : ∀ x, (F - G) x * (F - G) x = (F - G) x * F x - (F - G) x * G x := fun x ↦ by
      simp only [Pi.sub_apply]; ring
    have h1 : Integrable (fun x ↦ (F - G) x * F x) T.μ := integrable_of_mem (mul_mem hD hF)
    have h2 : Integrable (fun x ↦ (F - G) x * G x) T.μ := integrable_of_mem (mul_mem hD hG)
    simp_rw [e]
    rw [integral_sub h1 h2]
    exact sub_eq_zero.2 (h _ hD)
  have hint : Integrable (fun x ↦ (F - G) x * (F - G) x) T.μ := integrable_of_mem (mul_mem hD hD)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _) hint).1 h0]
    with x hx
  exact sub_eq_zero.1 (mul_self_eq_zero.1 hx)

/-! ### Linearity of `Γ` -/

/-- The diffusion property for a continuous linear `ψ`. -/
private theorem Γ_comp_clm {k : ℕ} (ℓ : (Fin k → ℝ) →L[ℝ] ℝ) {f : Fin k → E → ℝ}
    (hf : ∀ i, f i ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (fun x ↦ ℓ fun i ↦ f i x) g =ᵐ[T.μ] fun x ↦ ∑ i, ℓ (Pi.single i 1) * T.Γ (f i) g x := by
  simpa only [ContinuousLinearMap.fderiv] using
    T.Γ_comp ℓ ℓ.contDiff (map_zero ℓ) f hf g hg

/-- `Γ` is additive in its first argument. -/
theorem Γ_add_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (f + h) g =ᵐ[T.μ] T.Γ f g + T.Γ h g := by
  have := Γ_comp_clm (T := T)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 + ContinuousLinearMap.proj 1)
    (f := ![f, h]) (fun i ↦ by fin_cases i <;> simpa) hg
  simpa [Fin.sum_univ_two, Pi.add_def] using this

/-- `Γ` is homogeneous in its first argument. -/
theorem Γ_smul_left (c : ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (c • f) g =ᵐ[T.μ] c • T.Γ f g := by
  have := Γ_comp_clm (T := T) (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    (f := ![f]) (fun i ↦ by fin_cases i; simpa) hg
  simpa [Pi.smul_def] using this

/-- `Γ(0, g) = 0`. -/
theorem Γ_zero_left (hg : g ∈ T.A₀) : T.Γ 0 g =ᵐ[T.μ] 0 := by
  simpa using Γ_smul_left (T := T) 0 (zero_mem T.A₀) hg

/-- `Γ(-f, g) = -Γ(f, g)`. -/
theorem Γ_neg_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.Γ (-f) g =ᵐ[T.μ] -T.Γ f g := by
  simpa using Γ_smul_left (T := T) (-1) hf hg

/-- `Γ(f - h, g) = Γ(f, g) - Γ(h, g)`. -/
theorem Γ_sub_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (f - h) g =ᵐ[T.μ] T.Γ f g - T.Γ h g := by
  filter_upwards [Γ_add_left hf (neg_mem hh) hg, Γ_neg_left hh hg] with x h₁ h₂
  simp only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- `Γ` is additive in its second argument. -/
theorem Γ_add_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ g (f + h) =ᵐ[T.μ] T.Γ g f + T.Γ g h := by
  filter_upwards [T.Γ_comm g hg _ (add_mem hf hh), Γ_add_left hf hh hg, T.Γ_comm f hf g hg,
    T.Γ_comm h hh g hg] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-- `Γ` is homogeneous in its second argument. -/
theorem Γ_smul_right (c : ℝ) (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) :
    T.Γ g (c • f) =ᵐ[T.μ] c • T.Γ g f := by
  filter_upwards [T.Γ_comm g hg _ (SMulMemClass.smul_mem c hf), Γ_smul_left c hf hg,
    T.Γ_comm f hf g hg] with x h₁ h₂ h₃
  simp only [Pi.smul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃]

/-- `Γ(g, 0) = 0`. -/
theorem Γ_zero_right (hg : g ∈ T.A₀) : T.Γ g 0 =ᵐ[T.μ] 0 := by
  simpa using Γ_smul_right (T := T) 0 hg (zero_mem T.A₀)

/-- `Γ(g, -f) = -Γ(g, f)`. -/
theorem Γ_neg_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) : T.Γ g (-f) =ᵐ[T.μ] -T.Γ g f := by
  simpa using Γ_smul_right (T := T) (-1) hg hf

/-- `Γ(g, f - h) = Γ(g, f) - Γ(g, h)`. -/
theorem Γ_sub_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ g (f - h) =ᵐ[T.μ] T.Γ g f - T.Γ g h := by
  filter_upwards [Γ_add_right hg hf (neg_mem hh), Γ_neg_right hg hh] with x h₁ h₂
  simp only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-! ### The Leibniz rule -/

/-- The Leibniz rule `Γ(fg, h) = f Γ(g, h) + g Γ(f, h)` (Bakry–Gentil–Ledoux, (3.1.8)). -/
theorem Γ_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ (f * g) h =ᵐ[T.μ] f * T.Γ g h + g * T.Γ f h := by
  have hd (z : Fin 2 → ℝ) : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 * z 1)
      (z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        z 1 • ContinuousLinearMap.proj 0) z :=
    (hasFDerivAt_apply 0 z).mul (hasFDerivAt_apply 1 z)
  filter_upwards [T.Γ_comp _ ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)) (by simp) ![f, g]
    (fun i ↦ by fin_cases i <;> simpa) h hh] with x hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (hd _).fderiv, Fin.sum_univ_two] at hx
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Pi.mul_def, hx]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne one_ne_zero, Pi.single_eq_of_ne zero_ne_one, smul_eq_mul]
  ring

/-- The Leibniz rule in the second argument, `Γ(h, fg) = f Γ(h, g) + g Γ(h, f)`. -/
theorem Γ_mul_right (hh : h ∈ T.A₀) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ h (f * g) =ᵐ[T.μ] f * T.Γ h g + g * T.Γ h f := by
  filter_upwards [T.Γ_comm h hh _ (mul_mem hf hg), Γ_mul_left hf hg hh, T.Γ_comm g hg h hh,
    T.Γ_comm f hf h hh] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-! ### Linearity of `L` -/

/-- `L` is additive on `A₀`. -/
theorem L_add (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.L (f + g) =ᵐ[T.μ] T.L f + T.L g := by
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem _ (add_mem hf hg))
    (add_mem (T.L_mem f hf) (T.L_mem g hg)) fun k hk ↦ ?_
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (integrable_mul_of_mem hk (T.L_mem f hf))
      (integrable_mul_of_mem hk (T.L_mem g hg)),
    T.integral_mul_L _ (add_mem hf hg) _ hk, T.integral_mul_L f hf k hk,
    T.integral_mul_L g hg k hk, integral_congr_ae (Γ_add_left hf hg hk),
    integral_add' (integrable_of_mem (T.Γ_mem f hf k hk))
      (integrable_of_mem (T.Γ_mem g hg k hk)), neg_add]

/-- `L` is homogeneous on `A₀`. -/
theorem L_smul (c : ℝ) (hf : f ∈ T.A₀) : T.L (c • f) =ᵐ[T.μ] c • T.L f := by
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem _ (SMulMemClass.smul_mem c hf))
    (SMulMemClass.smul_mem c (T.L_mem f hf)) fun k hk ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  rw [integral_const_mul, T.integral_mul_L _ (SMulMemClass.smul_mem c hf) _ hk,
    T.integral_mul_L f hf k hk, integral_congr_ae (Γ_smul_left c hf hk)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_neg]

/-- `L 0 = 0`. -/
theorem L_zero : T.L 0 =ᵐ[T.μ] 0 := by
  simpa using L_smul (T := T) 0 (zero_mem T.A₀)

/-- `L(-f) = -Lf`. -/
theorem L_neg (hf : f ∈ T.A₀) : T.L (-f) =ᵐ[T.μ] -T.L f := by
  simpa using L_smul (T := T) (-1) hf

/-- `L(f - g) = Lf - Lg`. -/
theorem L_sub (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.L (f - g) =ᵐ[T.μ] T.L f - T.L g := by
  filter_upwards [L_add hf (neg_mem hg), L_neg hg] with x h₁ h₂
  simp only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-! ### Integration by parts -/

/-- Integration by parts with the generator on the left, `∫ Γ(f, g) dμ = -∫ f Lg dμ`. -/
theorem integral_Γ (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∫ x, T.Γ f g x ∂T.μ = -∫ x, f x * T.L g x ∂T.μ := by
  rw [T.integral_mul_L g hg f hf, neg_neg, integral_congr_ae (T.Γ_comm f hf g hg)]

/-- `L` is symmetric on `A₀`: `∫ f Lg dμ = ∫ g Lf dμ`. -/
theorem integral_mul_L_comm (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∫ x, f x * T.L g x ∂T.μ = ∫ x, g x * T.L f x ∂T.μ := by
  rw [T.integral_mul_L g hg f hf, T.integral_mul_L f hf g hg,
    integral_congr_ae (T.Γ_comm g hg f hf)]

/-- On `A₀`, `L f` depends only on the almost everywhere class of `f`. -/
theorem L_congr_ae (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hfg : f =ᵐ[T.μ] g) :
    T.L f =ᵐ[T.μ] T.L g := by
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem f hf) (T.L_mem g hg) fun h hh ↦ ?_
  rw [integral_mul_L_comm hh hf, integral_mul_L_comm hh hg]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

/-! ### Smooth functions of test functions -/

private theorem sum_fn_mem {ι : Type*} [Fintype ι] {a : ι → E → ℝ} (ha : ∀ i, a i ∈ T.A₀) :
    (fun x ↦ ∑ i, a i x) ∈ T.A₀ := by
  rw [← Finset.sum_fn]
  exact sum_mem fun i _ ↦ ha i

/-- `A₀` is stable under composition with a smooth `ψ : ℝ → ℝ` vanishing at the origin. -/
theorem comp_mem_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0)
    (hf : f ∈ T.A₀) : ψ ∘ f ∈ T.A₀ :=
  T.comp_mem (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0)) hψ0 (fun _ ↦ f)
    fun _ ↦ hf

/-- The derivative of `z ↦ χ (z 0)` on `Fin 1 → ℝ`, through which the one-variable chain rules are
read off from the multivariable ones. -/
private theorem hasFDerivAt_comp_apply_zero {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (z : Fin 1 → ℝ) : HasFDerivAt (fun z : Fin 1 → ℝ ↦ χ (z 0))
      (deriv χ (z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) z :=
  (hχ.differentiable (by simp) (z 0)).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt

/-- The chain rule `Γ(ψ(f), g) = ψ'(f) Γ(f, g)`, the diffusion property for a function `ψ` of one
variable. -/
theorem Γ_comp_left {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0) (hf : f ∈ T.A₀)
    (hg : g ∈ T.A₀) : T.Γ (ψ ∘ f) g =ᵐ[T.μ] fun x ↦ deriv ψ (f x) * T.Γ f g x := by
  have hd (z : Fin 1 → ℝ) :
      fderiv ℝ (fun z : Fin 1 → ℝ ↦ ψ (z 0)) z (Pi.single 0 1) = deriv ψ (z 0) := by
    simp [(hasFDerivAt_comp_apply_zero hψ z).fderiv]
  simpa only [Fin.sum_univ_one, hd, Function.comp_def] using
    T.Γ_comp (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0)) hψ0 (fun _ ↦ f)
      (fun _ ↦ hf) g hg

/-- The chain rule in the second argument, `Γ(g, ψ(f)) = ψ'(f) Γ(g, f)`. -/
theorem Γ_comp_right {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0) (hg : g ∈ T.A₀)
    (hf : f ∈ T.A₀) : T.Γ g (ψ ∘ f) =ᵐ[T.μ] fun x ↦ deriv ψ (f x) * T.Γ g f x := by
  filter_upwards [T.Γ_comm g hg _ (comp_mem_of_contDiff hψ hψ0 hf), Γ_comp_left hψ hψ0 hf hg,
    T.Γ_comm f hf g hg] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The chain rule on the diagonal, `Γ(ψ(f), ψ(f)) = ψ'(f)² Γ(f, f)`. -/
theorem Γ_comp_self {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0) (hf : f ∈ T.A₀) :
    T.Γ (ψ ∘ f) (ψ ∘ f) =ᵐ[T.μ] fun x ↦ deriv ψ (f x) ^ 2 * T.Γ f f x := by
  filter_upwards [Γ_comp_left hψ hψ0 hf (comp_mem_of_contDiff hψ hψ0 hf),
    Γ_comp_right hψ hψ0 hf hf] with x h₁ h₂
  rw [h₁, h₂]
  ring

/-! `comp_mul_mem` and `Γ_comp_mul` write `φ(f) h` as `ψ(h, f₁, …, f_k)` for
`ψ z = φ(z₁, …, z_k) z₀`, which is smooth and vanishes at the origin even when `φ 0 ≠ 0`. -/

/-- `z ↦ φ(z₁, …, z_k) z₀` is smooth when `φ` is. -/
private theorem contDiff_comp_finTail_mul {k : ℕ} {φ : (Fin k → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : Fin (k + 1) → ℝ ↦
      φ (Fin.tail z) * z 0 := by
  have hτ := (Pi.compRightL ℝ (fun _ : Fin (k + 1) ↦ ℝ) Fin.succ).contDiff (n := (⊤ : ℕ∞))
  rw [Fin.coe_compRightL_succ] at hτ
  exact (hφ.comp hτ).mul (contDiff_apply ℝ _ 0)

/-- The tuple `(h, f₁, …, f_k)` consists of test functions. -/
private theorem cons_mem {k : ℕ} {f : Fin k → E → ℝ} (hh : h ∈ T.A₀) (hf : ∀ i, f i ∈ T.A₀) :
    ∀ i, (Fin.cons h f : Fin (k + 1) → E → ℝ) i ∈ T.A₀ :=
  Fin.forall_fin_succ.2 ⟨by simpa, fun i ↦ by simpa using hf i⟩

/-- `A₀` absorbs smooth functions of its elements: `φ(f₁, …, f_k) h ∈ A₀` for smooth `φ`, with
no condition on `φ 0`. -/
theorem comp_mul_mem {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) (hh : h ∈ T.A₀) :
    (fun x ↦ φ (fun i ↦ f i x) * h x) ∈ T.A₀ := by
  simpa [Fin.tail_def] using T.comp_mem _ (contDiff_comp_finTail_mul hφ) (by simp) _
    (cons_mem hh hf)

/-- The diffusion property for `φ(f₁, …, f_k) h`, with `φ` smooth but not necessarily vanishing
at the origin: `Γ(φ(f) h, g) = φ(f) Γ(h, g) + h Σᵢ ∂ᵢφ(f) Γ(fᵢ, g)`. -/
theorem Γ_comp_mul {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (fun x ↦ φ (fun i ↦ f i x) * h x) g =ᵐ[T.μ] fun x ↦
      φ (fun i ↦ f i x) * T.Γ h g x +
        h x * ∑ i, fderiv ℝ φ (fun j ↦ f j x) (Pi.single i 1) * T.Γ (f i) g x := by
  let τ := Pi.compRightL ℝ (fun _ : Fin (k + 1) ↦ ℝ) Fin.succ
  have hτ : ⇑τ = Fin.tail := Fin.coe_compRightL_succ
  have hd (z : Fin (k + 1) → ℝ) : HasFDerivAt (fun z ↦ φ (Fin.tail z) * z 0)
      (φ (Fin.tail z) • ContinuousLinearMap.proj 0 + z 0 • (fderiv ℝ φ (Fin.tail z)).comp τ) z := by
    have hτd := τ.hasFDerivAt (x := z)
    rw [hτ] at hτd
    exact ((hφ.differentiable (by simp) _).hasFDerivAt.comp z hτd).mul (hasFDerivAt_apply 0 z)
  filter_upwards [T.Γ_comp _ (contDiff_comp_finTail_mul hφ) (by simp) _ (cons_mem hh hf) g hg]
    with x hx
  -- evaluate the derivative of `ψ` at the basis vectors, then the tuple `(h, f₁, …, f_k)`
  rw [(hd _).fderiv] at hx
  simp only [Fin.sum_univ_succ, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hτ,
    Fin.tail_single_zero, Fin.tail_single_succ, map_zero,
    Pi.single_eq_same, Pi.single_eq_of_ne' (Fin.succ_ne_zero _), smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add, Fin.cons_zero] at hx
  simp only [Fin.tail_def, Fin.cons_succ] at hx
  rw [hx, Finset.mul_sum]
  simp only [mul_assoc]

/-! ### The chain rule for `L` -/

/-- Integration by parts against a smooth weight:
`-∫ φ(f) Γ(g, k) dμ = ∫ k (φ(f) Lg + Σⱼ ∂ⱼφ(f) Γ(fⱼ, g)) dμ`. -/
private theorem neg_integral_comp_mul_Γ {k : ℕ} {φ : (Fin k → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) (hg : g ∈ T.A₀)
    (hh : h ∈ T.A₀) :
    -∫ x, φ (fun i ↦ f i x) * T.Γ g h x ∂T.μ =
      ∫ x, h x * (φ (fun i ↦ f i x) * T.L g x +
        ∑ j, fderiv ℝ φ (fun i ↦ f i x) (Pi.single j 1) * T.Γ (f j) g x) ∂T.μ := by
  have hφh := comp_mul_mem hφ hf hh
  have hS : (fun x ↦ ∑ j, fderiv ℝ φ (fun i ↦ f i x) (Pi.single j 1) * T.Γ (f j) g x) ∈ T.A₀ :=
    sum_fn_mem fun j ↦ comp_mul_mem (hφ.fderiv_right le_rfl |>.clm_apply contDiff_const) hf
      (T.Γ_mem _ (hf j) g hg)
  have h₁ : ∫ x, φ (fun i ↦ f i x) * T.Γ g h x ∂T.μ =
      ∫ x, φ (fun i ↦ f i x) * T.Γ h g x ∂T.μ :=
    integral_congr_ae <| by filter_upwards [T.Γ_comm g hg h hh] with x hx; rw [hx]
  have h₂ := T.integral_mul_L g hg _ hφh
  rw [integral_congr_ae ((T.Γ_comm g hg _ hφh).trans (Γ_comp_mul hφ hf hh hg)),
    integral_add (integrable_of_mem (comp_mul_mem hφ hf (T.Γ_mem h hh g hg)))
      (integrable_mul_of_mem hh hS)] at h₂
  calc -∫ x, φ (fun i ↦ f i x) * T.Γ g h x ∂T.μ
      = ∫ x, φ (fun i ↦ f i x) * h x * T.L g x ∂T.μ +
          ∫ x, h x * ∑ j, fderiv ℝ φ (fun i ↦ f i x) (Pi.single j 1) * T.Γ (f j) g x ∂T.μ := by
        rw [h₁, h₂]; ring
    _ = _ := by
        rw [← integral_add (integrable_mul_of_mem hφh (T.L_mem g hg))
          (integrable_mul_of_mem hh hS)]
        congr 1; ext x; ring

/-- The chain rule for the generator (Bakry–Gentil–Ledoux, (3.1.6)):
`L ψ(f₁, …, f_k) = Σᵢ ∂ᵢψ(f) Lfᵢ + Σᵢⱼ ∂ᵢ∂ⱼψ(f) Γ(fᵢ, fⱼ)` for smooth `ψ` with `ψ 0 = 0`. -/
theorem L_comp {k : ℕ} (ψ : (Fin k → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0)
    {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) :
    T.L (fun x ↦ ψ fun i ↦ f i x) =ᵐ[T.μ] fun x ↦
      ∑ i, fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * T.L (f i) x +
        ∑ i, ∑ j, fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1) (Pi.single j 1) *
          T.Γ (f i) (f j) x := by
  -- the first partial derivatives `∂ᵢψ` are smooth, and their derivatives are the Hessian
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right le_rfl
  have hd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ fderiv ℝ ψ z (Pi.single i 1) := fun i ↦
    hψ'.clm_apply contDiff_const
  have hdd : ∀ i j z, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (Pi.single i 1)) z (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ ψ) z (Pi.single j 1) (Pi.single i 1) := fun i j z ↦ by
    rw [fderiv_clm_apply (hψ'.differentiable (by simp) z)
      (differentiableAt_const _)]
    simp
  have hR : (fun x ↦ ∑ i, fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * T.L (f i) x +
        ∑ i, ∑ j, fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1) (Pi.single j 1) *
          T.Γ (f i) (f j) x) = fun x ↦ ∑ i, (fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) *
            T.L (f i) x + ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (Pi.single i 1))
              (fun l ↦ f l x) (Pi.single j 1) * T.Γ (f j) (f i) x) := by
    ext x
    simp only [Finset.sum_add_distrib, hdd]
    rw [Finset.sum_comm (f := fun i j ↦ fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1)
      (Pi.single j 1) * T.Γ (f i) (f j) x)]
  have hterm : ∀ i, (fun x ↦ fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * T.L (f i) x +
      ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (Pi.single i 1)) (fun l ↦ f l x) (Pi.single j 1) *
        T.Γ (f j) (f i) x) ∈ T.A₀ := fun i ↦
    add_mem (comp_mul_mem (hd i) hf (T.L_mem _ (hf i))) <| sum_fn_mem fun j ↦
      comp_mul_mem ((hd i).fderiv_right le_rfl |>.clm_apply contDiff_const) hf
        (T.Γ_mem _ (hf j) _ (hf i))
  rw [hR]
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem _ (T.comp_mem ψ hψ hψ0 f hf))
    (sum_fn_mem hterm) fun h hh ↦ ?_
  rw [T.integral_mul_L _ (T.comp_mem ψ hψ hψ0 f hf) h hh,
    integral_congr_ae (T.Γ_comp ψ hψ hψ0 f hf h hh),
    integral_finsetSum _ fun i _ ↦ integrable_of_mem
      (comp_mul_mem (hd i) hf (T.Γ_mem _ (hf i) h hh))]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_mul_of_mem hh (hterm i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ neg_integral_comp_mul_Γ (hd i) hf (hf i) hh

/-- The fundamental identity `L(fg) = f Lg + g Lf + 2 Γ(f, g)` (Bakry–Gentil–Ledoux, (3.1.1)). -/
theorem L_mul (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.L (f * g) =ᵐ[T.μ] f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g := by
  have hfd : fderiv ℝ (fun z : Fin 2 → ℝ ↦ z 0 * z 1) = fun z ↦
      z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        z 1 • ContinuousLinearMap.proj 0 :=
    funext fun z ↦ ((hasFDerivAt_apply 0 z).mul (hasFDerivAt_apply 1 z)).fderiv
  have hfdd : ∀ z, fderiv ℝ (fun z : Fin 2 → ℝ ↦
      z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        z 1 • ContinuousLinearMap.proj 0) z =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) := fun z ↦ by
    exact (((hasFDerivAt_apply (𝕜 := ℝ) 0 z).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)).fun_add
        ((hasFDerivAt_apply (𝕜 := ℝ) 1 z).smul_const
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))).fderiv
  filter_upwards [T.L_comp _ ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)) (by simp) (f := ![f, g])
    (fun i ↦ by fin_cases i <;> simpa), T.Γ_comm g hg f hf] with x hx hc
  simp only [hfd] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hfdd, Fin.sum_univ_two] at hx
  rw [Pi.mul_def, hx, hc]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
    Pi.single_eq_of_ne zero_ne_one, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Smooth functions of one test function -/

/-- `A₀` absorbs smooth functions of a test function: `φ(f) h ∈ A₀` for smooth `φ : ℝ → ℝ`, with
no condition on `φ 0`. -/
theorem comp_mul_mem_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hf : f ∈ T.A₀)
    (hh : h ∈ T.A₀) : φ ∘ f * h ∈ T.A₀ :=
  comp_mul_mem (φ := fun z : Fin 1 → ℝ ↦ φ (z 0)) (hφ.comp (contDiff_apply ℝ _ 0))
    (f := fun _ ↦ f) (fun _ ↦ hf) hh

/-- The diffusion property for `φ(f) h`, with `φ : ℝ → ℝ` smooth but not necessarily vanishing at
the origin: `Γ(φ(f) h, g) = φ(f) Γ(h, g) + φ'(f) h Γ(f, g)`. -/
theorem Γ_comp_mul_left {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀)
    (hg : g ∈ T.A₀) : T.Γ (φ ∘ f * h) g =ᵐ[T.μ] fun x ↦
      φ (f x) * T.Γ h g x + deriv φ (f x) * h x * T.Γ f g x := by
  filter_upwards [Γ_comp_mul (φ := fun z : Fin 1 → ℝ ↦ φ (z 0)) (hφ.comp (contDiff_apply ℝ _ 0))
    (f := fun _ ↦ f) (fun _ ↦ hf) hh hg] with x hx
  simp only [Fin.sum_univ_one, (hasFDerivAt_comp_apply_zero hφ _).fderiv, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hx
  rw [Pi.mul_def]
  simp only [Function.comp_apply, hx]
  ring

/-- The diffusion property for `φ(f) h` in the second argument,
`Γ(g, φ(f) h) = φ(f) Γ(g, h) + φ'(f) h Γ(g, f)`. -/
theorem Γ_comp_mul_right {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hg : g ∈ T.A₀) (hf : f ∈ T.A₀)
    (hh : h ∈ T.A₀) : T.Γ g (φ ∘ f * h) =ᵐ[T.μ] fun x ↦
      φ (f x) * T.Γ g h x + deriv φ (f x) * h x * T.Γ g f x := by
  filter_upwards [T.Γ_comm g hg _ (comp_mul_mem_of_contDiff hφ hf hh),
    Γ_comp_mul_left hφ hf hh hg, T.Γ_comm h hh g hg, T.Γ_comm f hf g hg] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-- The chain rule for the generator and a function `ψ` of one variable,
`L ψ(f) = ψ'(f) Lf + ψ''(f) Γ(f, f)`. -/
theorem L_comp_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0)
    (hf : f ∈ T.A₀) : T.L (ψ ∘ f) =ᵐ[T.μ] fun x ↦
      deriv ψ (f x) * T.L f x + deriv (deriv ψ) (f x) * T.Γ f f x := by
  have hψ' := (contDiff_infty_iff_deriv.1 hψ).2
  let π : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  -- the first two derivatives of `z ↦ ψ (z 0)` on `Fin 1 → ℝ`
  have h₁ : fderiv ℝ (fun z : Fin 1 → ℝ ↦ ψ (z 0)) = fun z ↦ deriv ψ (z 0) • π :=
    funext fun z ↦ (hasFDerivAt_comp_apply_zero hψ z).fderiv
  have h₂ (z : Fin 1 → ℝ) : fderiv ℝ (fun z : Fin 1 → ℝ ↦ deriv ψ (z 0) • π) z =
      (deriv (deriv ψ) (z 0) • π).smulRight π :=
    ((hasFDerivAt_comp_apply_zero hψ' z).smul_const π).fderiv
  simpa [h₁, h₂, π, Function.comp_def] using
    L_comp (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0)) hψ0
      (f := fun _ ↦ f) fun _ ↦ hf

/-- The generator on `φ(f) h`, with `φ : ℝ → ℝ` smooth but not necessarily vanishing at the origin:
`L(φ(f) h) = φ(f) Lh + h (φ'(f) Lf + φ''(f) Γ(f, f)) + 2 φ'(f) Γ(f, h)`. -/
theorem L_comp_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.L (φ ∘ f * h) =ᵐ[T.μ] fun x ↦ φ (f x) * T.L h x +
      h x * (deriv φ (f x) * T.L f x + deriv (deriv φ) (f x) * T.Γ f f x) +
        2 * deriv φ (f x) * T.Γ f h x := by
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) fun y ↦ φ y - φ 0 := hφ.sub contDiff_const
  have hm := comp_mem_of_contDiff hφ' (sub_self _) hf
  have hd : deriv (fun y ↦ φ y - φ 0) = deriv φ := deriv_sub_const_fun _
  -- split `φ(f) h` into products of test functions
  have e : φ ∘ f * h = (fun y ↦ φ y - φ 0) ∘ f * h + φ 0 • h := by
    ext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  rw [e]
  filter_upwards [L_add (mul_mem hm hh) (SMulMemClass.smul_mem (φ 0) hh), L_mul hm hh,
    L_smul (φ 0) hh, L_comp_of_contDiff hφ' (sub_self _) hf, Γ_comp_left hφ' (sub_self _) hf hh]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    at h₁ h₂ h₃
  rw [h₁, h₂, h₃, h₄, h₅, hd]
  ring

/-! ### Almost everywhere congruence of `Γ` -/

/-- On `A₀`, `Γ(f, g)` depends only on the almost everywhere class of `g`. -/
theorem Γ_congr_ae_right (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (hgh : g =ᵐ[T.μ] h) :
    T.Γ f g =ᵐ[T.μ] T.Γ f h := by
  have hfgh : f * g =ᵐ[T.μ] f * h := hgh.mono fun x hx ↦ by simp only [Pi.mul_apply, hx]
  filter_upwards [L_mul hf hg, L_mul hf hh, L_congr_ae (mul_mem hf hg) (mul_mem hf hh) hfgh,
    L_congr_ae hg hh hgh, hgh] with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
  rw [h₃, h₂, h₄, h₅] at h₁
  linarith

/-- On `A₀`, `Γ(f, g)` depends only on the almost everywhere class of `f`. -/
theorem Γ_congr_ae_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) (hfh : f =ᵐ[T.μ] h) :
    T.Γ f g =ᵐ[T.μ] T.Γ h g := by
  filter_upwards [T.Γ_comm f hf g hg, Γ_congr_ae_right hg hf hh hfh, T.Γ_comm g hg h hh]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-! ### The Cauchy–Schwarz inequality -/

private theorem Γ_add_smul_self (c : ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∀ᵐ x ∂T.μ, T.Γ (f + c • g) (f + c • g) x =
      T.Γ f f x + 2 * c * T.Γ f g x + c ^ 2 * T.Γ g g x := by
  have hcg := SMulMemClass.smul_mem c hg
  filter_upwards [Γ_add_left hf hcg (add_mem hf hcg), Γ_smul_left c hg (add_mem hf hcg),
    Γ_add_right hf hf hcg, Γ_smul_right c hf hg, Γ_add_right hg hf hcg, Γ_smul_right c hg hg,
    T.Γ_comm g hg f hf] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  ring

/-- The Cauchy–Schwarz inequality `Γ(f, g)² ≤ Γ(f, f) Γ(g, g)`. -/
theorem Γ_sq_le (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ f g ^ 2 ≤ᵐ[T.μ] T.Γ f f * T.Γ g g := by
  -- nonnegativity of `Γ(f + q g)` for all rational `q` at once
  have hq : ∀ᵐ x ∂T.μ, ∀ q : ℚ,
      0 ≤ T.Γ f f x + 2 * q * T.Γ f g x + q ^ 2 * T.Γ g g x := by
    rw [ae_all_iff]
    intro q
    filter_upwards [T.Γ_self_nonneg _ (add_mem hf (SMulMemClass.smul_mem (q : ℝ) hg)),
      Γ_add_smul_self q hf hg] with x h₁ h₂
    rwa [Pi.zero_apply, h₂] at h₁
  filter_upwards [hq] with x hx using sq_le_mul_of_forall_rat_nonneg hx

/-! ### The Dirichlet form -/

/-- The `L²` continuity estimate `|∫ Γ(f, g) dμ| ≤ ‖Lf‖₂ ‖g‖₂` (Bakry–Gentil–Ledoux, D4). -/
theorem abs_integral_Γ_le (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    |∫ x, T.Γ f g x ∂T.μ| ≤ (eLpNorm (T.L f) 2 T.μ).toReal * (eLpNorm g 2 T.μ).toReal := by
  have hLf := memLp_two_of_mem (T.L_mem f hf)
  have hg2 := memLp_two_of_mem hg
  have h := abs_real_inner_le_norm (hg2.toLp g) (hLf.toLp (T.L f))
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp,
    integral_congr_ae (hg2.coeFn_toLp.mp (hLf.coeFn_toLp.mono fun x hx₁ hx₂ ↦ by
      rw [hx₁, hx₂, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]))] at h
  rw [← neg_neg (∫ x, T.Γ f g x ∂T.μ), ← T.integral_mul_L f hf g hg, abs_neg, mul_comm]
  simpa [mul_comm] using h

/-- The Dirichlet form `ℰ(f, g) = ∫ Γ(f, g) dμ` on the test algebra `A₀`. -/
def dirichletForm : LinearMap.BilinForm ℝ T.A₀ :=
  LinearMap.mk₂ ℝ (fun f g ↦ ∫ x, T.Γ f g x ∂T.μ)
    (fun f f' g ↦ by
      rw [NonUnitalSubalgebra.coe_add,
        integral_congr_ae (Γ_add_left f.property f'.property g.property),
        integral_add' (integrable_of_mem (T.Γ_mem _ f.property _ g.property))
          (integrable_of_mem (T.Γ_mem _ f'.property _ g.property))])
    (fun c f g ↦ by
      rw [NonUnitalSubalgebra.coe_smul, integral_congr_ae (Γ_smul_left c f.property g.property)]
      simp [integral_const_mul])
    (fun f g g' ↦ by
      rw [NonUnitalSubalgebra.coe_add,
        integral_congr_ae (Γ_add_right f.property g.property g'.property),
        integral_add' (integrable_of_mem (T.Γ_mem _ f.property _ g.property))
          (integrable_of_mem (T.Γ_mem _ f.property _ g'.property))])
    (fun c f g ↦ by
      rw [NonUnitalSubalgebra.coe_smul, integral_congr_ae (Γ_smul_right c f.property g.property)]
      simp [integral_const_mul])

/-- The defining formula of the Dirichlet form. -/
@[simp]
theorem dirichletForm_apply (f g : T.A₀) : T.dirichletForm f g = ∫ x, T.Γ f g x ∂T.μ := by
  simp [dirichletForm]

/-- The Dirichlet form in terms of the generator, `ℰ(f, g) = -∫ f Lg dμ`. -/
theorem dirichletForm_eq_neg_integral_mul_L (f g : T.A₀) :
    T.dirichletForm f g = -∫ x, (f : E → ℝ) x * T.L g x ∂T.μ := by
  rw [dirichletForm_apply, integral_Γ f.property g.property]

/-- The Dirichlet form is symmetric. -/
theorem isSymm_dirichletForm : T.dirichletForm.IsSymm :=
  ⟨fun f g ↦ by
    simp only [dirichletForm_apply]
    exact integral_congr_ae (T.Γ_comm _ f.property _ g.property)⟩

/-- The Dirichlet form is nonnegative. -/
theorem isNonneg_dirichletForm : T.dirichletForm.IsNonneg :=
  ⟨fun f ↦ by rw [dirichletForm_apply]; exact integral_nonneg_of_ae (T.Γ_self_nonneg _ f.property)⟩

end DiffusionTriple

end TauCeti
