/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup
import Mathlib.Order.Filter.Ring
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Extended algebras for diffusion triples

An extended algebra is an algebra of measurable functions on which the Bakry--Émery calculus is used
after the test algebra `A₀`.  The fields record the hypotheses F1--F9 of Bakry, Gentil and
Ledoux, including the ideal property, order detection, the extended operators, their chain
rules, integration by parts, semigroup stability and connexity.

The extended operators agree almost everywhere with the test-algebra operators by integration by
parts and the fundamental identity. They are zero outside their respective domains, so the carrier
and the operator values on it determine the extended algebra. The extended operators respect
almost-everywhere equality on the carrier, as needed to define `Γ₂` and the curvature-dimension
condition on the extended algebra.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, Definition 3.3.1 and hypotheses F1–F9.
* The interface is adapted from Tau Ceti PR #68455 by Vilin97.
* The extended calculus follows the test-algebra results in
  `TauCeti.Probability.MarkovDiffusion.DiffusionTriple`, in particular `DiffusionTriple.L_congr_ae`,
  `DiffusionTriple.Γ_congr_ae_right`, `DiffusionTriple.Γ_congr_ae_left`,
  `DiffusionTriple.Γ_comp_left` and `DiffusionTriple.Γ_comp_self`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-- An algebra of measurable functions extending a diffusion triple, satisfying hypotheses
F1–F9 of Bakry–Gentil–Ledoux §3.3. The extended operators agree a.e. with those on `A₀`. -/
structure ExtendedAlgebra (T : DiffusionTriple E) where
  /-- The algebra containing the test algebra and the constants. -/
  A : Subalgebra ℝ (E → ℝ)
  /-- Every extended-algebra element is measurable. -/
  measurable_of_mem : ∀ f ∈ A, Measurable f
  /-- The test algebra embeds in the extended algebra. -/
  A₀_le : ∀ f, f ∈ T.A₀ → f ∈ A
  /-- F1: multiplication by an extended-algebra element preserves the test algebra. -/
  ideal : ∀ f ∈ A, ∀ h ∈ T.A₀, f * h ∈ T.A₀
  /-- F2: nonnegative pairings against test functions detect nonnegativity a.e. -/
  order_detection : ∀ f ∈ A,
    (∀ h ∈ T.A₀, 0 ≤ h → 0 ≤ ∫ x, h x * f x ∂T.μ) → 0 ≤ᵐ[T.μ] f
  /-- F3: the extended algebra is stable under smooth finite-dimensional composition. -/
  comp_mem : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A) →
      (fun x ↦ ψ (fun i ↦ f i x)) ∈ A
  /-- The extension of the generator, with domain `A`. -/
  L : (E → ℝ) → E → ℝ
  /-- The extension of the carré du champ, with domain `A × A`. -/
  Γ : (E → ℝ) → (E → ℝ) → E → ℝ
  /-- The extended generator is zero outside `A`. -/
  L_eq_zero_of_notMem : ∀ f ∉ A, L f = 0
  /-- The extended carré du champ is zero outside `A × A`. -/
  Γ_eq_zero_of_notMem : ∀ f g, f ∉ A ∨ g ∉ A → Γ f g = 0
  /-- F4: the extended generator preserves the extended algebra. -/
  L_mem : ∀ f ∈ A, L f ∈ A
  /-- F4: the extended carré du champ preserves the extended algebra. -/
  Γ_mem : ∀ f ∈ A, ∀ g ∈ A, Γ f g ∈ A
  /-- F4: the extended carré du champ satisfies the fundamental identity a.e. -/
  Γ_ae_eq_half_sub : ∀ f ∈ A, ∀ g ∈ A,
    Γ f g =ᵐ[T.μ] (fun x ↦ (L (f * g) x - f x * L g x - g x * L f x) / 2)
  /-- F4: the extended carré du champ is nonnegative on the diagonal. -/
  Γ_self_nonneg : ∀ f ∈ A, 0 ≤ᵐ[T.μ] Γ f f
  /-- F5: the extended carré du champ satisfies the diffusion property. -/
  Γ_comp : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
    ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A) → ∀ g ∈ A,
      Γ (fun x ↦ ψ (fun i ↦ f i x)) g =ᵐ[T.μ]
        fun x ↦ ∑ i, fderiv ℝ ψ (fun j ↦ f j x) (Pi.single i 1) * Γ (f i) g x
  /-- F6: the extended generator satisfies the second-order chain rule. -/
  L_comp : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
    ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A) →
      L (fun x ↦ ψ (fun i ↦ f i x)) =ᵐ[T.μ] fun x ↦
        ∑ i, fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * L (f i) x +
          ∑ i, ∑ j, fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1)
            (Pi.single j 1) * Γ (f i) (f j) x
  /-- F7: integration by parts with one test-algebra argument. -/
  integration_by_parts : ∀ f ∈ A, ∀ g ∈ T.A₀,
    (∫ x, g x * L f x ∂T.μ = -∫ x, Γ f g x ∂T.μ ∧
      ∫ x, Γ f g x ∂T.μ = -∫ x, f x * T.L g x ∂T.μ)
  /-- F8: the semigroup sends test functions into the extended algebra a.e. -/
  exists_mem_semigroup_ae_eq : ∀ (f : E → ℝ) (hf : f ∈ T.A₀) (t : ℝ≥0), ∃ g ∈ A,
    (T.semigroup t (T.toL2 ⟨f, hf⟩) : E → ℝ) =ᵐ[T.μ] g
  /-- F9: connexity, in its a.e. form. -/
  connexity : ∀ f ∈ A, Γ f f =ᵐ[T.μ] 0 → ∃ c : ℝ, f =ᵐ[T.μ] fun _ ↦ c

namespace ExtendedAlgebra

variable {𝓐 : T.ExtendedAlgebra} {f g h : E → ℝ}

/-- The carrier and the values of the extended operators on it determine an extended algebra. -/
@[ext]
theorem ext {𝓐₁ 𝓐₂ : T.ExtendedAlgebra} (hA : 𝓐₁.A = 𝓐₂.A)
    (hL : ∀ f ∈ 𝓐₁.A, 𝓐₁.L f = 𝓐₂.L f)
    (hΓ : ∀ f ∈ 𝓐₁.A, ∀ g ∈ 𝓐₁.A, 𝓐₁.Γ f g = 𝓐₂.Γ f g) : 𝓐₁ = 𝓐₂ := by
  have hL' : 𝓐₁.L = 𝓐₂.L := by
    funext f
    by_cases hf : f ∈ 𝓐₁.A
    · exact hL f hf
    · rw [𝓐₁.L_eq_zero_of_notMem f hf, 𝓐₂.L_eq_zero_of_notMem f (hA ▸ hf)]
  have hΓ' : 𝓐₁.Γ = 𝓐₂.Γ := by
    funext f g
    by_cases hfg : f ∉ 𝓐₁.A ∨ g ∉ 𝓐₁.A
    · rw [𝓐₁.Γ_eq_zero_of_notMem f g hfg, 𝓐₂.Γ_eq_zero_of_notMem f g (hA ▸ hfg)]
    · simp only [not_or, not_not] at hfg
      exact hΓ f hfg.1 g hfg.2
  cases 𝓐₁
  cases 𝓐₂
  cases hA
  cases hL'
  cases hΓ'
  rfl

/-- Pairings against nonnegative test functions determine extended-algebra elements a.e. -/
theorem ae_eq_of_forall_integral_mul_eq (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A)
    (heq : ∀ h ∈ T.A₀, 0 ≤ h →
      ∫ x, h x * f x ∂T.μ = ∫ x, h x * g x ∂T.μ) : f =ᵐ[T.μ] g := by
  have hnonneg {u v : E → ℝ} (hu : u ∈ 𝓐.A) (hv : v ∈ 𝓐.A)
      (huv : ∀ h ∈ T.A₀, 0 ≤ h →
        ∫ x, h x * u x ∂T.μ = ∫ x, h x * v x ∂T.μ) : v ≤ᵐ[T.μ] u := by
    have hp := 𝓐.order_detection (u - v) (sub_mem hu hv) (fun h hh hn ↦ by
      have hiu := integrable_of_mem (T := T) (𝓐.ideal u hu h hh)
      have hiv := integrable_of_mem (T := T) (𝓐.ideal v hv h hh)
      simp only [Pi.sub_apply, mul_sub]
      rw [integral_sub (by simpa only [Pi.mul_def, mul_comm] using hiu)
          (by simpa only [Pi.mul_def, mul_comm] using hiv),
        huv h hh hn, sub_self])
    exact Filter.eventually_sub_nonneg.mp hp
  exact (hnonneg hg hf (fun h hh hn ↦ (heq h hh hn).symm)).antisymm
    (hnonneg hf hg heq)

/-- The extended generator agrees a.e. with the test generator on `A₀`. -/
theorem L_ae_eq (hf : f ∈ T.A₀) : 𝓐.L f =ᵐ[T.μ] T.L f := by
  have hfA := 𝓐.A₀_le f hf
  refine ae_eq_of_forall_integral_mul_eq (𝓐.L_mem f hfA) (𝓐.A₀_le _ (T.L_mem f hf))
    fun h hh _ ↦ ?_
  rw [(𝓐.integration_by_parts f hfA h hh).1, (𝓐.integration_by_parts f hfA h hh).2,
    neg_neg, integral_mul_L_comm hh hf]

/-- The extended generator depends only on the a.e. class of its argument in `A`. -/
theorem L_congr_ae (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (hfg : f =ᵐ[T.μ] g) :
    𝓐.L f =ᵐ[T.μ] 𝓐.L g := by
  refine ae_eq_of_forall_integral_mul_eq (𝓐.L_mem f hf) (𝓐.L_mem g hg) fun h hh _ ↦ ?_
  rw [(𝓐.integration_by_parts f hf h hh).1, (𝓐.integration_by_parts g hg h hh).1,
    (𝓐.integration_by_parts f hf h hh).2, (𝓐.integration_by_parts g hg h hh).2]
  simp only [neg_neg]
  exact integral_congr_ae (hfg.mul_right (f₃ := T.L h))

/-- The fundamental identity on the extended algebra. -/
theorem L_mul (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.L (f * g) =ᵐ[T.μ] f * 𝓐.L g + g * 𝓐.L f + (2 : ℝ) • 𝓐.Γ f g := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg] with x hx
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- The extended carré du champ agrees a.e. with the test carré du champ on `A₀`. -/
theorem Γ_ae_eq (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : 𝓐.Γ f g =ᵐ[T.μ] T.Γ f g := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f (𝓐.A₀_le f hf) g (𝓐.A₀_le g hg),
    T.L_mul hf hg, 𝓐.L_ae_eq (mul_mem hf hg), 𝓐.L_ae_eq hf, 𝓐.L_ae_eq hg]
    with x hΓ hmul hfg hLf hLg
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hmul
  rw [hΓ, hfg, hLf, hLg, hmul]
  ring

/-- The extended carré du champ is symmetric. -/
theorem Γ_comm (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) : 𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ g f := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg, 𝓐.Γ_ae_eq_half_sub g hg f hf] with x h₁ h₂
  rw [mul_comm g f] at h₂
  linarith

/-- The extended carré du champ respects a.e. equality in both arguments. -/
theorem Γ_congr_ae {f' g' : E → ℝ} (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A)
    (hf' : f' ∈ 𝓐.A) (hg' : g' ∈ 𝓐.A) (hff' : f =ᵐ[T.μ] f') (hgg' : g =ᵐ[T.μ] g') :
    𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ f' g' := by
  filter_upwards [𝓐.Γ_ae_eq_half_sub f hf g hg, 𝓐.Γ_ae_eq_half_sub f' hf' g' hg',
    L_congr_ae (mul_mem hf hg) (mul_mem hf' hg') (hff'.mul hgg'),
    L_congr_ae hf hf' hff', L_congr_ae hg hg' hgg', hff', hgg']
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

/-- A smooth function of one extended-algebra element is in the extended algebra. -/
theorem comp_mem_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hf : f ∈ 𝓐.A) : ψ ∘ f ∈ 𝓐.A :=
  𝓐.comp_mem (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0))
    (fun _ ↦ f) (fun _ ↦ hf)

/-- The unary chain rule on the extended algebra, with no restriction on `ψ 0`. -/
theorem Γ_comp_left {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hf : f ∈ 𝓐.A)
    (hg : g ∈ 𝓐.A) : 𝓐.Γ (ψ ∘ f) g =ᵐ[T.μ] fun x ↦ deriv ψ (f x) * 𝓐.Γ f g x := by
  have hd (z : Fin 1 → ℝ) :
      fderiv ℝ (fun z : Fin 1 → ℝ ↦ ψ (z 0)) z (Pi.single 0 1) = deriv ψ (z 0) := by
    simpa only [Fin.prod_univ_one, Function.update_self] using
      fderiv_prod_comp_eval_apply_single (φ := fun _ ↦ ψ) (y := z)
        (fun i ↦ hψ.differentiable (by simp) (z i)) 0
  simpa only [Fin.sum_univ_one, hd, Function.comp_def] using
    𝓐.Γ_comp (fun z : Fin 1 → ℝ ↦ ψ (z 0)) (hψ.comp (contDiff_apply ℝ _ 0))
      (fun _ ↦ f) (fun _ ↦ hf) g hg

/-- The chain rule in both slots on the diagonal of the extended carré du champ. -/
theorem Γ_comp_self {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hf : f ∈ 𝓐.A) :
    𝓐.Γ (ψ ∘ f) (ψ ∘ f) =ᵐ[T.μ] fun x ↦ deriv ψ (f x) ^ 2 * 𝓐.Γ f f x := by
  have hc := comp_mem_of_contDiff hψ hf
  filter_upwards [Γ_comp_left hψ hf hc, Γ_comm hf hc, Γ_comp_left hψ hf hf]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  ring

/-- The energy density of a square is `Γ(f²) = 4 f² Γ(f)`. -/
theorem Γ_sq (hf : f ∈ 𝓐.A) :
    𝓐.Γ (f ^ 2) (f ^ 2) =ᵐ[T.μ] fun x ↦ 4 * f x ^ 2 * 𝓐.Γ f f x := by
  filter_upwards [Γ_comp_self (𝓐 := 𝓐) (ψ := fun y : ℝ ↦ y ^ 2) (by fun_prop) hf]
    with x hx
  simp only [Pi.pow_def, Function.comp_def] at hx ⊢
  rw [hx]
  simp only [deriv_pow_field]
  ring

end ExtendedAlgebra

end TauCeti.DiffusionTriple
