/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup

/-!
# Extended algebras for diffusion triples

An extended algebra is an algebra of measurable functions on which the Bakry--Émery calculus is used
after the test algebra `A₀`.  The fields record the hypotheses F1--F9 of Bakry, Gentil and
Ledoux, including the ideal property, order detection, the extended operators, their chain
rules, integration by parts, semigroup stability and connexity.

The operators are separate fields because a diffusion triple only specifies `Γ` and `L` on
`A₀`.  The agreement fields make the extension a genuine extension of the test-algebra
operators.  The last lemmas record the almost-everywhere invariance that is used when defining
`Γ₂` and the curvature-dimension condition on the extended algebra.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, Definition 3.3.1 and hypotheses F1–F9.
* The interface is adapted from the closed, unmerged Tau Ceti PR #68455 by Vilin97,
  with measurability required explicitly and the a.e. invariance proofs reorganized.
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
  /-- The extension of the generator. -/
  L : (E → ℝ) → E → ℝ
  /-- The extension of the carré du champ. -/
  Γ : (E → ℝ) → (E → ℝ) → E → ℝ
  /-- F4: the extended generator preserves the extended algebra. -/
  L_mem : ∀ f ∈ A, L f ∈ A
  /-- F4: the extended carré du champ preserves the extended algebra. -/
  Γ_mem : ∀ f ∈ A, ∀ g ∈ A, Γ f g ∈ A
  /-- The extended generator agrees a.e. with the test generator. -/
  L_eq : ∀ f ∈ T.A₀, L f =ᵐ[T.μ] T.L f
  /-- The extended carré du champ agrees a.e. with the test carré du champ. -/
  Γ_eq : ∀ f ∈ T.A₀, ∀ g ∈ T.A₀, Γ f g =ᵐ[T.μ] T.Γ f g
  /-- F4: the extended carré du champ is given by the fundamental identity. -/
  Γ_def : ∀ f ∈ A, ∀ g ∈ A,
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
  semigroup_mem : ∀ (f : E → ℝ) (hf : f ∈ T.A₀) (t : ℝ≥0), ∃ g ∈ A,
    (T.semigroup t (T.toL2 ⟨f, hf⟩) : E → ℝ) =ᵐ[T.μ] g
  /-- F9: connexity, in its a.e. form. -/
  connexity : ∀ f ∈ A, Γ f f =ᵐ[T.μ] 0 → ∃ c : ℝ, f =ᵐ[T.μ] fun _ ↦ c

namespace ExtendedAlgebra

variable {𝓐 : T.ExtendedAlgebra} {f g h : E → ℝ}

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
    filter_upwards [hp] with x hx
    exact sub_nonneg.mp hx
  exact (hnonneg hg hf (fun h hh hn ↦ (heq h hh hn).symm)).antisymm
    (hnonneg hf hg heq)

/-- The extended generator depends only on the a.e. class of its argument in `A`. -/
theorem L_congr_ae (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (hfg : f =ᵐ[T.μ] g) :
    𝓐.L f =ᵐ[T.μ] 𝓐.L g := by
  refine ae_eq_of_forall_integral_mul_eq (𝓐.L_mem f hf) (𝓐.L_mem g hg) fun h hh _ ↦ ?_
  rw [(𝓐.integration_by_parts f hf h hh).1, (𝓐.integration_by_parts g hg h hh).1,
    (𝓐.integration_by_parts f hf h hh).2, (𝓐.integration_by_parts g hg h hh).2]
  simp only [neg_neg]
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- The fundamental identity on the extended algebra. -/
theorem L_mul (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.L (f * g) =ᵐ[T.μ] f * 𝓐.L g + g * 𝓐.L f + (2 : ℝ) • 𝓐.Γ f g := by
  filter_upwards [𝓐.Γ_def f hf g hg] with x hx
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- The extended carré du champ is symmetric. -/
theorem Γ_comm (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) : 𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ g f := by
  filter_upwards [𝓐.Γ_def f hf g hg, 𝓐.Γ_def g hg f hf] with x h₁ h₂
  rw [mul_comm g f] at h₂
  linarith

/-- The extended carré du champ respects a.e. equality in both arguments. -/
theorem Γ_congr_ae {f' g' : E → ℝ} (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A)
    (hf' : f' ∈ 𝓐.A) (hg' : g' ∈ 𝓐.A) (hff' : f =ᵐ[T.μ] f') (hgg' : g =ᵐ[T.μ] g') :
    𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ f' g' := by
  filter_upwards [𝓐.Γ_def f hf g hg, 𝓐.Γ_def f' hf' g' hg',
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
    have hd := (hψ.differentiable (by simp) (z 0)).hasFDerivAt.comp z (hasFDerivAt_apply 0 z)
    simpa [Function.comp_def] using congrArg (· (Pi.single 0 1)) hd.fderiv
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
