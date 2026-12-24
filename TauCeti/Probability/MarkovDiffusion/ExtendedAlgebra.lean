/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup

/-!
# Extended algebras for diffusion triples

An extended algebra is the algebra of functions on which the Bakry--Émery calculus is used
after the test algebra `A₀`.  The fields record the hypotheses F1--F9 of Bakry, Gentil and
Ledoux, including the ideal property, order detection, the extended operators, their chain
rules, integration by parts, semigroup stability and connexity.

The operators are separate fields because a diffusion triple only specifies `Γ` and `L` on
`A₀`.  The agreement fields make the extension a genuine extension of the test-algebra
operators.  The last lemmas record the almost-everywhere invariance that is used when defining
`Γ₂` and the curvature-dimension condition on the extended algebra.

This is the Layer 4.1 interface of the MarkovDiffusionOperators roadmap.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-- An extended algebra for a diffusion triple, satisfying hypotheses F1--F9 of BGL §3.3. -/
structure ExtendedAlgebra (T : DiffusionTriple E) where
  /-- The algebra containing the test algebra and the constants. -/
  A : Subalgebra ℝ (E → ℝ)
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

variable {𝓐 : T.ExtendedAlgebra}

@[instance]
theorem sigmaFinite : SigmaFinite T.μ := T.sigmaFinite

theorem mem_A₀ (f : E → ℝ) (hf : f ∈ T.A₀) : f ∈ 𝓐.A := 𝓐.A₀_le f hf

theorem L_congr_ae (f g : E → ℝ) (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A)
    (hfg : f =ᵐ[T.μ] g) : 𝓐.L f =ᵐ[T.μ] 𝓐.L g := by
  have hL : 𝓐.L f - 𝓐.L g ∈ 𝓐.A := sub_mem (𝓐.L_mem f hf) (𝓐.L_mem g hg)
  have hpair : ∀ h ∈ T.A₀, 0 ≤ h →
      ∫ x, h x * (𝓐.L f x - 𝓐.L g x) ∂T.μ = 0 := by
    intro h hh _
    have hfh := (𝓐.integration_by_parts f hf h hh).1
    have hgh := (𝓐.integration_by_parts g hg h hh).1
    have hfg' : (fun x ↦ f x * T.L h x) =ᵐ[T.μ] fun x ↦ g x * T.L h x :=
      hfg.mono fun x hx ↦ by simp only [hx]
    have hfgint : (∫ x, f x * T.L h x ∂T.μ) = ∫ x, g x * T.L h x ∂T.μ :=
      integral_congr_ae hfg'
    have heq : (∫ x, h x * 𝓐.L f x ∂T.μ) = ∫ x, h x * 𝓐.L g x ∂T.μ := by
      rw [hfh, hgh, (𝓐.integration_by_parts f hf h hh).2,
        (𝓐.integration_by_parts g hg h hh).2, hfgint]
    have hinter : (∫ x, h x * (𝓐.L f x - 𝓐.L g x) ∂T.μ) =
        (∫ x, h x * 𝓐.L f x ∂T.μ) - ∫ x, h x * 𝓐.L g x ∂T.μ := by
      calc
        (∫ x, h x * (𝓐.L f x - 𝓐.L g x) ∂T.μ) =
            ∫ x, (h x * 𝓐.L f x - h x * 𝓐.L g x) ∂T.μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = _ := integral_sub
          (by
            convert integrable_of_mem (𝓐.ideal _ (𝓐.L_mem f hf) h hh) using 1
            ext x
            simp [mul_comm])
          (by
            convert integrable_of_mem (𝓐.ideal _ (𝓐.L_mem g hg) h hh) using 1
            ext x
            simp [mul_comm])
    rw [hinter, heq, sub_self]
  have hpos := 𝓐.order_detection _ hL
    (fun h hh hnonneg ↦ le_of_eq (hpair h hh hnonneg).symm)
  have hneg : 0 ≤ᵐ[T.μ] -(𝓐.L f - 𝓐.L g) := by
    have h := 𝓐.order_detection _ (neg_mem hL)
      (fun h hh hnonneg ↦ by
        have hz : (∫ x, h x * (-(𝓐.L f - 𝓐.L g)) x ∂T.μ) =
            -(∫ x, h x * (𝓐.L f x - 𝓐.L g x) ∂T.μ) := by
          calc
            (∫ x, h x * (-(𝓐.L f - 𝓐.L g)) x ∂T.μ) =
                ∫ x, -(h x * (𝓐.L f x - 𝓐.L g x)) ∂T.μ := by
              apply integral_congr_ae
              filter_upwards [] with x
              simp only [Pi.neg_apply, Pi.sub_apply]
              ring
            _ = _ := integral_neg _
        rw [hz, hpair h hh hnonneg, neg_zero])
    simpa only [Pi.neg_apply] using h
  filter_upwards [hpos, hneg] with x hx hy
  change 0 ≤ 𝓐.L f x - 𝓐.L g x at hx
  change 0 ≤ -(𝓐.L f x - 𝓐.L g x) at hy
  linarith

theorem Γ_congr_ae_right (f g h : E → ℝ) (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (hh : h ∈ 𝓐.A)
    (hgh : g =ᵐ[T.μ] h) : 𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ f h := by
  have hprod : f * g =ᵐ[T.μ] f * h := hgh.mono fun x hx ↦ by simp only [Pi.mul_apply, hx]
  filter_upwards [𝓐.Γ_def f hf g hg, 𝓐.Γ_def f hf h hh,
    L_congr_ae (𝓐 := 𝓐) (f * g) (f * h) (mul_mem hf hg) (mul_mem hf hh) hprod,
    L_congr_ae (𝓐 := 𝓐) g h hg hh hgh, hgh] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]

theorem Γ_congr_ae_left (f g h : E → ℝ) (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) (hh : h ∈ 𝓐.A)
    (hfh : f =ᵐ[T.μ] h) : 𝓐.Γ f g =ᵐ[T.μ] 𝓐.Γ h g := by
  have hprod : f * g =ᵐ[T.μ] h * g := hfh.mono fun x hx ↦ by simp only [Pi.mul_apply, hx]
  filter_upwards [𝓐.Γ_def f hf g hg, 𝓐.Γ_def h hh g hg,
    L_congr_ae (𝓐 := 𝓐) (f * g) (h * g) (mul_mem hf hg) (mul_mem hh hg) hprod,
    L_congr_ae (𝓐 := 𝓐) f h hf hh hfh, hfh] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]

theorem L_eq_test (f : E → ℝ) (hf : f ∈ T.A₀) : 𝓐.L f =ᵐ[T.μ] T.L f :=
  𝓐.L_eq f hf

theorem Γ_eq_test (f g : E → ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    𝓐.Γ f g =ᵐ[T.μ] T.Γ f g := 𝓐.Γ_eq f hf g hg

theorem fundamental_identity (f g : E → ℝ) (hf : f ∈ 𝓐.A) (hg : g ∈ 𝓐.A) :
    𝓐.L (f * g) =ᵐ[T.μ] f * 𝓐.L g + g * 𝓐.L f + (2 : ℝ) • 𝓐.Γ f g := by
  filter_upwards [𝓐.Γ_def f hf g hg] with x hx
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
  linarith

end ExtendedAlgebra

end TauCeti.DiffusionTriple
