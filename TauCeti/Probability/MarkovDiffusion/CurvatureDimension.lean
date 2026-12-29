/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.DiffusionTriple
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The iterated carré du champ and the curvature-dimension condition

On a diffusion triple, the *iterated carré du champ* is
`Γ₂(f, g) = ½ (L Γ(f, g) - Γ(f, Lg) - Γ(Lf, g))`, and the *Hessian* of `f` is the bilinear
expression `H(f)(g, h) = ½ (Γ(g, Γ(f, h)) + Γ(h, Γ(f, g)) - Γ(f, Γ(g, h)))`. The
*curvature-dimension condition* `CD(ρ, n)`, for `ρ ∈ ℝ` and a dimension `1 ≤ n ≤ ∞`, is the
inequality `Γ₂(f, f) ≥ ρ Γ(f, f) + (Lf)² / n`, with the second term absent when `n = ∞`. It is the
Bakry–Émery lower bound on the Ricci curvature and upper bound on the dimension of the triple,
from which gradient bounds for the Markov semigroup and the Poincaré and logarithmic Sobolev
inequalities follow.

This file develops the algebra of `Γ₂` and `H` on the test algebra `A₀`, which is stable under
`Γ` and `L`:

* `Γ₂` is symmetric and bilinear;
* `H(f)` is symmetric, and a first-order operator in each argument: it satisfies the Leibniz rule
  `H(f)(gk, h) = g H(f)(k, h) + k H(f)(g, h)`;
* `H(f)` is a second-order operator in `f`: it satisfies the chain rule
  `H(ψ(f))(g, h) = ψ'(f) H(f)(g, h) + ψ''(f) Γ(f, g) Γ(f, h)`;
* the product rule `Γ₂(fg, h) = f Γ₂(g, h) + g Γ₂(f, h) + 2 H(h)(f, g)`;
* the chain rule
  `Γ₂(ψ(f), ψ(f)) = ψ'(f)² Γ₂(f, f) + ψ'(f) ψ''(f) Γ(f, Γ(f, f)) + ψ''(f)² Γ(f, f)²`;
* the integrated identity `∫ Γ₂(f, g) dμ = ∫ Lf Lg dμ`, from the invariance of `μ` and
  integration by parts;
* `CD(ρ, n)` is monotone in `ρ` and `n`, and its integrated form is
  `ρ ∫ Γ(f, f) dμ + (1 / n) ∫ (Lf)² dμ ≤ ∫ (Lf)² dμ`.

As `Γ` and `L` are total functions on `E → ℝ`, an identity such as
`Γ(fg, h) = f Γ(g, h) + g Γ(f, h)`, which holds almost everywhere, can be fed back into `Γ` or `L`
only because both depend just on the almost everywhere class of their arguments in `A₀`
(`TauCeti.DiffusionTriple.L_congr_ae`, `TauCeti.DiffusionTriple.Γ_congr_ae_right`).

## Main definitions

* `TauCeti.DiffusionTriple.Γ₂`: the iterated carré du champ.
* `TauCeti.DiffusionTriple.hessian`: the Hessian `H(f)(g, h)`.
* `TauCeti.DiffusionTriple.CD`: the curvature-dimension condition `CD(ρ, n)` on `A₀`.

## Main statements

* `TauCeti.DiffusionTriple.Γ₂_mul_left`, `TauCeti.DiffusionTriple.Γ₂_mul_right`: the product
  rule for `Γ₂`.
* `TauCeti.DiffusionTriple.hessian_mul_left`, `TauCeti.DiffusionTriple.hessian_mul_right`: the
  Leibniz rule for the Hessian.
* `TauCeti.DiffusionTriple.hessian_mul`, `TauCeti.DiffusionTriple.hessian_comp`: the Hessian of a
  product and of a smooth function of a test function.
* `TauCeti.DiffusionTriple.Γ₂_comp_left`, `TauCeti.DiffusionTriple.Γ₂_comp_self`: the chain rule
  for `Γ₂`.
* `TauCeti.DiffusionTriple.integral_Γ₂`: `∫ Γ₂(f, g) dμ = ∫ Lf Lg dμ`.
* `TauCeti.DiffusionTriple.CD.mono`: monotonicity of `CD(ρ, n)`.
* `TauCeti.DiffusionTriple.CD.mul_Γ_self_le_Γ₂`: `CD(ρ, n)` implies `ρ Γ(f, f) ≤ Γ₂(f, f)`.
* `TauCeti.DiffusionTriple.CD.integral_le`: the integrated curvature-dimension inequality.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definitions 3.3.12 and
  3.3.14, formulas (3.3.3), (3.3.4) and (3.3.8).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

namespace DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {f g h k : E → ℝ}

/-! ### The iterated carré du champ -/

/-- The iterated carré du champ `Γ₂(f, g) = ½ (L Γ(f, g) - Γ(f, Lg) - Γ(Lf, g))`
(Bakry–Gentil–Ledoux, Definition 3.3.12). Like `Γ` and `L`, it is meaningful for `f, g ∈ A₀`. -/
def Γ₂ (T : DiffusionTriple E) (f g : E → ℝ) : E → ℝ :=
  fun x ↦ (T.L (T.Γ f g) x - T.Γ f (T.L g) x - T.Γ (T.L f) g x) / 2

/-- The defining formula of `Γ₂`. -/
theorem Γ₂_apply (f g : E → ℝ) (x : E) :
    T.Γ₂ f g x = (T.L (T.Γ f g) x - T.Γ f (T.L g) x - T.Γ (T.L f) g x) / 2 := (rfl)

/-- `Γ₂` maps `A₀ × A₀` into `A₀`. -/
theorem Γ₂_mem (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.Γ₂ f g ∈ T.A₀ := by
  have e : T.Γ₂ f g = (2⁻¹ : ℝ) • (T.L (T.Γ f g) - T.Γ f (T.L g) - T.Γ (T.L f) g) := by
    ext x
    simp only [Γ₂_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e]
  exact SMulMemClass.smul_mem _ (sub_mem (sub_mem (T.L_mem _ (T.Γ_mem f hf g hg))
    (T.Γ_mem f hf _ (T.L_mem g hg))) (T.Γ_mem _ (T.L_mem f hf) g hg))

/-- `Γ₂` is symmetric on `A₀`. -/
theorem Γ₂_comm (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.Γ₂ f g =ᵐ[T.μ] T.Γ₂ g f := by
  filter_upwards [L_congr_ae (T.Γ_mem f hf g hg) (T.Γ_mem g hg f hf) (T.Γ_comm f hf g hg),
    T.Γ_comm f hf _ (T.L_mem g hg), T.Γ_comm _ (T.L_mem f hf) g hg] with x h₁ h₂ h₃
  simp only [Γ₂_apply, h₁, h₂, h₃]
  ring

/-- `Γ₂` is additive in its first argument. -/
theorem Γ₂_add_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ₂ (f + h) g =ᵐ[T.μ] T.Γ₂ f g + T.Γ₂ h g := by
  have hΓf := T.Γ_mem f hf g hg
  have hΓh := T.Γ_mem h hh g hg
  have hLf := T.L_mem f hf
  have hLh := T.L_mem h hh
  filter_upwards [L_congr_ae (T.Γ_mem _ (add_mem hf hh) g hg) (add_mem hΓf hΓh)
      (Γ_add_left hf hh hg), L_add hΓf hΓh, Γ_add_left hf hh (T.L_mem g hg),
    Γ_congr_ae_left (T.L_mem _ (add_mem hf hh)) (add_mem hLf hLh) hg (L_add hf hh),
    Γ_add_left hLf hLh hg] with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply] at h₂ h₃ h₅ ⊢
  simp only [Γ₂_apply, h₁, h₂, h₃, h₄, h₅]
  ring

/-- `Γ₂` is homogeneous in its first argument. -/
theorem Γ₂_smul_left (c : ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ₂ (c • f) g =ᵐ[T.μ] c • T.Γ₂ f g := by
  have hΓ := T.Γ_mem f hf g hg
  have hLf := T.L_mem f hf
  filter_upwards [L_congr_ae (T.Γ_mem _ (SMulMemClass.smul_mem c hf) g hg)
      (SMulMemClass.smul_mem c hΓ) (Γ_smul_left c hf hg), L_smul c hΓ,
    Γ_smul_left c hf (T.L_mem g hg),
    Γ_congr_ae_left (T.L_mem _ (SMulMemClass.smul_mem c hf)) (SMulMemClass.smul_mem c hLf) hg
      (L_smul c hf), Γ_smul_left c hLf hg] with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.smul_apply, smul_eq_mul] at h₂ h₃ h₅ ⊢
  simp only [Γ₂_apply, h₁, h₂, h₃, h₄, h₅]
  ring

/-- `Γ₂` is additive in its second argument. -/
theorem Γ₂_add_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ₂ g (f + h) =ᵐ[T.μ] T.Γ₂ g f + T.Γ₂ g h := by
  filter_upwards [Γ₂_comm hg (add_mem hf hh), Γ₂_add_left hf hh hg, Γ₂_comm hf hg,
    Γ₂_comm hh hg] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-- `Γ₂` is homogeneous in its second argument. -/
theorem Γ₂_smul_right (c : ℝ) (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) :
    T.Γ₂ g (c • f) =ᵐ[T.μ] c • T.Γ₂ g f := by
  filter_upwards [Γ₂_comm hg (SMulMemClass.smul_mem c hf), Γ₂_smul_left c hf hg,
    Γ₂_comm hf hg] with x h₁ h₂ h₃
  simp only [Pi.smul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃]

/-! ### The Hessian -/

/-- The Hessian `H(f)(g, h) = ½ (Γ(g, Γ(f, h)) + Γ(h, Γ(f, g)) - Γ(f, Γ(g, h)))`
(Bakry–Gentil–Ledoux, (3.3.3)–(3.3.4)). For `L = Δ` on `ℝᵈ`, where `Γ(f, g) = ∇f · ∇g`, it is
`∇²f(∇g, ∇h)`. -/
def hessian (T : DiffusionTriple E) (f g h : E → ℝ) : E → ℝ :=
  fun x ↦ (T.Γ g (T.Γ f h) x + T.Γ h (T.Γ f g) x - T.Γ f (T.Γ g h) x) / 2

/-- The defining formula of the Hessian. -/
theorem hessian_apply (f g h : E → ℝ) (x : E) :
    T.hessian f g h x = (T.Γ g (T.Γ f h) x + T.Γ h (T.Γ f g) x - T.Γ f (T.Γ g h) x) / 2 := (rfl)

/-- The Hessian of an element of `A₀` maps `A₀ × A₀` into `A₀`. -/
theorem hessian_mem (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.hessian f g h ∈ T.A₀ := by
  have e : T.hessian f g h =
      (2⁻¹ : ℝ) • (T.Γ g (T.Γ f h) + T.Γ h (T.Γ f g) - T.Γ f (T.Γ g h)) := by
    ext x
    simp only [hessian_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e]
  exact SMulMemClass.smul_mem _ (sub_mem (add_mem (T.Γ_mem g hg _ (T.Γ_mem f hf h hh))
    (T.Γ_mem h hh _ (T.Γ_mem f hf g hg))) (T.Γ_mem f hf _ (T.Γ_mem g hg h hh)))

/-- The Hessian is symmetric: `H(f)(g, h) = H(f)(h, g)`. -/
theorem hessian_comm (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.hessian f g h =ᵐ[T.μ] T.hessian f h g := by
  filter_upwards [Γ_congr_ae_right hf (T.Γ_mem g hg h hh) (T.Γ_mem h hh g hg)
    (T.Γ_comm g hg h hh)] with x hx
  simp only [hessian_apply, hx]
  ring

/-- The Leibniz rule for the Hessian, `H(h)(fg, k) = f H(h)(g, k) + g H(h)(f, k)`
(Bakry–Gentil–Ledoux, §3.3): the Hessian is a first-order operator in its first argument, and
by `hessian_comm` in its second. -/
theorem hessian_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (hk : k ∈ T.A₀) :
    T.hessian h (f * g) k =ᵐ[T.μ] f * T.hessian h g k + g * T.hessian h f k := by
  have hhf := T.Γ_mem h hh f hf
  have hhg := T.Γ_mem h hh g hg
  have hgk := T.Γ_mem g hg k hk
  have hfk := T.Γ_mem f hf k hk
  filter_upwards [Γ_mul_left hf hg (T.Γ_mem h hh k hk),
    -- `Γ(k, Γ(h, fg)) = f Γ(k, Γ(h, g)) + g Γ(k, Γ(h, f)) + Γ(h, g) Γ(k, f) + Γ(h, f) Γ(k, g)`
    Γ_congr_ae_right hk (T.Γ_mem h hh _ (mul_mem hf hg))
      (add_mem (mul_mem hf hhg) (mul_mem hg hhf)) (Γ_mul_right hh hf hg),
    Γ_add_right hk (mul_mem hf hhg) (mul_mem hg hhf), Γ_mul_right hk hf hhg,
    Γ_mul_right hk hg hhf,
    -- `Γ(h, Γ(fg, k)) = f Γ(h, Γ(g, k)) + g Γ(h, Γ(f, k)) + Γ(g, k) Γ(h, f) + Γ(f, k) Γ(h, g)`
    Γ_congr_ae_right hh (T.Γ_mem _ (mul_mem hf hg) k hk)
      (add_mem (mul_mem hf hgk) (mul_mem hg hfk)) (Γ_mul_left hf hg hk),
    Γ_add_right hh (mul_mem hf hgk) (mul_mem hg hfk), Γ_mul_right hh hf hgk,
    Γ_mul_right hh hg hfk, T.Γ_comm k hk f hf, T.Γ_comm k hk g hg]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  simp only [Pi.add_apply, Pi.mul_apply] at h₁ h₃ h₄ h₅ h₇ h₈ h₉ ⊢
  simp only [hessian_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]
  ring

/-- The Leibniz rule for the Hessian in its second argument,
`H(h)(k, fg) = f H(h)(k, g) + g H(h)(k, f)`. -/
theorem hessian_mul_right (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (hk : k ∈ T.A₀) :
    T.hessian h k (f * g) =ᵐ[T.μ] f * T.hessian h k g + g * T.hessian h k f := by
  filter_upwards [hessian_comm hh hk (mul_mem hf hg), hessian_mul_left hf hg hh hk,
    hessian_comm hh hg hk, hessian_comm hh hf hk] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-- On the diagonal in one argument, `H(f)(g, f) = ½ Γ(g, Γ(f, f))`. -/
theorem hessian_self_right (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.hessian f g f =ᵐ[T.μ] fun x ↦ T.Γ g (T.Γ f f) x / 2 := by
  filter_upwards [Γ_congr_ae_right hf (T.Γ_mem f hf g hg) (T.Γ_mem g hg f hf)
    (T.Γ_comm f hf g hg)] with x hx
  simp only [hessian_apply, hx]
  ring

/-- On the diagonal in one argument, `H(f)(f, g) = ½ Γ(g, Γ(f, f))`. -/
theorem hessian_self_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.hessian f f g =ᵐ[T.μ] fun x ↦ T.Γ g (T.Γ f f) x / 2 :=
  (hessian_comm hf hf hg).trans (hessian_self_right hf hg)

/-- The Hessian is a second-order operator in the function it is taken of:
`H(fg)(h, k) = f H(g)(h, k) + g H(f)(h, k) + Γ(f, h) Γ(g, k) + Γ(g, h) Γ(f, k)`. -/
theorem hessian_mul (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (hk : k ∈ T.A₀) :
    T.hessian (f * g) h k =ᵐ[T.μ] f * T.hessian g h k + g * T.hessian f h k +
      (T.Γ f h * T.Γ g k + T.Γ g h * T.Γ f k) := by
  -- `Γ(b, Γ(fg, a)) = f Γ(b, Γ(g, a)) + g Γ(b, Γ(f, a)) + Γ(g, a) Γ(f, b) + Γ(f, a) Γ(g, b)`
  have key {a b : E → ℝ} (ha : a ∈ T.A₀) (hb : b ∈ T.A₀) : ∀ᵐ x ∂T.μ,
      T.Γ b (T.Γ (f * g) a) x = f x * T.Γ b (T.Γ g a) x + g x * T.Γ b (T.Γ f a) x +
        T.Γ g a x * T.Γ f b x + T.Γ f a x * T.Γ g b x := by
    have hga := T.Γ_mem g hg a ha
    have hfa := T.Γ_mem f hf a ha
    filter_upwards [Γ_congr_ae_right hb (T.Γ_mem _ (mul_mem hf hg) a ha)
        (add_mem (mul_mem hf hga) (mul_mem hg hfa)) (Γ_mul_left hf hg ha),
      Γ_add_right hb (mul_mem hf hga) (mul_mem hg hfa), Γ_mul_right hb hf hga,
      Γ_mul_right hb hg hfa, T.Γ_comm b hb f hf, T.Γ_comm b hb g hg] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.add_apply, Pi.mul_apply] at h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, h₅, h₆]
    ring
  filter_upwards [key hk hh, key hh hk, Γ_mul_left hf hg (T.Γ_mem h hh k hk)] with x h₁ h₂ h₃
  simp only [Pi.add_apply, Pi.mul_apply] at h₃ ⊢
  simp only [hessian_apply, h₁, h₂, h₃]
  ring

/-- The chain rule for the Hessian:
`H(ψ(f))(g, h) = ψ'(f) H(f)(g, h) + ψ''(f) Γ(f, g) Γ(f, h)`. -/
theorem hessian_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0) (hf : f ∈ T.A₀)
    (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) : T.hessian (ψ ∘ f) g h =ᵐ[T.μ] fun x ↦
      deriv ψ (f x) * T.hessian f g h x + deriv (deriv ψ) (f x) * (T.Γ f g x * T.Γ f h x) := by
  have hψ' := (contDiff_infty_iff_deriv.1 hψ).2
  -- `Γ(b, Γ(ψ(f), a)) = ψ'(f) Γ(b, Γ(f, a)) + ψ''(f) Γ(f, a) Γ(f, b)`
  have key {a b : E → ℝ} (ha : a ∈ T.A₀) (hb : b ∈ T.A₀) : ∀ᵐ x ∂T.μ,
      T.Γ b (T.Γ (ψ ∘ f) a) x = deriv ψ (f x) * T.Γ b (T.Γ f a) x +
        deriv (deriv ψ) (f x) * T.Γ f a x * T.Γ f b x := by
    have hfa := T.Γ_mem f hf a ha
    filter_upwards [Γ_congr_ae_right hb (T.Γ_mem _ (comp_mem_of_contDiff hψ hψ0 hf) a ha)
        (comp_mul_mem_of_contDiff hψ' hf hfa) (Γ_comp_left hψ hψ0 hf ha),
      Γ_comp_mul_right hψ' hb hf hfa, T.Γ_comm b hb f hf] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  filter_upwards [key hh hg, key hg hh, Γ_comp_left hψ hψ0 hf (T.Γ_mem g hg h hh)]
    with x h₁ h₂ h₃
  simp only [hessian_apply, h₁, h₂, h₃]
  ring

/-! ### The product rule for `Γ₂` -/

/-- `L Γ(fg, h) = f L Γ(g, h) + g L Γ(f, h) + Γ(g, h) Lf + Γ(f, h) Lg + 2 Γ(f, Γ(g, h))
+ 2 Γ(g, Γ(f, h))`, by the Leibniz rule for `Γ` and the fundamental identity. -/
private theorem L_Γ_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    ∀ᵐ x ∂T.μ, T.L (T.Γ (f * g) h) x =
      f x * T.L (T.Γ g h) x + g x * T.L (T.Γ f h) x + T.Γ g h x * T.L f x +
        T.Γ f h x * T.L g x + 2 * T.Γ f (T.Γ g h) x + 2 * T.Γ g (T.Γ f h) x := by
  have hgh := T.Γ_mem g hg h hh
  have hfh := T.Γ_mem f hf h hh
  filter_upwards [L_congr_ae (T.Γ_mem _ (mul_mem hf hg) h hh)
      (add_mem (mul_mem hf hgh) (mul_mem hg hfh)) (Γ_mul_left hf hg hh),
    L_add (mul_mem hf hgh) (mul_mem hg hfh), L_mul hf hgh, L_mul hg hfh] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

/-- `Γ(L(fg), h) = f Γ(Lg, h) + g Γ(Lf, h) + Lg Γ(f, h) + Lf Γ(g, h) + 2 Γ(Γ(f, g), h)`, by the
fundamental identity and the Leibniz rule for `Γ`. -/
private theorem Γ_L_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    ∀ᵐ x ∂T.μ, T.Γ (T.L (f * g)) h x =
      f x * T.Γ (T.L g) h x + g x * T.Γ (T.L f) h x + T.L g x * T.Γ f h x +
        T.L f x * T.Γ g h x + 2 * T.Γ (T.Γ f g) h x := by
  have hLf := T.L_mem f hf
  have hLg := T.L_mem g hg
  have hfLg := mul_mem hf hLg
  have hgLf := mul_mem hg hLf
  have h2Γ := SMulMemClass.smul_mem (2 : ℝ) (T.Γ_mem f hf g hg)
  filter_upwards [Γ_congr_ae_left (T.L_mem _ (mul_mem hf hg))
      (add_mem (add_mem hfLg hgLf) h2Γ) hh (L_mul hf hg),
    Γ_add_left (add_mem hfLg hgLf) h2Γ hh, Γ_add_left hfLg hgLf hh,
    Γ_smul_left 2 (T.Γ_mem f hf g hg) hh, Γ_mul_left hf hLg hh, Γ_mul_left hg hLf hh]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- The product rule `Γ₂(fg, h) = f Γ₂(g, h) + g Γ₂(f, h) + 2 H(h)(f, g)`
(Bakry–Gentil–Ledoux, (3.3.3)–(3.3.4)). -/
theorem Γ₂_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ₂ (f * g) h =ᵐ[T.μ] f * T.Γ₂ g h + g * T.Γ₂ f h + (2 : ℝ) • T.hessian h f g := by
  filter_upwards [L_Γ_mul_left hf hg hh, Γ_L_mul_left hf hg hh,
    Γ_mul_left hf hg (T.L_mem h hh),
    Γ_congr_ae_right hf (T.Γ_mem g hg h hh) (T.Γ_mem h hh g hg) (T.Γ_comm g hg h hh),
    Γ_congr_ae_right hg (T.Γ_mem f hf h hh) (T.Γ_mem h hh f hf) (T.Γ_comm f hf h hh),
    T.Γ_comm _ (T.Γ_mem f hf g hg) h hh] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, Pi.mul_apply] at h₃
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Γ₂_apply, hessian_apply,
    h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- The product rule in the second argument, `Γ₂(h, fg) = f Γ₂(h, g) + g Γ₂(h, f) + 2 H(h)(f, g)`.
-/
theorem Γ₂_mul_right (hh : h ∈ T.A₀) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ₂ h (f * g) =ᵐ[T.μ] f * T.Γ₂ h g + g * T.Γ₂ h f + (2 : ℝ) • T.hessian h f g := by
  filter_upwards [Γ₂_comm hh (mul_mem hf hg), Γ₂_mul_left hf hg hh, Γ₂_comm hg hh,
    Γ₂_comm hf hh] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-! ### The chain rule for `Γ₂` -/

/-- The chain rule in the first argument, `Γ₂(ψ(f), g) = ψ'(f) Γ₂(f, g) + ψ''(f) H(g)(f, f)`. -/
theorem Γ₂_comp_left {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0) (hf : f ∈ T.A₀)
    (hg : g ∈ T.A₀) : T.Γ₂ (ψ ∘ f) g =ᵐ[T.μ] fun x ↦
      deriv ψ (f x) * T.Γ₂ f g x + deriv (deriv ψ) (f x) * T.hessian g f f x := by
  have hψ' := (contDiff_infty_iff_deriv.1 hψ).2
  have hψ'' := (contDiff_infty_iff_deriv.1 hψ').2
  have hψf := comp_mem_of_contDiff hψ hψ0 hf
  have hfg := T.Γ_mem f hf g hg
  have hff := T.Γ_mem f hf f hf
  have hLf := T.L_mem f hf
  have h₁Lf := comp_mul_mem_of_contDiff hψ' hf hLf
  have h₂ff := comp_mul_mem_of_contDiff hψ'' hf hff
  filter_upwards [
    -- `L Γ(ψ(f), g) = L (ψ'(f) Γ(f, g))`
    L_congr_ae (T.Γ_mem _ hψf g hg) (comp_mul_mem_of_contDiff hψ' hf hfg)
      (Γ_comp_left hψ hψ0 hf hg),
    L_comp_mul hψ' hf hfg, Γ_comp_left hψ hψ0 hf (T.L_mem g hg),
    -- `Γ(L ψ(f), g) = Γ(ψ'(f) Lf + ψ''(f) Γ(f, f), g)`
    Γ_congr_ae_left (T.L_mem _ hψf) (add_mem h₁Lf h₂ff) hg (L_comp_of_contDiff hψ hψ0 hf),
    Γ_add_left h₁Lf h₂ff hg, Γ_comp_mul_left hψ' hf hLf hg, Γ_comp_mul_left hψ'' hf hff hg,
    Γ_congr_ae_right hf hfg (T.Γ_mem g hg f hf) (T.Γ_comm f hf g hg), T.Γ_comm _ hff g hg]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  simp only [Pi.add_apply] at h₅
  simp only [Γ₂_apply, hessian_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  ring

/-- The chain rule in the second argument, `Γ₂(g, ψ(f)) = ψ'(f) Γ₂(g, f) + ψ''(f) H(g)(f, f)`. -/
theorem Γ₂_comp_right {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0) (hg : g ∈ T.A₀)
    (hf : f ∈ T.A₀) : T.Γ₂ g (ψ ∘ f) =ᵐ[T.μ] fun x ↦
      deriv ψ (f x) * T.Γ₂ g f x + deriv (deriv ψ) (f x) * T.hessian g f f x := by
  filter_upwards [Γ₂_comm hg (comp_mem_of_contDiff hψ hψ0 hf), Γ₂_comp_left hψ hψ0 hf hg,
    Γ₂_comm hf hg] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The chain rule for `Γ₂` on the diagonal,
`Γ₂(ψ(f), ψ(f)) = ψ'(f)² Γ₂(f, f) + ψ'(f) ψ''(f) Γ(f, Γ(f, f)) + ψ''(f)² Γ(f, f)²`. -/
theorem Γ₂_comp_self {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0) (hf : f ∈ T.A₀) :
    T.Γ₂ (ψ ∘ f) (ψ ∘ f) =ᵐ[T.μ] fun x ↦
      deriv ψ (f x) ^ 2 * T.Γ₂ f f x +
        deriv ψ (f x) * deriv (deriv ψ) (f x) * T.Γ f (T.Γ f f) x +
          deriv (deriv ψ) (f x) ^ 2 * T.Γ f f x ^ 2 := by
  filter_upwards [Γ₂_comp_left hψ hψ0 hf (comp_mem_of_contDiff hψ hψ0 hf),
    Γ₂_comp_right hψ hψ0 hf hf, hessian_comp hψ hψ0 hf hf hf, hessian_self_right hf hf]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

/-! ### The integrated identity -/

/-- The integrated identity `∫ Γ₂(f, g) dμ = ∫ Lf Lg dμ` (Bakry–Gentil–Ledoux, (3.3.8)): the
term `L Γ(f, g)` integrates to zero by invariance of `μ`, and the other two terms by integration
by parts. -/
theorem integral_Γ₂ (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∫ x, T.Γ₂ f g x ∂T.μ = ∫ x, T.L f x * T.L g x ∂T.μ := by
  have hLf := T.L_mem f hf
  have hLg := T.L_mem g hg
  simp only [Γ₂_apply]
  have h₁ := integrable_of_mem (T.L_mem _ (T.Γ_mem f hf g hg))
  have h₂ := integrable_of_mem (T.Γ_mem f hf _ hLg)
  rw [integral_div, integral_sub (f := fun x ↦ T.L (T.Γ f g) x - T.Γ f (T.L g) x) (h₁.sub h₂)
      (integrable_of_mem (T.Γ_mem _ hLf g hg)),
    integral_sub h₁ h₂,
    T.integral_L _ (T.Γ_mem f hf g hg), integral_Γ hLf hg]
  have e := T.integral_mul_L f hf _ hLg
  simp only [mul_comm (T.L g _)] at e
  linarith

/-! ### The curvature-dimension condition -/

/-- The curvature-dimension condition `CD(ρ, n)` on the test algebra
(Bakry–Gentil–Ledoux, Definition 3.3.14): for every `f ∈ A₀`,
`Γ₂(f, f) ≥ ρ Γ(f, f) + (Lf)² / n` almost everywhere. The dimension `n` ranges over `[1, ∞]`,
and the term `(Lf)² / n` is `(n⁻¹).toReal * (Lf)²`, which vanishes for `n = ∞`. -/
structure CD (T : DiffusionTriple E) (ρ : ℝ) (n : ℝ≥0∞) : Prop where
  /-- The dimension is at least `1`. -/
  one_le : 1 ≤ n
  /-- The curvature-dimension inequality `ρ Γ(f, f) + (Lf)² / n ≤ Γ₂(f, f)`. -/
  ae_le_Γ₂ : ∀ f ∈ T.A₀,
    (fun x ↦ ρ * T.Γ f f x + (n⁻¹).toReal * T.L f x ^ 2) ≤ᵐ[T.μ] T.Γ₂ f f

variable {ρ ρ' : ℝ} {n n' : ℝ≥0∞}

/-- `CD(ρ, n)` implies `CD(ρ', n')` for `ρ' ≤ ρ` and `n ≤ n'`. -/
theorem CD.mono (h : T.CD ρ n) (hρ : ρ' ≤ ρ) (hn : n ≤ n') : T.CD ρ' n' where
  one_le := h.one_le.trans hn
  ae_le_Γ₂ f hf := by
    have hinv : (n'⁻¹).toReal ≤ (n⁻¹).toReal :=
      ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le h.one_le).ne')
        (ENNReal.inv_le_inv.2 hn)
    filter_upwards [h.ae_le_Γ₂ f hf, T.Γ_self_nonneg f hf] with x h₁ h₂
    have := mul_le_mul_of_nonneg_right hinv (sq_nonneg (T.L f x))
    rw [Pi.zero_apply] at h₂
    have := mul_le_mul_of_nonneg_right hρ h₂
    linarith

/-- Under `CD(ρ, n)`, `ρ Γ(f, f) ≤ Γ₂(f, f)` almost everywhere: the dimension term is dropped. -/
theorem CD.mul_Γ_self_le_Γ₂ (h : T.CD ρ n) (hf : f ∈ T.A₀) :
    (fun x ↦ ρ * T.Γ f f x) ≤ᵐ[T.μ] T.Γ₂ f f := by
  filter_upwards [h.ae_le_Γ₂ f hf] with x hx
  have := mul_nonneg (ENNReal.toReal_nonneg (a := n⁻¹)) (sq_nonneg (T.L f x))
  linarith

/-- The integrated curvature-dimension inequality: under `CD(ρ, n)`,
`ρ ∫ Γ(f, f) dμ + (1 / n) ∫ (Lf)² dμ ≤ ∫ (Lf)² dμ` for `f ∈ A₀`. -/
theorem CD.integral_le (h : T.CD ρ n) (hf : f ∈ T.A₀) :
    ρ * ∫ x, T.Γ f f x ∂T.μ + (n⁻¹).toReal * ∫ x, T.L f x ^ 2 ∂T.μ ≤
      ∫ x, T.L f x ^ 2 ∂T.μ := by
  have hLf := T.L_mem f hf
  have hsq : Integrable (fun x ↦ T.L f x ^ 2) T.μ := by
    simpa only [sq] using integrable_mul_of_mem hLf hLf
  have hΓ := integrable_of_mem (T.Γ_mem f hf f hf)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hΓ.const_mul ρ)
    (hsq.const_mul _)]
  calc ∫ x, ρ * T.Γ f f x + (n⁻¹).toReal * T.L f x ^ 2 ∂T.μ
      ≤ ∫ x, T.Γ₂ f f x ∂T.μ :=
        integral_mono_ae ((hΓ.const_mul ρ).add (hsq.const_mul _))
          (integrable_of_mem (Γ₂_mem hf hf)) (h.ae_le_Γ₂ f hf)
    _ = ∫ x, T.L f x ^ 2 ∂T.μ := by simp only [integral_Γ₂ hf hf, sq]

end DiffusionTriple

end TauCeti
