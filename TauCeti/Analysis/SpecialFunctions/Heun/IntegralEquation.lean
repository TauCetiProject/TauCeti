/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Heun.Function
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Heun.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Integral equations for Heun's equation

With `ε = α + β + 1 - γ - δ`, Heun's equation with accessory parameter `q` is the eigenvalue
equation `D w = q w` of the operator (DLMF 31.10.4)

`D_z w = z (z - 1) (z - a) w'' + (γ (z - 1) (z - a) + δ z (z - a) + ε z (z - 1)) w' + αβ z w`.

A *kernel* is a function `K(z, t)` of two complex variables with `D_z K = D_t K` (DLMF 31.10.3),
each operator acting on its own variable. If `w` solves Heun's equation near a real segment
`[x₀, x₁]`, then the transform

`W(z) = ∫_{x₀}^{x₁} ρ(x) w(x) K(z, x) dx`, with
`ρ(x) = x ^ (γ - 1) (1 - x) ^ (δ - 1) (a - x) ^ (ε - 1)`,

solves Heun's equation with the same parameters as soon as the boundary terms of the Lagrange
identity cancel: `D_z W = ∫ ρ w D_x K = ∫ ρ K D_x w + [p (w ∂_x K - K w')] = q W`, where
`p(x) = x ^ γ (1 - x) ^ δ (a - x) ^ ε` (DLMF 31.10.1–31.10.6). On the segment `[0, 1]` itself, for
`Re γ > 0` and `Re δ > 0`, the factor `p` vanishes at both ends, so no condition on the boundary
terms is needed when `w` and the kernel are analytic up to `0` and `1`. For a Heun function `w`
relative to `{0, 1}` and a kernel analytic in `z` near `0`, the transform is again analytic at `0`,
hence a multiple of the local solution there: this is an integral equation `κ w = ∫ ρ w K`.

The powers are principal (`Complex.cpow`) and are evaluated at real points; for `a ∉ [0, 1]` the
factor `(a - x) ^ (ε - 1)` is smooth in the real variable `x` even where `a - x` lies on the branch
cut.

## Main results

* `TauCeti.heun_integral_equation`: the transform over a segment avoiding the singular points `0`,
  `1`, `a` solves Heun's equation if the bracket `p (w ∂_x K - K w')` takes equal values at its
  two ends.
* `TauCeti.heun_integral_equation_Icc`: for `Re γ > 0` and `Re δ > 0`, the transform over `[0, 1]`
  of a solution analytic on `[0, 1]` solves Heun's equation.
* `TauCeti.IsHeunEigenvalue01.intervalIntegral_eventuallyEq_mul_heunLocal`: for a Heun function
  relative to `{0, 1}` and a kernel analytic near `{0} × [0, 1]`, the transform is a multiple of
  the local solution `Hl` near `0`, an integral equation `κ Hl = ∫₀¹ ρ Hl K`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §6.2, (6.2.1)–(6.2.7), pp. 66–67.
* *NIST Digital Library of Mathematical Functions*, §31.10, equations 31.10.1–31.10.6.
-/

public section

open Complex Filter Metric MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

variable {a q α β γ δ : ℂ} {x₀ x₁ : ℝ} {U : Set ℂ} {w : ℂ → ℂ} {K : ℂ → ℂ → ℂ}

/-- Heun's operator `D_t f` applied to a function analytic at a real point `x`, as a function of
the real variable `t`, is continuous at `x`. -/
private theorem continuousAt_heunOperator_ofReal {f : ℂ → ℂ} {x : ℝ} (hf : AnalyticAt ℂ f x) :
    ContinuousAt (fun t : ℝ ↦ (t : ℂ) * (t - 1) * (t - a) * deriv (deriv f) t +
      (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) * deriv f t +
      α * β * t * f t) x := by
  have h : AnalyticAt ℂ (fun t : ℂ ↦ t * (t - 1) * (t - a) * deriv (deriv f) t +
      (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) * deriv f t +
      α * β * t * f t) x := by
    fun_prop
  exact h.continuousAt.comp continuous_ofReal.continuousAt

/-- **The transform as a solution, given the integral identity.** Let `K` be jointly analytic on
`U × [x₀, x₁]` and `φ` integrable on the segment. If the integral of `φ (D_z K(·, x))(z)` is `q`
times that of `φ K(z, ·)` at every `z ∈ U`, then `z ↦ ∫ φ(x) K(z, x) dx` solves Heun's equation on
`U`. -/
private theorem isHeunSolutionOn_intervalIntegral_mul (hU : IsOpen U) (hUs : U ⊆ {0, 1, a}ᶜ)
    (hK : ∀ z ∈ U, ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ (fun p : ℂ × ℂ ↦ K p.1 p.2) (z, x))
    {φ : ℝ → ℂ} (hφ : IntervalIntegrable φ volume x₀ x₁)
    (hint : ∀ z ∈ U, ∫ x in x₀..x₁, φ x * (z * (z - 1) * (z - a) * deriv (deriv (K · x)) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) *
          deriv (K · x) z + α * β * z * K z x) = q * ∫ x in x₀..x₁, φ x * K z x) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ ∫ x in x₀..x₁, φ x * K z x) U := by
  have hF₁ : ∀ z ∈ U, ∀ x ∈ [[x₀, x₁]],
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ deriv (K · p.2) p.1) (z, x) :=
    fun z hz x hx ↦ (hK z hz x hx).deriv_fst
  -- The first two derivatives of the transform are the transforms of the derivatives of `K`.
  have h1 : ∀ z ∈ U, HasDerivAt (fun z ↦ ∫ x in x₀..x₁, φ x * K z x)
      (∫ x in x₀..x₁, φ x * deriv (K · x) z) z := fun z hz ↦ by
    simpa only [smul_eq_mul] using hasDerivAt_intervalIntegral_smul_of_analyticAt (hK z hz) hφ
  have h2 : ∀ z ∈ U, HasDerivAt (fun z ↦ ∫ x in x₀..x₁, φ x * deriv (K · x) z)
      (∫ x in x₀..x₁, φ x * deriv (deriv (K · x)) z) z := fun z hz ↦ by
    simpa only [smul_eq_mul] using hasDerivAt_intervalIntegral_smul_of_analyticAt (hF₁ z hz) hφ
  have hint' {G : ℂ × ℂ → ℂ} {z : ℂ} (hG : ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ G (z, x)) :
      IntervalIntegrable (fun x ↦ φ x * G (z, x)) volume x₀ x₁ :=
    hφ.mul_continuousOn fun x hx ↦ ((hG x hx).continuousAt.comp_of_eq
      (continuous_const.prodMk continuous_ofReal).continuousAt rfl).continuousWithinAt
  refine (isHeunSolutionOn_iff_eq_mul hUs).2
    ⟨fun z hz ↦ (h1 z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  have hd : deriv (fun z ↦ ∫ x in x₀..x₁, φ x * K z x) =ᶠ[𝓝 z]
      fun z ↦ ∫ x in x₀..x₁, φ x * deriv (K · x) z :=
    eventually_of_mem (hU.mem_nhds hz) fun z hz ↦ (h1 z hz).deriv
  have i₀ : IntervalIntegrable (fun x ↦ φ x * K z x) volume x₀ x₁ := hint' (hK z hz)
  have i₁ : IntervalIntegrable (fun x ↦ φ x * deriv (K · x) z) volume x₀ x₁ := hint' (hF₁ z hz)
  have i₂ : IntervalIntegrable (fun x ↦ φ x * deriv (deriv (K · x)) z) volume x₀ x₁ :=
    hint' fun x hx ↦ (hF₁ z hz x hx).deriv_fst
  rw [hd.deriv_eq, (h2 z hz).deriv, (h1 z hz).deriv, ← hint z hz,
    intervalIntegral.integral_congr fun x _ ↦ (by ring :
      φ x * (z * (z - 1) * (z - a) * deriv (deriv (K · x)) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) *
          deriv (K · x) z + α * β * z * K z x) =
      z * (z - 1) * (z - a) * (φ x * deriv (deriv (K · x)) z) +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) *
          (φ x * deriv (K · x) z) + α * β * z * (φ x * K z x)),
    intervalIntegral.integral_add ((i₂.const_mul _).add (i₁.const_mul _)) (i₀.const_mul _),
    intervalIntegral.integral_add (i₂.const_mul _) (i₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- **The Lagrange identity for the bracket of a kernel.** At a real point `x` off `0`, `1`, `a`
where `K(z, ·)` and a solution `w` of Heun's equation are analytic, the bracket
`p (w ∂_x K - K w')` has derivative `ρ w D_x K(z, ·) - q ρ w K(z, ·)`. -/
private theorem hasDerivAt_heunBracket {z : ℂ} {x : ℝ} (hx : (x : ℂ) ∈ ({0, 1, a}ᶜ : Set ℂ))
    (hKx : AnalyticAt ℂ (K z) x) (hwx : AnalyticAt ℂ w x)
    (hw : x * (x - 1) * (x - a) * deriv (deriv w) x +
      (γ * (x - 1) * (x - a) + δ * x * (x - a) + heunEps α β γ δ * x * (x - 1)) * deriv w x +
      α * β * x * w x = q * w x) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ γ * (1 - t) ^ δ * (a - t) ^ heunEps α β γ δ *
        (w t * deriv (K z) t - deriv w t * K z t))
      ((x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) * w x *
          (x * (x - 1) * (x - a) * deriv (deriv (K z)) x +
            (γ * (x - 1) * (x - a) + δ * x * (x - a) + heunEps α β γ δ * x * (x - 1)) *
              deriv (K z) x + α * β * x * K z x) -
        q * ((x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) * w x *
          K z x)) x := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨h0, h1, ha⟩ := hx
  refine (hasDerivAt_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian
    (f := fun t : ℝ ↦ K z t) (g := fun t : ℝ ↦ w t) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (Ne.symm ha) hKx.differentiableAt.hasDerivAt.comp_ofReal
    hKx.deriv.differentiableAt.hasDerivAt.comp_ofReal hwx.differentiableAt.hasDerivAt.comp_ofReal
    hwx.deriv.differentiableAt.hasDerivAt.comp_ofReal).congr_deriv ?_
  rw [hw]
  ring

/-- **Integral equations for Heun's equation on a segment** (DLMF 31.10.1–31.10.6). Let `w` solve
Heun's equation, with accessory parameter `q`, at the points of a real segment `[x₀, x₁]` avoiding
`0`, `1` and `a`, analytic there, and let `K` be a kernel, jointly analytic on `U × [x₀, x₁]` for an
open set `U` avoiding `0`, `1` and `a`, with `D_z K = D_x K` there. If for every `z ∈ U` the
bracket `x ^ γ (1 - x) ^ δ (a - x) ^ ε (w(x) ∂_x K(z, x) - w'(x) K(z, x))` takes equal values at
`x₀` and `x₁`, then
`W(z) = ∫_{x₀}^{x₁} x ^ (γ - 1) (1 - x) ^ (δ - 1) (a - x) ^ (ε - 1) w(x) K(z, x) dx` solves
Heun's equation, with the same parameters, on `U`. -/
theorem heun_integral_equation (hU : IsOpen U) (hUs : U ⊆ {0, 1, a}ᶜ)
    (hseg : ofReal '' [[x₀, x₁]] ⊆ {0, 1, a}ᶜ) (hwa : ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ w x)
    (hw : IsHeunSolutionOn a q α β γ δ w (ofReal '' [[x₀, x₁]]))
    (hK : ∀ z ∈ U, ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ (fun p : ℂ × ℂ ↦ K p.1 p.2) (z, x))
    (hKD : ∀ z ∈ U, ∀ x ∈ [[x₀, x₁]],
      z * (z - 1) * (z - a) * deriv (deriv (K · x)) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) *
          deriv (K · x) z + α * β * z * K z x =
      x * (x - 1) * (x - a) * deriv (deriv (K z)) x +
        (γ * (x - 1) * (x - a) + δ * x * (x - a) + heunEps α β γ δ * x * (x - 1)) *
          deriv (K z) x + α * β * x * K z x)
    (hbr : ∀ z ∈ U, (x₀ : ℂ) ^ γ * (1 - x₀) ^ δ * (a - x₀) ^ heunEps α β γ δ *
        (w x₀ * deriv (K z) x₀ - deriv w x₀ * K z x₀) =
      (x₁ : ℂ) ^ γ * (1 - x₁) ^ δ * (a - x₁) ^ heunEps α β γ δ *
        (w x₁ * deriv (K z) x₁ - deriv w x₁ * K z x₁)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ ∫ x in x₀..x₁,
      (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) * w x * K z x) U := by
  rw [isHeunSolutionOn_iff_eq_mul hseg] at hw
  have hseg' {x : ℝ} (hx : x ∈ [[x₀, x₁]]) := hseg (mem_image_of_mem _ hx)
  have hcont {f : ℂ → ℂ} (hf : ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ f x) :
      ContinuousOn (fun x : ℝ ↦ f x) [[x₀, x₁]] := fun x hx ↦
    ((hf x hx).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  -- The weight `ρ` is continuous on the segment, which avoids `0`, `1` and `a`.
  have hρ : ContinuousOn (fun x : ℝ ↦
      (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1)) [[x₀, x₁]] :=
    fun x hx' ↦ by
      have h := hseg' hx'
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h
      exact (((continuousAt_ofReal_cpow_const x _ (Or.inr (by exact_mod_cast h.1))).mul
        (continuousAt_const_sub_ofReal_cpow_const (Ne.symm h.2.1) _)).mul
        (continuousAt_const_sub_ofReal_cpow_const (Ne.symm h.2.2) _)).continuousWithinAt
  have hφ := (hρ.mul (hcont hwa)).intervalIntegrable (μ := volume)
  refine isHeunSolutionOn_intervalIntegral_mul hU hUs hK hφ fun z hz ↦ ?_
  have hKz : ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ (K z) x := fun x hx ↦ (hK z hz x hx).curry_right
  -- Integrating the Lagrange identity, the boundary terms cancel.
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_heunBracket (hseg' hx) (hKz x hx) (hwa x hx)
      (hw.2 x (mem_image_of_mem _ hx)))
    (((hρ.mul (hcont hwa)).mul fun x hx ↦
      (continuousAt_heunOperator_ofReal (hKz x hx)).continuousWithinAt).sub
      (((hρ.mul (hcont hwa)).mul (hcont hKz)).const_smul q)).intervalIntegrable
  rw [hbr z hz, sub_self, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    sub_eq_zero] at hint
  · rw [intervalIntegral.integral_congr (fun x hx ↦ by rw [hKD z hz x hx])]
    exact hint
  · exact ((hρ.mul (hcont hwa)).mul fun x hx ↦
      (continuousAt_heunOperator_ofReal (hKz x hx)).continuousWithinAt).intervalIntegrable
  · exact (((hρ.mul (hcont hwa)).mul (hcont hKz)).const_smul q).intervalIntegrable

/-- For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)` times a function continuous on `[0, 1]` is
integrable on `[0, 1]`: its singular part is that of the Beta integral. -/
private theorem intervalIntegrable_heunWeight_mul (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      (a - t) ^ (heunEps α β γ δ - 1) * g t) volume 0 1 := by
  simpa only [mul_assoc] using (betaIntegral_convergent hγ hδ).mul_continuousOn
    (g := fun t : ℝ ↦ (a - t) ^ (heunEps α β γ δ - 1) * g t) (by
      rw [uIcc_of_le zero_le_one]
      exact ContinuousOn.mul (f := fun t : ℝ ↦ (a - t) ^ (heunEps α β γ δ - 1))
        (fun t ht ↦ (continuousAt_const_sub_ofReal_cpow_const (ha t ht) _).continuousWithinAt) hg)

/-- **Integral equations for Heun's equation on `[0, 1]`** (DLMF 31.10.1–31.10.6). Let
`Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`. Let `w` be analytic on `[0, 1]` and solve Heun's equation,
with accessory parameter `q`, on `(0, 1)`, and let `K` be a kernel, jointly analytic on
`U × [0, 1]` for an open set `U` avoiding `0`, `1` and `a`, with `D_z K = D_t K` on `U × (0, 1)`.
Then `W(z) = ∫₀¹ t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1) w(t) K(z, t) dt` solves Heun's
equation, with the same parameters, on `U`. The bracket of the Lagrange identity vanishes at both
ends of `[0, 1]`, so no boundary condition is needed. -/
theorem heun_integral_equation_Icc (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) (hU : IsOpen U) (hUs : U ⊆ {0, 1, a}ᶜ)
    (hwa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ w t)
    (hw : IsHeunSolutionOn a q α β γ δ w (ofReal '' Ioo 0 1))
    (hK : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ K p.1 p.2) (z, t))
    (hKD : ∀ z ∈ U, ∀ t ∈ Ioo (0 : ℝ) 1,
      z * (z - 1) * (z - a) * deriv (deriv (K · t)) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) *
          deriv (K · t) z + α * β * z * K z t =
      t * (t - 1) * (t - a) * deriv (deriv (K z)) t +
        (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) *
          deriv (K z) t + α * β * t * K z t) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) * w t * K z t) U := by
  have hIoo : ofReal '' Ioo 0 1 ⊆ ({0, 1, a}ᶜ : Set ℂ) := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨by exact_mod_cast ht.1.ne', by exact_mod_cast ht.2.ne,
      (ha t (Ioo_subset_Icc_self ht)).symm⟩
  rw [isHeunSolutionOn_iff_eq_mul hIoo] at hw
  have hcont {f : ℂ → ℂ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) :
      ContinuousOn (fun t : ℝ ↦ f t) (Icc 0 1) := fun t ht ↦
    ((hf t ht).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have hφ := intervalIntegrable_heunWeight_mul (α := α) (β := β) hγ hδ ha (hcont hwa)
  refine isHeunSolutionOn_intervalIntegral_mul hU hUs
    (fun z hz t ht ↦ hK z hz t (by rwa [uIcc_of_le zero_le_one] at ht)) hφ fun z hz ↦ ?_
  have hKz : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (K z) t := fun t ht ↦ (hK z hz t ht).curry_right
  have hDK : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * (t - 1) * (t - a) * deriv (deriv (K z)) t +
      (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) *
        deriv (K z) t + α * β * t * K z t) (Icc 0 1) := fun t ht ↦
    (continuousAt_heunOperator_ofReal (hKz t ht)).continuousWithinAt
  have i₁ := hφ.mul_continuousOn (by rwa [uIcc_of_le zero_le_one])
  have i₀ := (hφ.mul_continuousOn (g := fun t : ℝ ↦ K z t)
    (by rw [uIcc_of_le zero_le_one]; exact hcont hKz)).const_mul q
  -- The bracket of the Lagrange identity is continuous on `[0, 1]` and vanishes at both ends.
  have hP : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ γ * (1 - t) ^ δ * (a - t) ^ heunEps α β γ δ *
      (w t * deriv (K z) t - deriv w t * K z t)) (Icc 0 1) :=
    (continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow hγ hδ ha _).mul
      (((hcont hwa).mul (hcont fun t ht ↦ (hKz t ht).deriv)).sub
        ((hcont fun t ht ↦ (hwa t ht).deriv).mul (hcont hKz)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hP
    (fun t ht ↦ hasDerivAt_heunBracket (hIoo (mem_image_of_mem _ ht))
      (hKz t (Ioo_subset_Icc_self ht)) (hwa t (Ioo_subset_Icc_self ht))
      (hw.2 t (mem_image_of_mem _ ht))) (i₁.sub i₀)
  simp only [ofReal_zero, ofReal_one, sub_zero, sub_self, zero_cpow (ne_zero_of_re_pos hγ),
    zero_cpow (ne_zero_of_re_pos hδ), zero_mul, mul_zero] at hint
  rw [intervalIntegral.integral_sub i₁ i₀, intervalIntegral.integral_const_mul,
    sub_eq_zero] at hint
  rw [intervalIntegral.integral_congr_ae ?_]
  · exact hint
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [hKD z hz t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]

/-- **Integral equations for Heun functions** (DLMF 31.10). Let `1 < ‖a‖`, `Re γ > 0`, `Re δ > 0`,
and let `q` be an eigenvalue relative to `{0, 1}`, so that `Hl(a, q; α, β, γ, δ; ·)` is a Heun
function. Let `K` be a kernel, jointly analytic on `U × [0, 1]` for a neighbourhood `U` of `0`,
with `D_z K = D_t K` on `U × (0, 1)`. Then the transform
`W(z) = ∫₀¹ t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1) Hl(a, q; α, β, γ, δ; t) K(z, t) dt`
is `W(0) Hl` near `0`: the Heun function satisfies the integral equation `κ Hl = ∫₀¹ ρ Hl K` with
`κ = W(0)`, which may be `0`. -/
theorem IsHeunEigenvalue01.intervalIntegral_eventuallyEq_mul_heunLocal
    (hq : IsHeunEigenvalue01 a α β γ δ q) (ha : 1 < ‖a‖) (hγ : 0 < γ.re) (hδ : 0 < δ.re)
    (hU : U ∈ 𝓝 (0 : ℂ))
    (hK : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ K p.1 p.2) (z, t))
    (hKD : ∀ z ∈ U, ∀ t ∈ Ioo (0 : ℝ) 1,
      z * (z - 1) * (z - a) * deriv (deriv (K · t)) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) *
          deriv (K · t) z + α * β * z * K z t =
      t * (t - 1) * (t - a) * deriv (deriv (K z)) t +
        (γ * (t - 1) * (t - a) + δ * t * (t - a) + heunEps α β γ δ * t * (t - 1)) *
          deriv (K z) t + α * β * t * K z t) :
    (fun z ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * K z t) =ᶠ[𝓝 0]
      fun z ↦ (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * K 0 t) *
          heunLocal a q α β γ δ z := by
  have hγ' (n : ℕ) : γ ≠ -n := fun h ↦ by
    simp only [h, neg_re, natCast_re, Left.neg_pos_iff] at hγ
    exact hγ.not_ge n.cast_nonneg
  have ha₀ : a ≠ 0 := norm_pos_iff.mp (one_pos.trans ha)
  obtain ⟨f, hfa, hfe, hf⟩ := hq.exists_isHeunSolutionOn hγ'
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) ∈ ball 0 ‖a‖ := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1]
    exact ht.2.trans_lt ha
  -- Off the measure-zero point `1`, the local solution agrees with its continuation `f`.
  have hWf : (fun z ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * K z t) =
      fun z ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α β γ δ - 1) * f t * K z t := by
    refine funext fun z ↦ intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have hball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]
      exact lt_of_le_of_ne ht.2 ht1
    rw [hfe hball]
  -- The transform solves Heun's equation on a punctured neighbourhood of `0`.
  have hS : interior U \ {1, a} ∈ 𝓝 (0 : ℂ) :=
    inter_mem (interior_mem_nhds.mpr hU) ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds
      (by simp [ha₀.symm]))
  have hV : IsOpen (interior U \ {0, 1, a}) := isOpen_interior.sdiff (Set.toFinite _).isClosed
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t := fun t ht hat ↦ by simpa [← hat] using hmem ht
  have hsol := heun_integral_equation_Icc hγ hδ hat hV (sdiff_subset_compl _ _)
    (fun t ht ↦ hfa t (hmem ht))
    (hf.mono fun _ ⟨t, ht, hzt⟩ ↦
      hzt ▸ ⟨hmem (Ioo_subset_Icc_self ht), by simp [ht.1.ne', ht.2.ne]⟩)
    (fun z hz ↦ hK z (interior_subset hz.1)) fun z hz ↦ hKD z (interior_subset hz.1)
  -- The transform is complex differentiable on `interior U`, hence analytic at `0`.
  have hφ := intervalIntegrable_heunWeight_mul (α := α) (β := β) (g := fun t : ℝ ↦ f t) hγ hδ hat
    fun t ht ↦
    ((hfa t (hmem ht)).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have hW := DifferentiableOn.analyticAt (s := interior U) (fun z hz ↦ by
      simpa only [smul_eq_mul] using (hasDerivAt_intervalIntegral_smul_of_analyticAt
        (fun t ht ↦ hK z (interior_subset hz) t (by rwa [uIcc_of_le zero_le_one] at ht))
        hφ).differentiableAt.differentiableWithinAt)
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
  rw [← hWf] at hsol hW
  exact eventuallyEq_mul_heunLocal ha₀ hγ' hS (hsol.mono fun z hz ↦ ⟨hz.1.1, by
    simpa [not_or] using And.intro hz.2 hz.1.2⟩) hW

end TauCeti
