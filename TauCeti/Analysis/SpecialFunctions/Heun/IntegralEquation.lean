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
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Beta.Abelian
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Heun.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Integral equations for Heun's equation

With `ε = α + β + 1 - γ - δ`, Heun's equation with accessory parameter `q` is the eigenvalue
equation `D w = q w` of Heun's operator `TauCeti.heunOperator` (DLMF 31.10.4)

`D_z w = z (z - 1) (z - a) w'' + (γ (z - 1) (z - a) + δ z (z - a) + ε z (z - 1)) w' + αβ z w`.

A *kernel* is a function `K(z, t)` of two complex variables with `D_z K = D_t K` (DLMF 31.10.3),
each operator acting on its own variable. If `w` solves Heun's equation near a real segment
`[x₀, x₁]`, then the transform

`W(z) = ∫_{x₀}^{x₁} ρ(x) w(x) K(z, x) dx`, with
`ρ(x) = x ^ (γ - 1) (1 - x) ^ (δ - 1) (a - x) ^ (ε - 1)`,

solves Heun's equation with the same parameters as soon as the boundary terms of the Lagrange
identity cancel: `D_z W = ∫ ρ w D_x K = ∫ ρ K D_x w + [p (w ∂_x K - K w')] = q W`, where
`p(x) = x ^ γ (1 - x) ^ δ (a - x) ^ ε` (DLMF 31.10.1–31.10.6), by Green's identity
`TauCeti.heun_green_identity`. The ends of the segment may be singular points, as long as the
bracket `p (w ∂_x K - K w')` is continuous up to them. On the segment `[0, 1]` itself, for
`Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the factor `p` vanishes at both ends, so no condition on
the boundary terms is needed when `w` and the kernel are analytic up to `0` and `1`. For a Heun
function `w` relative to `{0, 1}` and a kernel jointly analytic on `U × [0, 1]` for a neighbourhood
`U` of `0`, the transform is again analytic at `0`, hence a multiple of the local solution there:
this is an integral equation `κ w = ∫ ρ w K`.

The powers are principal (`Complex.cpow`) and are evaluated at real points; for `a ∉ [0, 1]` the
factor `(a - x) ^ (ε - 1)` is smooth in the real variable `x` even where `a - x` lies on the branch
cut.

## Main results

* `TauCeti.heun_integral_equation_of_continuousOn`: the transform over a segment whose interior
  avoids the singular points `0`, `1`, `a` solves Heun's equation if `ρ w` is integrable and the
  bracket `p (w ∂_x K - K w')` is continuous on the segment and takes equal values at its two ends.
* `TauCeti.heun_integral_equation`: the transform over a segment avoiding the singular points `0`,
  `1`, `a` solves Heun's equation if the bracket `p (w ∂_x K - K w')` takes equal values at its
  two ends.
* `TauCeti.heun_integral_equation_Icc`: for `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the transform
  over `[0, 1]` of a solution analytic on `[0, 1]` solves Heun's equation.
* `TauCeti.IsHeunEigenvalue01.intervalIntegral_eventuallyEq_mul_heunLocal`: for `Re γ > 0`,
  `Re δ > 0`, a Heun function relative to `{0, 1}` (with `1 < ‖a‖`) and a kernel analytic near
  `{0} × [0, 1]`, the transform is a multiple of the local solution `Hl` near `0`, an integral
  equation `κ Hl = ∫₀¹ ρ Hl K`.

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

/-- A function analytic at the real points of a set `s` is continuous on `s` as a function of the
real variable. -/
private theorem continuousOn_ofReal_of_analyticAt {f : ℂ → ℂ} {s : Set ℝ}
    (hf : ∀ x ∈ s, AnalyticAt ℂ f x) : ContinuousOn (fun x : ℝ ↦ f x) s := fun x hx ↦
  ((hf x hx).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt

/-- **The transform as a solution, given the integral identity.** Let `K` be jointly analytic on
`U × [x₀, x₁]` and `φ` integrable on the segment. If the integral of `φ (D_z K(·, x))(z)` is `q`
times that of `φ K(z, ·)` at every `z ∈ U`, then `z ↦ ∫ φ(x) K(z, x) dx` solves Heun's equation on
`U`. -/
private theorem isHeunSolutionOn_intervalIntegral_mul (hU : IsOpen U) (hUs : U ⊆ {0, 1, a}ᶜ)
    (hK : ∀ z ∈ U, ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ (fun p : ℂ × ℂ ↦ K p.1 p.2) (z, x))
    {φ : ℝ → ℂ} (hφ : IntervalIntegrable φ volume x₀ x₁)
    (hint : ∀ z ∈ U, ∫ x in x₀..x₁, φ x * heunOperator a α β γ δ (K · x) z =
      q * ∫ x in x₀..x₁, φ x * K z x) :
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
  -- Under the integral sign, `φ D_z K` is a linear combination of `φ K`, `φ ∂_z K`, `φ ∂_z² K`.
  have hexp (x : ℝ) : φ x * heunOperator a α β γ δ (K · x) z =
      z * (z - 1) * (z - a) * (φ x * deriv (deriv (K · x)) z) +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) *
          (φ x * deriv (K · x) z) + α * β * z * (φ x * K z x) := by
    rw [heunOperator_apply]
    ring
  rw [heunOperator_apply, hd.deriv_eq, (h2 z hz).deriv, (h1 z hz).deriv, ← hint z hz,
    intervalIntegral.integral_congr fun x _ ↦ hexp x, intervalIntegral.integral_add
      ((i₂.const_mul _).add (i₁.const_mul _)) (i₀.const_mul _),
    intervalIntegral.integral_add (i₂.const_mul _) (i₁.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

/-- **Integral equations for Heun's equation, from the boundary terms** (DLMF 31.10.1–31.10.6).
Let the open real segment between `x₀` and `x₁` avoid `0`, `1` and `a`, and let `w` be analytic at
its points and solve Heun's equation there, with accessory parameter `q`. Let
`ρ(x) = x ^ (γ - 1) (1 - x) ^ (δ - 1) (a - x) ^ (ε - 1)` and let `ρ w` be integrable on the
segment. Let `K` be a kernel, jointly analytic on `U × [x₀, x₁]` for an open set `U` avoiding `0`,
`1` and `a`, with `D_z K = D_x K` on `U` times the open segment. If for every `z ∈ U` the bracket
`x ^ γ (1 - x) ^ δ (a - x) ^ ε (w(x) ∂_x K(z, x) - w'(x) K(z, x))` is continuous on the closed
segment and takes equal values at `x₀` and `x₁`, then `W(z) = ∫_{x₀}^{x₁} ρ(x) w(x) K(z, x) dx`
solves Heun's equation, with the same parameters, on `U`. The ends of the segment may be singular
points. -/
theorem heun_integral_equation_of_continuousOn (hU : IsOpen U) (hUs : U ⊆ {0, 1, a}ᶜ)
    (hs : ofReal '' uIoo x₀ x₁ ⊆ {0, 1, a}ᶜ) (hwa : ∀ x ∈ uIoo x₀ x₁, AnalyticAt ℂ w x)
    (hw : IsHeunSolutionOn a q α β γ δ w (ofReal '' uIoo x₀ x₁))
    (hρw : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) *
      (a - x) ^ (heunEps α β γ δ - 1) * w x) volume x₀ x₁)
    (hK : ∀ z ∈ U, ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ (fun p : ℂ × ℂ ↦ K p.1 p.2) (z, x))
    (hKD : ∀ z ∈ U, ∀ x ∈ uIoo x₀ x₁,
      heunOperator a α β γ δ (K · x) z = heunOperator a α β γ δ (K z) x)
    (hP : ∀ z ∈ U, ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - x) ^ δ *
      (a - x) ^ heunEps α β γ δ * (w x * deriv (K z) x - deriv w x * K z x)) [[x₀, x₁]])
    (hbr : ∀ z ∈ U, (x₀ : ℂ) ^ γ * (1 - x₀) ^ δ * (a - x₀) ^ heunEps α β γ δ *
        (w x₀ * deriv (K z) x₀ - deriv w x₀ * K z x₀) =
      (x₁ : ℂ) ^ γ * (1 - x₁) ^ δ * (a - x₁) ^ heunEps α β γ δ *
        (w x₁ * deriv (K z) x₁ - deriv w x₁ * K z x₁)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ ∫ x in x₀..x₁,
      (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) * w x * K z x) U := by
  rw [isHeunSolutionOn_iff_eq_mul hs] at hw
  refine isHeunSolutionOn_intervalIntegral_mul hU hUs hK hρw fun z hz ↦ ?_
  have hKz : ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ (K z) x := fun x hx ↦ (hK z hz x hx).curry_right
  have i₁ := hρw.mul_continuousOn
    (continuousOn_ofReal_of_analyticAt fun x hx ↦ (hKz x hx).heunOperator (a := a) (α := α)
      (β := β) (γ := γ) (δ := δ))
  have i₀ := (hρw.mul_continuousOn (continuousOn_ofReal_of_analyticAt hKz)).const_mul q
  -- Green's identity with `f = K z`, `g = w`: off the ends, `D w = q w` in its integrand.
  have heq : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) *
        (a - x) ^ (heunEps α β γ δ - 1) * w x * heunOperator a α β γ δ (K z) x -
        q * ((x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) * w x * K z x))
      (fun x : ℝ ↦ (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) *
        (w x * heunOperator a α β γ δ (K z) x - K z x * heunOperator a α β γ δ w x))
      (uIoo x₀ x₁) := fun x hx ↦ by
    simp only [hw.2 x (mem_image_of_mem _ hx)]
    ring
  have hG := heun_green_identity hs (fun x hx ↦ hKz x (uIoo_subset_uIcc_self hx)) hwa (hP z hz)
    ((i₁.sub i₀).congr_uIoo heq)
  rw [hbr z hz, sub_self, ← intervalIntegral.integral_congr_uIoo heq,
    intervalIntegral.integral_sub i₁ i₀, intervalIntegral.integral_const_mul, sub_eq_zero] at hG
  rw [← hG]
  exact intervalIntegral.integral_congr_uIoo fun x hx ↦ by simp only [hKD z hz x hx]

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
      heunOperator a α β γ δ (K · x) z = heunOperator a α β γ δ (K z) x)
    (hbr : ∀ z ∈ U, (x₀ : ℂ) ^ γ * (1 - x₀) ^ δ * (a - x₀) ^ heunEps α β γ δ *
        (w x₀ * deriv (K z) x₀ - deriv w x₀ * K z x₀) =
      (x₁ : ℂ) ^ γ * (1 - x₁) ^ δ * (a - x₁) ^ heunEps α β γ δ *
        (w x₁ * deriv (K z) x₁ - deriv w x₁ * K z x₁)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ ∫ x in x₀..x₁,
      (x : ℂ) ^ (γ - 1) * (1 - x) ^ (δ - 1) * (a - x) ^ (heunEps α β γ δ - 1) * w x * K z x) U := by
  have hsub := image_mono (f := ofReal) (uIoo_subset_uIcc_self (a := x₀) (b := x₁))
  -- The powers `x ^ e₁ (1 - x) ^ e₂ (a - x) ^ e₃` are continuous on the segment, which avoids `0`,
  -- `1` and `a`.
  have hpow (e₁ e₂ e₃ : ℂ) : ContinuousOn (fun x : ℝ ↦
      (x : ℂ) ^ e₁ * (1 - x) ^ e₂ * (a - x) ^ e₃) [[x₀, x₁]] := fun x hx ↦ by
    have h := hseg (mem_image_of_mem _ hx)
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h
    exact (((continuousAt_ofReal_cpow_const x _ (Or.inr (by exact_mod_cast h.1))).mul
      (continuousAt_const_sub_ofReal_cpow_const (Ne.symm h.2.1) _)).mul
      (continuousAt_const_sub_ofReal_cpow_const (Ne.symm h.2.2) _)).continuousWithinAt
  refine heun_integral_equation_of_continuousOn hU hUs (hsub.trans hseg)
    (fun x hx ↦ hwa x (uIoo_subset_uIcc_self hx)) (hw.mono hsub)
    ((hpow _ _ _).mul (continuousOn_ofReal_of_analyticAt hwa)).intervalIntegrable hK
    (fun z hz x hx ↦ hKD z hz x (uIoo_subset_uIcc_self hx)) (fun z hz ↦ ?_) hbr
  have hKz : ∀ x ∈ [[x₀, x₁]], AnalyticAt ℂ (K z) x := fun x hx ↦ (hK z hz x hx).curry_right
  exact (hpow _ _ _).mul (((continuousOn_ofReal_of_analyticAt hwa).mul
    (continuousOn_ofReal_of_analyticAt fun x hx ↦ (hKz x hx).deriv)).sub
      ((continuousOn_ofReal_of_analyticAt fun x hx ↦ (hwa x hx).deriv).mul
        (continuousOn_ofReal_of_analyticAt hKz)))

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
      heunOperator a α β γ δ (K · t) z = heunOperator a α β γ δ (K z) t) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ (heunEps α β γ δ - 1) * w t * K z t) U := by
  have hIoo : uIoo (0 : ℝ) 1 = Ioo 0 1 := uIoo_of_le zero_le_one
  have hIcc : [[(0 : ℝ), 1]] = Icc 0 1 := uIcc_of_le zero_le_one
  refine heun_integral_equation_of_continuousOn hU hUs
    (hIoo ▸ ofReal_image_Ioo_zero_one_subset_compl ha)
    (hIoo ▸ fun t ht ↦ hwa t (Ioo_subset_Icc_self ht)) (hIoo ▸ hw)
    (intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul hγ hδ ha _
      (continuousOn_ofReal_of_analyticAt hwa)) (hIcc ▸ hK) (hIoo ▸ hKD)
    (fun z hz ↦ hIcc ▸ continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_wronskian
      hγ hδ ha (fun t ht ↦ (hK z hz t ht).curry_right) hwa) fun _ _ ↦ ?_
  -- The bracket vanishes at both ends of `[0, 1]`.
  simp [zero_cpow (ne_zero_of_re_pos hγ), zero_cpow (ne_zero_of_re_pos hδ)]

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
      heunOperator a α β γ δ (K · t) z = heunOperator a α β γ δ (K z) t) :
    (fun z ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * K z t) =ᶠ[𝓝 0]
      fun z ↦ (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * K 0 t) *
          heunLocal a q α β γ δ z := by
  have hγ' := ne_neg_natCast_of_re_pos hγ
  have ha₀ : a ≠ 0 := norm_pos_iff.mp (one_pos.trans ha)
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t := fun t ht h ↦
    ha.not_ge (by rw [h, Complex.norm_of_nonneg ht.1]; exact ht.2)
  obtain ⟨f, hfa, hf, hfe⟩ := hq.exists_isHeunSolutionOn_Ioo ha hγ'
  -- Off a null set, the local solution agrees with its continuation `f`.
  have hWf : (fun z ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
      (a - t) ^ (heunEps α β γ δ - 1) * heunLocal a q α β γ δ t * K z t) =
      fun z ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) *
        (a - t) ^ (heunEps α β γ δ - 1) * f t * K z t :=
    funext fun z ↦ intervalIntegral.integral_congr_ae (hfe.mono fun t ht ht' ↦ by rw [ht ht'])
  -- The transform solves Heun's equation on a punctured neighbourhood of `0`.
  have hS : interior U \ {1, a} ∈ 𝓝 (0 : ℂ) :=
    inter_mem (interior_mem_nhds.mpr hU) ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds
      (by simp [ha₀.symm]))
  have hV : IsOpen (interior U \ {0, 1, a}) := isOpen_interior.sdiff (Set.toFinite _).isClosed
  have hsol := heun_integral_equation_Icc hγ hδ hat hV (sdiff_subset_compl _ _) hfa hf
    (fun z hz ↦ hK z (interior_subset hz.1)) fun z hz ↦ hKD z (interior_subset hz.1)
  -- The transform is complex differentiable on `interior U`, hence analytic at `0`.
  have hφ := intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul
    hγ hδ hat (heunEps α β γ δ - 1) (continuousOn_ofReal_of_analyticAt hfa)
  have hW := DifferentiableOn.analyticAt (s := interior U) (fun z hz ↦ by
      simpa only [smul_eq_mul] using (hasDerivAt_intervalIntegral_smul_of_analyticAt
        (fun t ht ↦ hK z (interior_subset hz) t (by rwa [uIcc_of_le zero_le_one] at ht))
        hφ).differentiableAt.differentiableWithinAt)
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
  rw [← hWf] at hsol hW
  exact eventuallyEq_mul_heunLocal ha₀ hγ' hS (hsol.mono fun z hz ↦ ⟨hz.1.1, by
    simpa [not_or] using And.intro hz.2 hz.1.2⟩) hW

end TauCeti
