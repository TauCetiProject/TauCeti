/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.ODE.Complex.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Wronskians of solutions of the associated Legendre equation

The associated Legendre equation (DLMF 14.2.2, 14.21.1) of degree `ν` and order `μ` is
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`,
which is the Sturm–Liouville equation `((1 - z²) w')' + q w = 0` with
`q = ν (ν + 1) - μ² / (1 - z²)`. A solution on an open set `V ⊆ ℂ` is a function complex
differentiable on `V` that satisfies the equation at each point of `V`, with `deriv` and
`deriv^[2]`; the equation is not packaged as a predicate. On a set that contains a singular point
`±1` the equation is only required at the points of `V` with `1 - z² ≠ 0`, since `μ² / (1 - z²)` is
meaningless at `±1`. The Wronskian `𝒲{f, g}` is written out
as `f z * deriv g z - deriv f z * g z`.

This file proves the facts about Wronskians that replace the general theory of linear
differential equations for the Legendre functions: Lagrange's identity, Abel's identity, and the
span criterion. By Abel's identity the Wronskian of two solutions is `C / (1 - z²)` with a constant
`C`, which can be read off from the behaviour of the solutions at a singular point; by the span
criterion a solution is a combination of a fundamental pair with constant coefficients, which can
be fixed from values or limits. They are special cases of general identities: Lagrange's of
`TauCeti.hasDerivAt_mul_wronskian_of_sturmLiouville`, Abel's of
`IsOpen.mul_wronskian_eq_of_sturmLiouville`, the nonvanishing of the Wronskian of
`IsOpen.wronskian_ne_zero_of_sturmLiouville`, and the span criterion of
`IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`, whose leading coefficient `1 - z²` is
nonzero off `{1, -1}`.

The set `V` may contain `±1`, but then Abel's identity shows that the Wronskian of any two solutions
vanishes identically on `V`. So the nonvanishing theorem and the span criterion, which assume a
nonzero value of the Wronskian, only apply when `V` contains neither `1` nor `-1`.

## Main results

* `TauCeti.hasDerivAt_one_sub_sq_mul_wronskian_of_legendreEquation`: Lagrange's identity: if `f`
  solves the equation with `(ν₁, μ₁)` and `g` with `(ν₂, μ₂)`, then `(1 - z²) 𝒲{f, g}` has
  derivative `((ν₁ - ν₂) (ν₁ + ν₂ + 1) - (μ₁² - μ₂²) / (1 - z²)) f g`.
* `TauCeti.one_sub_sq_mul_wronskian_eq_of_legendreEquation`: Abel's identity: for two solutions
  with the same `(ν, μ)` on a preconnected open set, `(1 - z²) 𝒲{f, g}` is constant.
* `TauCeti.wronskian_ne_zero_of_legendreEquation`: on a preconnected open set, `(1 - z²)` times
  the Wronskian of two solutions is nowhere zero as soon as the Wronskian is nonzero at one point.
* `TauCeti.exists_eq_mul_add_mul_of_legendreEquation`: the span criterion: on a preconnected
  open set, two solutions whose Wronskian is nonzero at one point span all solutions.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5 §12.3.
* [DLMF] *NIST Digital Library of Mathematical Functions*, §14.2 and §14.21,
  <https://dlmf.nist.gov/14.2>.
-/

public section

open scoped Topology

namespace TauCeti

variable {f g w : ℂ → ℂ} {V : Set ℂ}

/-- The associated Legendre equation in the expanded Sturm–Liouville form
`(1 - z²) w'' + (-2z) w' + q w = 0` used by `TauCeti.hasDerivAt_mul_wronskian_of_sturmLiouville`. -/
private theorem legendreEquation_sturmLiouville {ν μ z : ℂ}
    (hw : (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0) :
    (1 - z ^ 2) * deriv (deriv w) z + -2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_one] at hw
  linear_combination hw

/-- The coefficient `1 - z²` of the associated Legendre equation has derivative `-2z`. -/
private theorem hasDerivAt_one_sub_sq (z : ℂ) : HasDerivAt (fun x : ℂ ↦ 1 - x ^ 2) (-2 * z) z := by
  convert (hasDerivAt_pow 2 z).const_sub 1 using 1
  ring

/-- The points other than `±1` are dense. -/
private theorem dense_compl_one_inter_compl_neg_one : Dense ({1}ᶜ ∩ {-1}ᶜ : Set ℂ) := by
  simpa only [Set.sdiff_eq] using (dense_compl_singleton (1 : ℂ)).sdiff_singleton (-1)

/-- The coefficient `1 - z²` of the associated Legendre equation vanishes only at `±1`. -/
private theorem one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ ({1}ᶜ ∩ {-1}ᶜ : Set ℂ)) : 1 - z ^ 2 ≠ 0 :=
  sub_ne_zero.2 (sq_ne_one_iff.2 ⟨hz.1, hz.2⟩).symm

/-- **Lagrange's identity for the associated Legendre equation.** If `f` solves the associated
Legendre equation with degree `ν₁` and order `μ₁` at `z`, and `g` with degree `ν₂` and order `μ₂`,
both analytic at `z`, then `(1 - z²) 𝒲{f, g}` has derivative
`((ν₁ - ν₂) (ν₁ + ν₂ + 1) - (μ₁² - μ₂²) / (1 - z²)) f g` at `z`. -/
theorem hasDerivAt_one_sub_sq_mul_wronskian_of_legendreEquation {ν₁ μ₁ ν₂ μ₂ z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hfe : (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν₁ * (ν₁ + 1) - μ₁ ^ 2 / (1 - z ^ 2)) * f z = 0)
    (hge : (1 - z ^ 2) * deriv^[2] g z - 2 * z * deriv g z +
      (ν₂ * (ν₂ + 1) - μ₂ ^ 2 / (1 - z ^ 2)) * g z = 0) :
    HasDerivAt (fun x ↦ (1 - x ^ 2) * (f x * deriv g x - deriv f x * g x))
      (((ν₁ - ν₂) * (ν₁ + ν₂ + 1) - (μ₁ ^ 2 - μ₂ ^ 2) / (1 - z ^ 2)) * f z * g z) z := by
  convert hasDerivAt_mul_wronskian_of_sturmLiouville (hasDerivAt_one_sub_sq z)
    hf.differentiableAt hf.deriv.differentiableAt hg.differentiableAt hg.deriv.differentiableAt
    (legendreEquation_sturmLiouville hfe) (legendreEquation_sturmLiouville hge) using 1
  ring

/-- **Abel's identity for the associated Legendre equation** (Olver, Ch. 5 §12.3): for two
solutions `f`, `g` of the associated Legendre equation with the same degree `ν` and order `μ` on a
preconnected open set `V`, the product `(1 - z²) 𝒲{f, g}(z)` is constant on `V`. The set `V` may
contain the singular points `±1`, where the equation is not required. -/
theorem one_sub_sq_mul_wronskian_eq_of_legendreEquation {ν μ : ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V)
    (hfe : ∀ z ∈ V, 1 - z ^ 2 ≠ 0 → (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0)
    (hge : ∀ z ∈ V, 1 - z ^ 2 ≠ 0 → (1 - z ^ 2) * deriv^[2] g z - 2 * z * deriv g z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * g z = 0)
    {x z : ℂ} (hx : x ∈ V) (hz : z ∈ V) :
    (1 - x ^ 2) * (f x * deriv g x - deriv f x * g x) =
      (1 - z ^ 2) * (f z * deriv g z - deriv f z * g z) := by
  exact hV.mul_wronskian_eq_of_sturmLiouville hVc dense_compl_one_inter_compl_neg_one
    (q := fun z ↦ ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) (fun z _ ↦ hasDerivAt_one_sub_sq z) hf hg
    (fun z hz ↦ legendreEquation_sturmLiouville (hfe z hz.1 (one_sub_sq_ne_zero hz.2)))
    (fun z hz ↦ legendreEquation_sturmLiouville (hge z hz.1 (one_sub_sq_ne_zero hz.2))) hx hz

/-- On a preconnected open set `V`, if the Wronskian `𝒲{f, g}` of two solutions of the associated
Legendre equation with the same degree `ν` and order `μ` is nonzero at one point `z₀ ∈ V`, then
`(1 - z²) 𝒲{f, g}(z)` vanishes nowhere on `V`. In particular such a `V` contains neither `1` nor
`-1`: if it contains one of them, the Wronskian of any two solutions is identically zero. -/
theorem wronskian_ne_zero_of_legendreEquation {ν μ : ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V)
    (hfe : ∀ z ∈ V, 1 - z ^ 2 ≠ 0 → (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0)
    (hge : ∀ z ∈ V, 1 - z ^ 2 ≠ 0 → (1 - z ^ 2) * deriv^[2] g z - 2 * z * deriv g z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * g z = 0)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ V)
    (hW : f z₀ * deriv g z₀ - deriv f z₀ * g z₀ ≠ 0) (hz : z ∈ V) :
    (1 - z ^ 2) * (f z * deriv g z - deriv f z * g z) ≠ 0 := by
  obtain ⟨c, hc, hc'⟩ :=
    dense_compl_one_inter_compl_neg_one.inter_open_nonempty V hV ⟨z₀, hz₀⟩
  exact hV.wronskian_ne_zero_of_sturmLiouville hVc dense_compl_one_inter_compl_neg_one
    (p := fun z ↦ 1 - z ^ 2) (q := fun z ↦ ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2))
    (fun z _ ↦ hasDerivAt_one_sub_sq z) hf hg
    (fun z hz ↦ legendreEquation_sturmLiouville (hfe z hz.1 (one_sub_sq_ne_zero hz.2)))
    (fun z hz ↦ legendreEquation_sturmLiouville (hge z hz.1 (one_sub_sq_ne_zero hz.2)))
    hc (one_sub_sq_ne_zero hc') hz₀ hW hz

/-- **Span criterion for the associated Legendre equation.** On a preconnected open set `V`, if
two solutions `f`, `g` of the associated Legendre equation with degree `ν` and order `μ` have
nonzero Wronskian `𝒲{f, g}` at one point `z₀ ∈ V`, then every solution `w` on `V` with the same
`ν` and `μ` is `α f + β g` on `V`, with constants `α`, `β`. The Wronskian hypothesis forces `V` to
contain neither `1` nor `-1`. -/
theorem exists_eq_mul_add_mul_of_legendreEquation {ν μ : ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V)
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V) (hw : DifferentiableOn ℂ w V)
    (hfe : ∀ z ∈ V, 1 - z ^ 2 ≠ 0 → (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0)
    (hge : ∀ z ∈ V, 1 - z ^ 2 ≠ 0 → (1 - z ^ 2) * deriv^[2] g z - 2 * z * deriv g z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * g z = 0)
    (hwe : ∀ z ∈ V, 1 - z ^ 2 ≠ 0 → (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hW : f z₀ * deriv g z₀ - deriv f z₀ * g z₀ ≠ 0) :
    ∃ α β : ℂ, ∀ z ∈ V, w z = α * f z + β * g z := by
  exact hV.exists_eq_mul_add_mul_of_secondOrderLinearEquation hVc
    dense_compl_one_inter_compl_neg_one (P := fun z ↦ 1 - z ^ 2)
    (Q := fun z ↦ -2 * z) (R := fun z ↦ ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2))
    (fun z hz ↦ one_sub_sq_ne_zero hz.2) hf hg hw
    (fun z hz ↦ legendreEquation_sturmLiouville (hfe z hz.1 (one_sub_sq_ne_zero hz.2)))
    (fun z hz ↦ legendreEquation_sturmLiouville (hge z hz.1 (one_sub_sq_ne_zero hz.2)))
    (fun z hz ↦ legendreEquation_sturmLiouville (hwe z hz.1 (one_sub_sq_ne_zero hz.2))) hz₀ hW

end TauCeti
