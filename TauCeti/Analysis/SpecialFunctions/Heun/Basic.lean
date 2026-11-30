/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.ODE.Fuchsian.Basic
import TauCeti.Analysis.ODE.Fuchsian.Transform

/-!
# Heun's differential equation

This file defines Heun's differential equation (DLMF 31.2.1), its fifth exponent parameter
`heunEps`, and proves the classification and normal-form theorems of Layer 1 (§§1.3–1.4 of the
Heun roadmap):

* `TauCeti.heunEps`: the fifth exponent parameter `ε = α + β + 1 - γ - δ` fixed by the Fuchs
  relation.
* `TauCeti.IsHeunSolutionOn`: predicate asserting that `w` is complex differentiable on `U` and
  solves Heun's equation
  `w'' + (γ/z + δ/(z - 1) + ε/(z - a)) w' + (αβz - q)/(z(z - 1)(z - a)) w = 0`.
* `TauCeti.heun_accessory_parameter`: characterization and injectivity of the accessory parameter
  `q = -a C₀` on `{0, 1, a, ∞}`.
* `TauCeti.fuchsian_zero_one_a_to_heun`, `TauCeti.fuchsian_three_finite_to_heun`,
  `TauCeti.fuchsian_four_singular_points_to_heun`: every second-order Fuchsian equation with four
  regular singular points reduces to Heun's equation by a Möbius transformation and a power-product
  gauge factor.
* `TauCeti.heun_normal_form`: Liouville normal form of Heun's equation (DLMF 31.2.2–31.2.4).

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §§1.1, 2.3.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §4.4.1.
* NIST Digital Library of Mathematical Functions (DLMF), §§31.2, 31.14.
-/

public section

noncomputable section

open Complex Finset Set Topology
open scoped BigOperators

namespace TauCeti

/-! ### Definitions and basic API -/

/-- The fifth exponent parameter `ε = α + β + 1 - γ - δ`, fixed by the Fuchs relation
(DLMF 31.2.1). -/
def heunEps (α β γ δ : ℂ) : ℂ := α + β + 1 - γ - δ

/-- Heun's equation (DLMF 31.2.1) holds for `w` on the set `U`: `w` is complex differentiable on
`U` and `w'' + (γ/z + δ/(z - 1) + ε/(z - a)) w' + (αβz - q)/(z(z - 1)(z - a)) w = 0` at each
point of `U`. Used for open `U` avoiding `0`, `1`, `a`. -/
def IsHeunSolutionOn (a q α β γ δ : ℂ) (w : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
    deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z
      + (α * β * z - q) / (z * (z - 1) * (z - a)) * w z = 0

/-- Unfolding formula for `heunEps`. -/
theorem heunEps_def (α β γ δ : ℂ) : heunEps α β γ δ = α + β + 1 - γ - δ := by
  dsimp only [heunEps]

/-- The Fuchs exponent balance `γ + δ + heunEps α β γ δ = α + β + 1`. -/
theorem heunEps_add (α β γ δ : ℂ) : γ + δ + heunEps α β γ δ = α + β + 1 := by
  dsimp only [heunEps]
  ring

/-- Symmetry of `heunEps` in `α` and `β`. -/
theorem heunEps_comm (α β γ δ : ℂ) : heunEps α β γ δ = heunEps β α γ δ := by
  dsimp only [heunEps]
  ring

/-- Characterization of `IsHeunSolutionOn` by complex differentiability and the differential
equation. -/
theorem isHeunSolutionOn_iff {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} :
    IsHeunSolutionOn a q α β γ δ w U ↔
      DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
        deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z
          + (α * β * z - q) / (z * (z - 1) * (z - a)) * w z = 0 := by
  dsimp only [IsHeunSolutionOn]
  exact Iff.rfl

/-- Equivalence between `IsHeunSolutionOn` and the polynomial-coefficient operator form
`z(z - 1)(z - a) w'' + (γ(z - 1)(z - a) + δz(z - a) + εz(z - 1)) w' + (αβz - q) w = 0`
(DLMF 31.10.4) on sets avoiding `0`, `1`, and `a`. -/
theorem isHeunSolutionOn_operator_iff {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (hU : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a) :
    IsHeunSolutionOn a q α β γ δ w U ↔
      DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
        z * (z - 1) * (z - a) * deriv (deriv w) z
          + (γ * (z - 1) * (z - a) + δ * z * (z - a)
            + heunEps α β γ δ * z * (z - 1)) * deriv w z
          + (α * β * z - q) * w z = 0 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  rcases hU z hz with ⟨hz0, hz1', hza'⟩
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hza'
  have hprod : z * (z - 1) * (z - a) ≠ 0 := mul_ne_zero (mul_ne_zero hz0 hz1) hza
  constructor <;> intro h
  · have hmul := congrArg (fun x ↦ z * (z - 1) * (z - a) * x) h
    rw [mul_zero] at hmul
    have hexp : z * (z - 1) * (z - a) *
          (deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z +
            (α * β * z - q) / (z * (z - 1) * (z - a)) * w z) =
        z * (z - 1) * (z - a) * deriv (deriv w) z +
          (γ * (z - 1) * (z - a) + δ * z * (z - a) +
            heunEps α β γ δ * z * (z - 1)) * deriv w z +
          (α * β * z - q) * w z := by
      field_simp [hz0, hz1, hza]
    rwa [← hexp]
  · refine (mul_eq_zero.mp ?_).resolve_left hprod
    have hexp : z * (z - 1) * (z - a) *
          (deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z +
            (α * β * z - q) / (z * (z - 1) * (z - a)) * w z) =
        z * (z - 1) * (z - a) * deriv (deriv w) z +
          (γ * (z - 1) * (z - a) + δ * z * (z - a) +
            heunEps α β γ δ * z * (z - 1)) * deriv w z +
          (α * β * z - q) * w z := by
      field_simp [hz0, hz1, hza]
    rw [hexp, h]

namespace IsHeunSolutionOn

/-- A solution of Heun's equation on `U` is complex differentiable on `U`. -/
theorem differentiableOn {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ w U) : DifferentiableOn ℂ w U :=
  hw.left

/-- A solution of Heun's equation on `U` satisfies the differential equation at every point of `U`.
-/
theorem eq_zero {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ w U) {z : ℂ} (hz : z ∈ U) :
    deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z
      + (α * β * z - q) / (z * (z - 1) * (z - a)) * w z = 0 :=
  hw.right z hz

/-- Restriction of a Heun solution to a subset. -/
theorem mono {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U V : Set ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ w U) (hVU : V ⊆ U) :
    IsHeunSolutionOn a q α β γ δ w V :=
  ⟨hw.left.mono hVU, fun z hz ↦ hw.right z (hVU hz)⟩

/-- Congruence of `IsHeunSolutionOn` under equality of functions on an open set. -/
theorem congr {a q α β γ δ : ℂ} {w₁ w₂ : ℂ → ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hw : IsHeunSolutionOn a q α β γ δ w₁ U)
    (heq : ∀ z ∈ U, w₂ z = w₁ z) :
    IsHeunSolutionOn a q α β γ δ w₂ U := by
  refine ⟨hw.left.congr heq, fun z hz ↦ ?_⟩
  have hev : w₂ =ᶠ[𝓝 z] w₁ := Filter.eventually_of_mem (hUo.mem_nhds hz) heq
  have hd1 : deriv w₂ =ᶠ[𝓝 z] deriv w₁ := hev.deriv
  have hd2 : deriv (deriv w₂) z = deriv (deriv w₁) z := hd1.deriv.eq_of_nhds
  rw [hd2, hd1.eq_of_nhds, heq z hz]
  exact hw.right z hz

/-- The zero function solves Heun's equation on every set `U`. -/
theorem zero (a q α β γ δ : ℂ) (U : Set ℂ) :
    IsHeunSolutionOn a q α β γ δ (fun _ ↦ 0) U := by
  refine ⟨differentiableOn_const 0, fun z _ ↦ ?_⟩
  have h0 : deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  rw [h0, deriv_const]
  ring

/-- Negation of a solution of Heun's equation on an open set `U`. -/
theorem neg {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw : IsHeunSolutionOn a q α β γ δ w U) :
    IsHeunSolutionOn a q α β γ δ (-w) U := by
  refine ⟨hw.left.neg, fun z hz ↦ ?_⟩
  have hw_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ w x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦
      hw.left.differentiableAt (hUo.mem_nhds hx)
  have hd1_eq : deriv (-w) =ᶠ[𝓝 z] fun x ↦ -deriv w x :=
    hw_ev.mono fun x hx ↦ (hx.hasDerivAt.neg).deriv
  have hd1 : deriv (-w) z = -deriv w z := hd1_eq.eq_of_nhds
  have hd2_diff : DifferentiableAt ℂ (deriv w) z :=
    (hw.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)
  have hd2 : deriv (deriv (-w)) z = -deriv (deriv w) z := by
    rw [hd1_eq.deriv.eq_of_nhds]
    exact (hd2_diff.hasDerivAt.neg).deriv
  have hval : (-w) z = -w z := rfl
  rw [hd2, hd1, hval]
  linear_combination -(hw.right z hz)

/-- Sum of two solutions of Heun's equation on an open set `U`. -/
theorem add {a q α β γ δ : ℂ} {w₁ w₂ : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw₁ : IsHeunSolutionOn a q α β γ δ w₁ U)
    (hw₂ : IsHeunSolutionOn a q α β γ δ w₂ U) :
    IsHeunSolutionOn a q α β γ δ (w₁ + w₂) U := by
  refine ⟨hw₁.left.add hw₂.left, fun z hz ↦ ?_⟩
  have hw1_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ w₁ x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦
      hw₁.left.differentiableAt (hUo.mem_nhds hx)
  have hw2_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ w₂ x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦
      hw₂.left.differentiableAt (hUo.mem_nhds hx)
  have hd1_eq : deriv (w₁ + w₂) =ᶠ[𝓝 z] fun x ↦ deriv w₁ x + deriv w₂ x :=
    (hw1_ev.and hw2_ev).mono fun x ⟨h1, h2⟩ ↦ (h1.hasDerivAt.add h2.hasDerivAt).deriv
  have hd1 : deriv (w₁ + w₂) z = deriv w₁ z + deriv w₂ z := hd1_eq.eq_of_nhds
  have hd2_1 : DifferentiableAt ℂ (deriv w₁) z :=
    (hw₁.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)
  have hd2_2 : DifferentiableAt ℂ (deriv w₂) z :=
    (hw₂.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)
  have hd2 : deriv (deriv (w₁ + w₂)) z = deriv (deriv w₁) z + deriv (deriv w₂) z := by
    rw [hd1_eq.deriv.eq_of_nhds]
    exact (hd2_1.hasDerivAt.add hd2_2.hasDerivAt).deriv
  rw [hd2, hd1]
  have hval : (w₁ + w₂) z = w₁ z + w₂ z := rfl
  rw [hval]
  linear_combination hw₁.right z hz + hw₂.right z hz

/-- Constant scalar multiple of a solution of Heun's equation on an open set `U`. -/
theorem smul {a q α β γ δ : ℂ} (c : ℂ) {w : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw : IsHeunSolutionOn a q α β γ δ w U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ c * w z) U := by
  refine ⟨hw.left.const_mul c, fun z hz ↦ ?_⟩
  have hw_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ w x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦
      hw.left.differentiableAt (hUo.mem_nhds hx)
  have hd1_eq : deriv (fun x ↦ c * w x) =ᶠ[𝓝 z] fun x ↦ c * deriv w x :=
    hw_ev.mono fun x hx ↦ (hx.hasDerivAt.const_mul c).deriv
  have hd1 : deriv (fun x ↦ c * w x) z = c * deriv w z := hd1_eq.eq_of_nhds
  have hd2_diff : DifferentiableAt ℂ (deriv w) z :=
    (hw.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)
  have hd2 : deriv (deriv (fun x ↦ c * w x)) z = c * deriv (deriv w) z := by
    rw [hd1_eq.deriv.eq_of_nhds]
    exact (hd2_diff.hasDerivAt.const_mul c).deriv
  rw [hd2, hd1]
  linear_combination c * hw.right z hz

/-- Difference of two solutions of Heun's equation on an open set `U`. -/
theorem sub {a q α β γ δ : ℂ} {w₁ w₂ : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw₁ : IsHeunSolutionOn a q α β γ δ w₁ U)
    (hw₂ : IsHeunSolutionOn a q α β γ δ w₂ U) :
    IsHeunSolutionOn a q α β γ δ (w₁ - w₂) U :=
  (hw₁.add hUo (hw₂.neg hUo)).congr hUo fun _ _ ↦ rfl

/-- Heun's equation is invariant under exchanging `α` and `β`. -/
theorem swap_alpha_beta {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ w U) :
    IsHeunSolutionOn a q β α γ δ w U := by
  refine ⟨hw.left, fun z hz ↦ ?_⟩
  have h := hw.right z hz
  rwa [heunEps_comm α β γ δ, mul_comm α β] at h

end IsHeunSolutionOn

/-! ### Section 1.3: Four singular points and the accessory parameter -/

/-- **The accessory parameter** (Ronveaux Part A, §1.1, p. 7; Kristensson §4.4.1, p. 56). A
Fuchsian equation with singular points `0, 1, a, ∞` and exponents `{0, 1 - γ}`, `{0, 1 - δ}`,
`{0, 1 - ε}`, `{α, β}` has `w`-coefficient `C₀/z + C₁/(z - 1) + C_a/(z - a)` with
`C₀ + C₁ + C_a = 0` and `C₁ + a C_a = αβ`; it equals Heun's coefficient
`(αβz - q)/(z(z - 1)(z - a))` with `q = -a C₀`, and the map `(C₀, C₁, C_a) ↦ q` is injective on
such triples. -/
theorem heun_accessory_parameter {a α β C₀ C₁ Ca : ℂ} (ha₁ : a ≠ 1)
    (hsum : C₀ + C₁ + Ca = 0) (hinf : C₁ + a * Ca = α * β) :
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ a →
      C₀ / z + C₁ / (z - 1) + Ca / (z - a) = (α * β * z - (-a * C₀)) / (z * (z - 1) * (z - a)))
    ∧ ∀ {D₀ D₁ Da : ℂ}, D₀ + D₁ + Da = 0 → D₁ + a * Da = α * β → D₀ = C₀ →
      D₁ = C₁ ∧ Da = Ca := by
  refine ⟨fun z hz0 hz1' hza' ↦ ?_, fun {D₀ D₁ Da} hDsum hDinf hD0 ↦ ?_⟩
  · have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
    have hza : z - a ≠ 0 := sub_ne_zero.mpr hza'
    field_simp [hz0, hz1, hza]
    linear_combination (z ^ 2 - (a + 1) * z) * hsum + z * hinf
  · have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
    have hDa : Da = Ca := by
      have hmul : (a - 1) * (Da - Ca) = 0 := by
        linear_combination hDinf - hinf - (hDsum - hsum) + hD0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha1')
    have hD1 : D₁ = C₁ := by linear_combination hDsum - hsum - hD0 - hDa
    exact ⟨hD1, hDa⟩

/-- **Negative control for `heun_accessory_parameter`**: without the Fuchs condition
`C₀ + C₁ + C_a = 0`, `∞` is irregular and no `q : ℂ` makes
`C₀/z + C₁/(z - 1) + C_a/(z - a) = (αβz - q)/(z(z - 1)(z - a))` hold identically off
`{0, 1, a}`. -/
theorem heun_accessory_parameter_ne_sum {a α β C₀ C₁ Ca : ℂ} (hsum : C₀ + C₁ + Ca ≠ 0) :
    ¬ ∃ q : ℂ, ∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ a →
      C₀ / z + C₁ / (z - 1) + Ca / (z - a) = (α * β * z - q) / (z * (z - 1) * (z - a)) := by
  rintro ⟨q, hq⟩
  have hex : ∃ z₁ z₂ z₃ : ℂ,
      z₁ ∉ ({0, 1, a} : Finset ℂ) ∧ z₂ ∉ ({0, 1, a} : Finset ℂ) ∧ z₃ ∉ ({0, 1, a} : Finset ℂ) ∧
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ := by
    obtain ⟨z₁, hz1⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset ℂ)
    obtain ⟨z₂, hz2⟩ := Infinite.exists_notMem_finset (insert z₁ ({0, 1, a} : Finset ℂ))
    obtain ⟨z₃, hz3⟩ :=
      Infinite.exists_notMem_finset (insert z₂ (insert z₁ ({0, 1, a} : Finset ℂ)))
    rw [Finset.mem_insert, not_or] at hz2
    rw [Finset.mem_insert, not_or, Finset.mem_insert, not_or] at hz3
    exact ⟨z₁, z₂, z₃, hz1, hz2.right, hz3.right.right,
      Ne.symm hz2.left, Ne.symm hz3.right.left, Ne.symm hz3.left⟩
  rcases hex with ⟨z₁, z₂, z₃, hz1, hz2, hz3, h12, h13, h23⟩
  have hpoly : ∀ z : ℂ, z ∉ ({0, 1, a} : Finset ℂ) →
      (C₀ + C₁ + Ca) * z ^ 2 - (C₀ * (1 + a) + C₁ * a + Ca + α * β) * z + (a * C₀ + q) = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have h0 := hq z hz.left hz.right.left hz.right.right
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz.right.left
    have hza' : z - a ≠ 0 := sub_ne_zero.mpr hz.right.right
    have hmul := congrArg (fun x ↦ z * (z - 1) * (z - a) * x) h0
    have hl : z * (z - 1) * (z - a) * (C₀ / z + C₁ / (z - 1) + Ca / (z - a)) =
        (C₀ + C₁ + Ca) * z ^ 2 - (C₀ * (1 + a) + C₁ * a + Ca) * z + a * C₀ := by
      field_simp [hz.left, hz1', hza']
      ring
    have hr : z * (z - 1) * (z - a) * ((α * β * z - q) / (z * (z - 1) * (z - a))) =
        α * β * z - q := by
      field_simp [hz.left, hz1', hza']
    rw [hl, hr] at hmul
    linear_combination hmul
  have hp1 := hpoly z₁ hz1
  have hp2 := hpoly z₂ hz2
  have hp3 := hpoly z₃ hz3
  have hvan : (C₀ + C₁ + Ca) * ((z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃)) = 0 := by
    linear_combination (z₂ - z₃) * hp1 + (z₃ - z₁) * hp2 + (z₁ - z₂) * hp3
  have hne : (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
  exact hsum ((mul_eq_zero.mp hvan).resolve_right hne)

/-- **Check of 1.1 and 1.3 (Heun's equation and the Fuchs relation)**: for `A = {0, 1, a}` with
`a ∉ {0, 1}`, exponents `{0, 1 - γ}`, `{0, 1 - δ}`, `{0, 1 - ε}` (`ε = heunEps α β γ δ`), and
`{α, β}` at `∞`, the indicial polynomial at `∞` factors as `(X - α)(X - β)` and the total
exponent sum is `2 = #A - 1`. -/
theorem heun_fuchs_relation {a α β γ δ q : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) :
    let A : Finset ℂ := {0, 1, a}
    let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else heunEps α β γ δ
    let B₁ : ℂ → ℂ := fun _ ↦ 0
    let C₁ : ℂ → ℂ := fun c ↦
      if c = 0 then -q / a else if c = 1 then (q - α * β) / (a - 1)
      else (a * α * β - q) / (a * (a - 1))
    let ρ : ℂ → ℂ := fun _ ↦ 0
    let ρ' : ℂ → ℂ := fun c ↦ 1 - A₁ c
    A.card = 3 ∧
      (∑ c ∈ A, C₁ c = 0) ∧
      (∀ c ∈ A, ∀ X : ℂ, X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c)) ∧
      (∀ X : ℂ, X ^ 2 + (1 - ∑ c ∈ A, A₁ c) * X + ∑ c ∈ A, (B₁ c + c * C₁ c) =
        (X - α) * (X - β)) ∧
      ∑ c ∈ A, (ρ c + ρ' c) + (α + β) = (A.card : ℂ) - 1 := by
  intro A A₁ B₁ C₁ ρ ρ'
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  have h01 : (0 : ℂ) ∉ ({1, a} : Finset ℂ) := by simp [ha₀.symm]
  have h1a : (1 : ℂ) ∉ ({a} : Finset ℂ) := by simp [ha₁.symm]
  have hcard : A.card = 3 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h1a, Finset.card_singleton]
  have hsumA1 : ∑ c ∈ A, A₁ c = γ + δ + heunEps α β γ δ := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
    simp [A₁, ha₀, ha₁]
    ring
  have hCsum : ∑ c ∈ A, C₁ c = 0 := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
    simp [C₁, ha₀, ha₁]
    field_simp [ha₀, ha1']
    ring
  have hBC : ∑ c ∈ A, (B₁ c + c * C₁ c) = α * β := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
    simp [B₁, C₁, ha₀, ha₁]
    field_simp [ha₀, ha1']
    ring
  have hρ : ∀ c ∈ A, ∀ X : ℂ, X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c) := by
    intro c _ X
    dsimp only [B₁, ρ, ρ']
    ring
  have hσ : ∀ X : ℂ, X ^ 2 + (1 - ∑ c ∈ A, A₁ c) * X + ∑ c ∈ A, (B₁ c + c * C₁ c) =
      (X - α) * (X - β) := by
    intro X
    rw [hsumA1, hBC, heunEps_add]
    ring
  exact ⟨hcard, hCsum, hρ, hσ, fuchs_relation A₁ B₁ C₁ ρ ρ' α β hρ hσ⟩

private lemma exists_quadratic_roots (b c : ℂ) :
    ∃ r₁ r₂ : ℂ, ∀ X : ℂ, X ^ 2 + b * X + c = (X - r₁) * (X - r₂) := by
  let Δ := b ^ 2 - 4 * c
  let s := Δ ^ (1 / 2 : ℂ)
  have hs : s ^ 2 = Δ := by
    by_cases hΔ : Δ = 0
    · simp [s, hΔ]
    · dsimp only [s]
      rw [sq, ← Complex.cpow_add _ _ hΔ]
      norm_num
  refine ⟨(-b + s) / 2, (-b - s) / 2, fun X ↦ ?_⟩
  linear_combination (1 / 4 : ℂ) * hs

/-- **Gauge reduction of a Fuchsian equation on `{0, 1, a, ∞}` to Heun's equation**: for any
Fuchsian equation with finite singular points `A = {0, 1, a}` (`a ∉ {0, 1}`) and exponents
`{ρ(c), ρ'(c)}` at `c ∈ {0, 1, a}`, writing `w(z) = z^{ρ(0)} (z - 1)^{ρ(1)} (z - a)^{ρ(a)} u(z)`
carries the Fuchsian equation equivalently into `IsHeunSolutionOn a q α β γ δ u U` with
`γ = 1 + ρ(0) - ρ'(0)`, `δ = 1 + ρ(1) - ρ'(1)`, `ε = 1 + ρ(a) - ρ'(a) = heunEps α β γ δ`,
where `{α, β}` are the shifted exponents at `∞` (`{σ + ∑ ρ, σ' + ∑ ρ}`). -/
theorem fuchsian_zero_one_a_to_heun {a : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    (A₁ B₁ C₁ ρ ρ' : ℂ → ℂ) (hCsum : ∑ c ∈ ({0, 1, a} : Finset ℂ), C₁ c = 0)
    (hρ : ∀ c ∈ ({0, 1, a} : Finset ℂ),
      ∀ X : ℂ, X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c))
    {U : Set ℂ} (hUo : IsOpen U)
    (hU : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane) :
    ∃ q α β γ δ : ℂ,
      γ = 1 + ρ 0 - ρ' 0 ∧
      δ = 1 + ρ 1 - ρ' 1 ∧
      heunEps α β γ δ = 1 + ρ a - ρ' a ∧
      ∀ {u : ℂ → ℂ}, DifferentiableOn ℂ u U →
        let w : ℂ → ℂ := fun z ↦ z ^ ρ 0 * (z - 1) ^ ρ 1 * (z - a) ^ ρ a * u z
        DifferentiableOn ℂ w U ∧
          ((∀ z ∈ U,
              deriv (deriv w) z +
                (∑ c ∈ ({0, 1, a} : Finset ℂ), A₁ c / (z - c)) * deriv w z +
                (∑ c ∈ ({0, 1, a} : Finset ℂ), (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) ↔
            IsHeunSolutionOn a q α β γ δ u U) := by
  let A : Finset ℂ := {0, 1, a}
  have h01 : (0 : ℂ) ∉ ({1, a} : Finset ℂ) := by simp [ha₀.symm]
  have h1a : (1 : ℂ) ∉ ({a} : Finset ℂ) := by simp [ha₁.symm]
  have h0A : (0 : ℂ) ∈ A := by simp [A]
  have h1A : (1 : ℂ) ∈ A := by simp [A]
  have haA : a ∈ A := by simp [A]
  let A₁' : ℂ → ℂ := fun j ↦ A₁ j + 2 * ρ j
  let B₁' : ℂ → ℂ := fun j ↦ B₁ j + A₁ j * ρ j + ρ j * (ρ j - 1)
  let C₁' : ℂ → ℂ := fun j ↦
    C₁ j + ∑ k ∈ A.erase j, (A₁ j * ρ k + ρ j * A₁ k + 2 * ρ j * ρ k) / (j - k)
  have hA1_root : ∀ c ∈ A, A₁ c = 1 - (ρ c + ρ' c) ∧ B₁ c = ρ c * ρ' c := by
    intro c hc
    have h0 := hρ c hc 0
    have h1 := hρ c hc 1
    exact ⟨by linear_combination h1 - h0, by linear_combination h0⟩
  have hA1' : ∀ c ∈ A, A₁' c = 1 + ρ c - ρ' c := fun c hc ↦ by
    rcases hA1_root c hc with ⟨hA, _⟩
    dsimp only [A₁']
    rw [hA]
    ring
  have hB1' : ∀ c ∈ A, B₁' c = 0 := fun c hc ↦ by
    rcases hA1_root c hc with ⟨hA, hB⟩
    dsimp only [B₁']
    rw [hA, hB]
    ring
  have hCsum' : ∑ c ∈ A, C₁' c = 0 := by
    let dummy : Set ℂ := ∅
    have hdum : ∀ z ∈ dummy, ∀ c ∈ A, z - c ∈ slitPlane := fun _ h ↦ False.elim h
    exact (fuchsian_mul_cpow_prod A₁ B₁ C₁ ρ hCsum isOpen_empty hdum
      (differentiableOn_const 0)).right.left
  have hC01a : C₁' 0 + C₁' 1 + C₁' a = 0 := by
    have hs := hCsum'
    dsimp only [A] at hs
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton] at hs
    linear_combination hs
  obtain ⟨α, β, hinf⟩ := exists_quadratic_roots (1 - (A₁' 0 + A₁' 1 + A₁' a)) (C₁' 1 + a * C₁' a)
  have hαβ_sum : α + β = A₁' 0 + A₁' 1 + A₁' a - 1 := by
    have h0 := hinf 0
    have h1 := hinf 1
    linear_combination h1 - h0
  have hαβ_mul : α * β = C₁' 1 + a * C₁' a := by
    have h0 := hinf 0
    linear_combination -h0
  let γ := A₁' 0
  let δ := A₁' 1
  let ε := A₁' a
  have hε : heunEps α β γ δ = ε := by
    dsimp only [heunEps, γ, δ, ε]
    linear_combination hαβ_sum
  refine ⟨-a * C₁' 0, α, β, γ, δ, hA1' 0 h0A, hA1' 1 h1A, hε.trans (hA1' a haA), ?_⟩
  intro u hu w
  have hUA : ∀ z ∈ U, ∀ c ∈ A, z - c ∈ slitPlane := by
    intro z hz c hc
    rcases hU z hz with ⟨hz0, hz1, hza⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · simpa using hz0
    · exact hz1
    · exact hza
  have hprod := fuchsian_mul_cpow_prod A₁ B₁ C₁ ρ hCsum hUo hUA hu
  rcases hprod with ⟨hw_diff', _, _, hiff⟩
  have hPeq : ∀ z : ℂ, (∏ c ∈ A, (z - c) ^ ρ c) * u z = w z := fun z ↦ by
    dsimp only [A, w]
    rw [Finset.prod_insert h01, Finset.prod_insert h1a, Finset.prod_singleton, sub_zero]
    ring
  have hw_diff : DifferentiableOn ℂ w U := hw_diff'.congr fun z _ ↦ (hPeq z).symm
  refine ⟨hw_diff, ?_⟩
  have hode_eq : (∀ z ∈ U, deriv (deriv w) z +
        (∑ c ∈ A, A₁ c / (z - c)) * deriv w z +
        (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) ↔
      ∀ z ∈ U, deriv (deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ ρ c) * u x)) z +
        (∑ c ∈ A, A₁ c / (z - c)) * deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ ρ c) * u x) z +
        (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) *
          ((∏ c ∈ A, (z - c) ^ ρ c) * u z) = 0 := by
    refine forall₂_congr fun z hz ↦ ?_
    have hev : (fun x ↦ (∏ c ∈ A, (x - c) ^ ρ c) * u x) =ᶠ[𝓝 z] w :=
      Filter.eventually_of_mem (hUo.mem_nhds hz) fun x _ ↦ hPeq x
    have hd1 : deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ ρ c) * u x) =ᶠ[𝓝 z] deriv w := hev.deriv
    have hd2 : deriv (deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ ρ c) * u x)) z = deriv (deriv w) z :=
      hd1.deriv.eq_of_nhds
    rw [hd2, hd1.eq_of_nhds, hPeq z]
  rw [hode_eq, hiff]
  have hacc := (heun_accessory_parameter ha₁ hC01a hαβ_mul.symm).left
  dsimp only [C₁'] at hacc
  refine ⟨fun h ↦ ⟨hu, fun z hz ↦ ?_⟩, fun h z hz ↦ ?_⟩
  · have hz_eq := h z hz
    dsimp only at hz_eq
    rcases hU z hz with ⟨hz0, hz1, hza⟩
    have hz0' : z ≠ 0 := slitPlane_ne_zero hz0
    have hz1' : z ≠ 1 := sub_ne_zero.mp (slitPlane_ne_zero hz1)
    have hza' : z ≠ a := sub_ne_zero.mp (slitPlane_ne_zero hza)
    have hf_eq : ∑ c ∈ A, (A₁ c + 2 * ρ c) / (z - c) =
        γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a) := by
      dsimp only [A]
      rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero, hε]
      dsimp only [γ, δ, ε, A₁']
      ring
    have hg_eq : ∑ c ∈ A, ((B₁ c + A₁ c * ρ c + ρ c * (ρ c - 1)) / (z - c) ^ 2 +
          (C₁ c + ∑ k ∈ A.erase c, (A₁ c * ρ k + ρ c * A₁ k + 2 * ρ c * ρ k) / (c - k)) /
            (z - c)) =
        (α * β * z - (-a * C₁' 0)) / (z * (z - 1) * (z - a)) := by
      dsimp only [A]
      rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
      have hb0 := hB1' 0 h0A
      have hb1 := hB1' 1 h1A
      have hba := hB1' a haA
      dsimp only [B₁'] at hb0 hb1 hba
      rw [hb0, hb1, hba, zero_div, zero_div, zero_div, zero_add, zero_add, zero_add, sub_zero]
      have ha_acc := hacc z hz0' hz1' hza'
      dsimp only [A] at ha_acc
      linear_combination ha_acc
    rwa [hf_eq, hg_eq] at hz_eq
  · have hz_eq := h.right z hz
    dsimp only
    rcases hU z hz with ⟨hz0, hz1, hza⟩
    have hz0' : z ≠ 0 := slitPlane_ne_zero hz0
    have hz1' : z ≠ 1 := sub_ne_zero.mp (slitPlane_ne_zero hz1)
    have hza' : z ≠ a := sub_ne_zero.mp (slitPlane_ne_zero hza)
    have hf_eq : ∑ c ∈ A, (A₁ c + 2 * ρ c) / (z - c) =
        γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a) := by
      dsimp only [A]
      rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero, hε]
      dsimp only [γ, δ, ε, A₁']
      ring
    have hg_eq : ∑ c ∈ A, ((B₁ c + A₁ c * ρ c + ρ c * (ρ c - 1)) / (z - c) ^ 2 +
          (C₁ c + ∑ k ∈ A.erase c, (A₁ c * ρ k + ρ c * A₁ k + 2 * ρ c * ρ k) / (c - k)) /
            (z - c)) =
        (α * β * z - (-a * C₁' 0)) / (z * (z - 1) * (z - a)) := by
      dsimp only [A]
      rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
      have hb0 := hB1' 0 h0A
      have hb1 := hB1' 1 h1A
      have hba := hB1' a haA
      dsimp only [B₁'] at hb0 hb1 hba
      rw [hb0, hb1, hba, zero_div, zero_div, zero_div, zero_add, zero_add, zero_add, sub_zero]
      have ha_acc := hacc z hz0' hz1' hza'
      dsimp only [A] at ha_acc
      linear_combination ha_acc
    rwa [hf_eq, hg_eq]

/-- **Reduction of a Fuchsian equation with three finite singular points `{p₀, p₁, p₃}` and `∞`
to Heun's equation**: sending `(p₀, p₁, p₃)` to `(0, 1, a)` via `T(ζ) = (p₁ - p₀) ζ + p₀`
(`a = (p₃ - p₀) / (p₁ - p₀) ∉ {0, 1}`) and factoring out `ζ^{ρ₀} (ζ - 1)^{μ} (ζ - a)^{ν}`
transforms every solution `w` on `T '' U` into a solution `u` of Heun's equation on `U`. -/
theorem fuchsian_three_finite_to_heun {p₀ p₁ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp03 : p₀ ≠ p₃) (hp13 : p₁ ≠ p₃)
    (A₁ B₁ C₁ : ℂ → ℂ) (hCsum : ∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), C₁ c = 0)
    {U : Set ℂ} (hUo : IsOpen U)
    (hU : ∀ ζ ∈ U, ζ ∈ slitPlane ∧ ζ - 1 ∈ slitPlane ∧
      ζ - (p₃ - p₀) / (p₁ - p₀) ∈ slitPlane) :
    let a : ℂ := (p₃ - p₀) / (p₁ - p₀)
    let T : ℂ → ℂ := fun ζ ↦ (p₁ - p₀) * ζ + p₀
    ∃ q α β γ δ ρ₀ μ ν : ℂ, a ≠ 0 ∧ a ≠ 1 ∧
      ∀ {w : ℂ → ℂ}, DifferentiableOn ℂ w (T '' U) →
        (∀ z ∈ T '' U,
          deriv (deriv w) z +
            (∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), A₁ c / (z - c)) * deriv w z +
            (∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) →
        let u : ℂ → ℂ := fun ζ ↦ ζ ^ (-ρ₀) * (ζ - 1) ^ (-μ) * (ζ - a) ^ (-ν) * w (T ζ)
        IsHeunSolutionOn a q α β γ δ u U ∧
          ∀ ζ ∈ U, w (T ζ) = ζ ^ ρ₀ * (ζ - 1) ^ μ * (ζ - a) ^ ν * u ζ := by
  intro a T
  have h10 : p₁ - p₀ ≠ 0 := sub_ne_zero.mpr hp01.symm
  have ha0 : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp03.symm) h10
  have ha1 : a ≠ 1 := by
    intro h
    dsimp only [a] at h
    rw [div_eq_one_iff_eq h10] at h
    exact hp13 (by linear_combination -h)
  have hD : (p₁ - p₀) * 1 - p₀ * 0 ≠ 0 := by simpa using h10
  have hmob := fuchsian_comp_mobius A₁ B₁ C₁ hCsum (k := p₁ - p₀) (l := p₀) (m := 0) (n := 1) hD
  rcases hmob with ⟨hCsum', _, _, hpt⟩
  have hS : ({p₀, p₁, p₃} : Finset ℂ).filter (fun c ↦ (p₁ - p₀) - 0 * c ≠ 0) = {p₀, p₁, p₃} := by
    ext c
    simp [h10]
  have hi0 : (1 * p₀ - p₀) / ((p₁ - p₀) - 0 * p₀) = 0 := by simp
  have hi1 : (1 * p₁ - p₀) / ((p₁ - p₀) - 0 * p₁) = 1 := by
    simp [div_self h10]
  have hia : (1 * p₃ - p₀) / ((p₁ - p₀) - 0 * p₃) = a := by simp [a]
  dsimp only at hCsum' hpt
  simp only [↓reduceIte, hS, Finset.image_insert, Finset.image_singleton, hi0, hi1, hia]
    at hCsum' hpt
  have hCsum01a : ∑ c ∈ ({0, 1, a} : Finset ℂ),
      (if (0 : ℂ) * c + 1 = 0 then
        ∑ x ∈ ({p₀, p₁, p₃} : Finset ℂ),
          (2 * 0 * ((p₁ - p₀) - 0 * x) * B₁ x - ((p₁ - p₀) - 0 * x) ^ 2 * C₁ x) /
            ((p₁ - p₀) * 1 - p₀ * 0)
      else (-2 * 0 * ((p₁ - p₀) - 0 * (((p₁ - p₀) * c + p₀) / (0 * c + 1))) *
          B₁ (((p₁ - p₀) * c + p₀) / (0 * c + 1)) +
        ((p₁ - p₀) - 0 * (((p₁ - p₀) * c + p₀) / (0 * c + 1))) ^ 2 *
          C₁ (((p₁ - p₀) * c + p₀) / (0 * c + 1))) / ((p₁ - p₀) * 1 - p₀ * 0)) = 0 := hCsum'
  let Af := fun c ↦ if (0 : ℂ) * c + 1 = 0 then 2 - ∑ x ∈ ({p₀, p₁, p₃} : Finset ℂ), A₁ x
    else A₁ (((p₁ - p₀) * c + p₀) / (0 * c + 1))
  let Bf := fun c ↦ if (0 : ℂ) * c + 1 = 0 then ∑ x ∈ ({p₀, p₁, p₃} : Finset ℂ), (B₁ x + x * C₁ x)
    else B₁ (((p₁ - p₀) * c + p₀) / (0 * c + 1))
  let Cf := fun c ↦
    if (0 : ℂ) * c + 1 = 0 then
      ∑ x ∈ ({p₀, p₁, p₃} : Finset ℂ),
        (2 * 0 * ((p₁ - p₀) - 0 * x) * B₁ x - ((p₁ - p₀) - 0 * x) ^ 2 * C₁ x) /
          ((p₁ - p₀) * 1 - p₀ * 0)
    else (-2 * 0 * ((p₁ - p₀) - 0 * (((p₁ - p₀) * c + p₀) / (0 * c + 1))) *
        B₁ (((p₁ - p₀) * c + p₀) / (0 * c + 1)) +
      ((p₁ - p₀) - 0 * (((p₁ - p₀) * c + p₀) / (0 * c + 1))) ^ 2 *
        C₁ (((p₁ - p₀) * c + p₀) / (0 * c + 1))) / ((p₁ - p₀) * 1 - p₀ * 0)
  have hroots : ∀ c : ℂ, ∃ r₁ r₂ : ℂ,
      ∀ X : ℂ, X ^ 2 + (Af c - 1) * X + Bf c = (X - r₁) * (X - r₂) :=
    fun c ↦ exists_quadratic_roots (Af c - 1) (Bf c)
  choose ρ ρ' hρ_all using hroots
  obtain ⟨q, α, β, γ, δ, _, _, _, hred⟩ :=
    fuchsian_zero_one_a_to_heun ha0 ha1 Af Bf Cf ρ ρ' hCsum01a (fun c _ ↦ hρ_all c) hUo hU
  refine ⟨q, α, β, γ, δ, ρ 0, ρ 1, ρ a, ha0, ha1, ?_⟩
  intro w hw hode u
  have hT_eq : (fun ζ ↦ ((p₁ - p₀) * ζ + p₀) / ((0 : ℂ) * ζ + 1)) = T := by
    ext ζ; simp [T]
  have hm : ∀ ζ ∈ U, (0 : ℂ) * ζ + 1 ≠ 0 := fun _ _ ↦ by simp
  have hw' : DifferentiableOn ℂ w ((fun ζ ↦ ((p₁ - p₀) * ζ + p₀) / ((0 : ℂ) * ζ + 1)) '' U) := by
    rwa [hT_eq]
  have hmob_ode := ode_comp_mobius_iff
    (f := fun z ↦ ∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), A₁ c / (z - c))
    (g := fun z ↦ ∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)))
    hD hUo hm hw'
  rcases hmob_ode with ⟨hv_diff, hv_iff⟩
  have hu_diff : DifferentiableOn ℂ u U := by
    have hP_diff : DifferentiableOn ℂ
        (fun ζ ↦ ζ ^ (-ρ 0) * (ζ - 1) ^ (-ρ 1) * (ζ - a) ^ (-ρ a)) U := by
      refine (((DifferentiableOn.cpow (differentiableOn_id) (differentiableOn_const _) ?_).mul
        (DifferentiableOn.cpow (differentiableOn_id.sub (differentiableOn_const 1))
          (differentiableOn_const _) ?_)).mul
        (DifferentiableOn.cpow (differentiableOn_id.sub (differentiableOn_const a))
          (differentiableOn_const _) ?_))
      · intro ζ hζ; exact (hU ζ hζ).left
      · intro ζ hζ; exact (hU ζ hζ).right.left
      · intro ζ hζ; exact (hU ζ hζ).right.right
    have hv_diff' : DifferentiableOn ℂ (fun ζ ↦ w (T ζ)) U := by
      simpa [hT_eq] using hv_diff
    exact hP_diff.mul hv_diff'
  have hTx : ∀ x : ℂ, ((p₁ - p₀) * x + p₀) / ((0 : ℂ) * x + 1) = T x :=
    fun x ↦ congrFun hT_eq x
  have hback : ∀ ζ ∈ U, ζ ^ ρ 0 * (ζ - 1) ^ ρ 1 * (ζ - a) ^ ρ a * u ζ = w (T ζ) := by
    intro ζ hζ
    rcases hU ζ hζ with ⟨hz0, hz1, hza⟩
    have h0 : ζ ≠ 0 := slitPlane_ne_zero hz0
    have h1 : ζ - 1 ≠ 0 := slitPlane_ne_zero hz1
    have ha' : ζ - a ≠ 0 := slitPlane_ne_zero hza
    dsimp only [u]
    calc ζ ^ ρ 0 * (ζ - 1) ^ ρ 1 * (ζ - a) ^ ρ a *
          (ζ ^ (-ρ 0) * (ζ - 1) ^ (-ρ 1) * (ζ - a) ^ (-ρ a) * w (T ζ))
        = (ζ ^ ρ 0 * ζ ^ (-ρ 0)) * ((ζ - 1) ^ ρ 1 * (ζ - 1) ^ (-ρ 1)) *
            ((ζ - a) ^ ρ a * (ζ - a) ^ (-ρ a)) * w (T ζ) := by ring
      _ = 1 * 1 * 1 * w (T ζ) := by
          rw [← Complex.cpow_add _ _ h0, add_neg_cancel, Complex.cpow_zero,
            ← Complex.cpow_add _ _ h1, add_neg_cancel, Complex.cpow_zero,
            ← Complex.cpow_add _ _ ha', add_neg_cancel, Complex.cpow_zero]
      _ = w (T ζ) := by ring
  refine ⟨?_, fun ζ hζ ↦ (hback ζ hζ).symm⟩
  rcases hred hu_diff with ⟨_, hheun⟩
  refine hheun.mp fun ζ hζ ↦ ?_
  have hev : (fun x ↦ x ^ ρ 0 * (x - 1) ^ ρ 1 * (x - a) ^ ρ a * u x) =ᶠ[𝓝 ζ] fun x ↦ w (T x) :=
    Filter.eventually_of_mem (hUo.mem_nhds hζ) hback
  have hd1 := hev.deriv
  have hd2 := hd1.deriv
  dsimp only
  rw [hd2.eq_of_nhds, hd1.eq_of_nhds, hback ζ hζ]
  have hveq : ∀ x ∈ U,
      deriv (deriv (fun y ↦ w (T y))) x +
        (∑ c ∈ ({0, 1, a} : Finset ℂ), Af c / (x - c)) * deriv (fun y ↦ w (T y)) x +
        (∑ c ∈ ({0, 1, a} : Finset ℂ), (Bf c / (x - c) ^ 2 + Cf c / (x - c))) * w (T x) = 0 := by
    intro x hx
    have hxnotin : x ∉ ({0, 1, a} : Finset ℂ) := by
      rcases hU x hx with ⟨hx0, hx1, hxa⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨slitPlane_ne_zero hx0, sub_ne_zero.mp (slitPlane_ne_zero hx1),
        sub_ne_zero.mp (slitPlane_ne_zero hxa)⟩
    rcases hpt x hxnotin with ⟨_, _, hfx, hgx⟩
    have hvx := (hv_iff.mpr fun y hy ↦ by
      dsimp only; rw [hTx y]; exact hode (T y) (Set.mem_image_of_mem T hy)) x hx
    dsimp only at hvx
    simp only [hTx] at hvx hfx hgx
    rw [hfx, hgx] at hvx
    dsimp only [Af, Bf, Cf]
    simp only [hTx]
    exact hvx
  exact hveq ζ hζ

/-- **Reduction of a general four-point Fuchsian equation `{p₀, p₁, p₂, p₃}` (`∞` ordinary) to
Heun's equation** (Ronveaux Part A, §2.3, (2.3.3)–(2.3.5), p. 19): the Möbius transformation
sending `(p₀, p₁, p₂, p₃)` to `(0, 1, ∞, a)` with cross-ratio
`a = ((p₃ - p₀)(p₁ - p₂)) / ((p₀ - p₁)(p₂ - p₃)) ∉ {0, 1}` together with a power-product gauge
factor `ζ^{λ} (ζ - 1)^{μ} (ζ - a)^{ν}` carries every solution `w` on `T '' U` into a solution
`u` of Heun's equation on `U`. -/
theorem fuchsian_four_singular_points_to_heun {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (A₁ B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), C₁ c = 0)
    (hinfA : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c = 2)
    (hinfB : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (B₁ c + c * C₁ c) = 0)
    (hinfC : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (2 * c * B₁ c + c ^ 2 * C₁ c) = 0)
    {U : Set ℂ} (hUo : IsOpen U)
    (hUm : ∀ ζ ∈ U, (p₀ - p₁) * ζ + (p₁ - p₂) ≠ 0)
    (hU : ∀ ζ ∈ U, ζ ∈ slitPlane ∧ ζ - 1 ∈ slitPlane ∧
      ζ - ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃)) ∈ slitPlane) :
    let a : ℂ := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
    let T : ℂ → ℂ := fun ζ ↦
      (p₂ * (p₀ - p₁) * ζ + p₀ * (p₁ - p₂)) / ((p₀ - p₁) * ζ + (p₁ - p₂))
    ∃ q α β γ δ ρ₀ μ ν : ℂ, a ≠ 0 ∧ a ≠ 1 ∧
      ∀ {w : ℂ → ℂ}, DifferentiableOn ℂ w (T '' U) →
        (∀ z ∈ T '' U,
          deriv (deriv w) z +
            (∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c / (z - c)) * deriv w z +
            (∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ),
              (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) →
        let u : ℂ → ℂ := fun ζ ↦ ζ ^ (-ρ₀) * (ζ - 1) ^ (-μ) * (ζ - a) ^ (-ν) * w (T ζ)
        IsHeunSolutionOn a q α β γ δ u U ∧
          ∀ ζ ∈ U, w (T ζ) = ζ ^ ρ₀ * (ζ - 1) ^ μ * (ζ - a) ^ ν * u ζ := by
  intro a T
  let k := p₂ * (p₀ - p₁)
  let l := p₀ * (p₁ - p₂)
  let m := p₀ - p₁
  let n := p₁ - p₂
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hp01
  have hn0 : n ≠ 0 := sub_ne_zero.mpr hp12
  have hp20 : p₂ ≠ p₀ := hp02.symm
  have hp23' : p₂ - p₃ ≠ 0 := sub_ne_zero.mpr hp23
  have hD : k * n - l * m ≠ 0 := by
    have hDeq : k * n - l * m = (p₀ - p₁) * (p₁ - p₂) * (p₂ - p₀) := by
      dsimp only [k, l, m, n]
      ring
    rw [hDeq]
    exact mul_ne_zero (mul_ne_zero hm0 hn0) (sub_ne_zero.mpr hp20)
  have ha0 : a ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp03.symm) hn0)
    (mul_ne_zero hm0 hp23')
  have ha1 : a ≠ 1 := by
    intro h
    dsimp only [a] at h
    rw [div_eq_one_iff_eq (mul_ne_zero hm0 hp23')] at h
    have hfac : (p₃ - p₁) * (p₀ - p₂) = 0 := by linear_combination h
    exact absurd (mul_eq_zero.mp hfac) (by simp [sub_ne_zero.mpr hp13.symm, sub_ne_zero.mpr hp02])
  have hmob := fuchsian_comp_mobius A₁ B₁ C₁ hCsum (k := k) (l := l) (m := m) (n := n) hD
  rcases hmob with ⟨hCsum', _, hinf0, hpt⟩
  have hkm0 : k - m * p₀ ≠ 0 := by
    have heq : k - m * p₀ = (p₀ - p₁) * (p₂ - p₀) := by dsimp only [k, m]; ring
    rw [heq]; exact mul_ne_zero hm0 (sub_ne_zero.mpr hp20)
  have hkm1 : k - m * p₁ ≠ 0 := by
    have heq : k - m * p₁ = (p₀ - p₁) * (p₂ - p₁) := by dsimp only [k, m]; ring
    rw [heq]; exact mul_ne_zero hm0 (sub_ne_zero.mpr hp12.symm)
  have hkm2 : k - m * p₂ = 0 := by dsimp only [k, m]; ring
  have hkm3 : k - m * p₃ ≠ 0 := by
    have heq : k - m * p₃ = (p₀ - p₁) * (p₂ - p₃) := by dsimp only [k, m]; ring
    rw [heq]; exact mul_ne_zero hm0 hp23'
  have hS : ({p₀, p₁, p₂, p₃} : Finset ℂ).filter (fun c ↦ k - m * c ≠ 0) = {p₀, p₁, p₃} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc | hc | hc | hc, hne⟩
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact absurd (hc ▸ hkm2) hne
      · exact Or.inr (Or.inr hc)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hkm0⟩
      · exact ⟨Or.inr (Or.inl rfl), hkm1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hkm3⟩
  let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
  have hi0 : invT p₀ = 0 := by
    have hnum : n * p₀ - l = 0 := by dsimp only [n, l]; ring
    dsimp only [invT]
    rw [hnum, zero_div]
  have hi1 : invT p₁ = 1 := by
    dsimp only [invT, k, l, m, n]
    rw [div_eq_one_iff_eq hkm1]
    ring
  have hia : invT p₃ = a := by
    dsimp only [invT, a, k, l, m, n]
    field_simp [hm0, hp23']
  have hAfin : (({p₀, p₁, p₂, p₃} : Finset ℂ).filter (fun c ↦ k - m * c ≠ 0)).image invT =
      {0, 1, a} := by
    rw [hS, Finset.image_insert, Finset.image_insert, Finset.image_singleton, hi0, hi1, hia]
  have hm_n_notin : -n / m ∉ ({0, 1, a} : Finset ℂ) := by
    intro hmem
    have hmn' : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | ha
    · rw [h0] at hmn'
      have h12 : p₁ - p₂ = 0 := by linear_combination hmn'
      exact hp12 (sub_eq_zero.mp h12)
    · rw [h1] at hmn'
      have h02 : p₀ - p₂ = 0 := by linear_combination hmn'
      exact hp02 (sub_eq_zero.mp h02)
    · rw [ha] at hmn'
      dsimp only [m, n, a] at hmn'
      have heq : (p₀ - p₁) * ((p₃ - p₀) * (p₁ - p₂) / ((p₀ - p₁) * (p₂ - p₃))) + (p₁ - p₂) = 0 :=
        hmn'
      have hnum : (p₁ - p₂) * (p₂ - p₀) = 0 := by
        have hm := congrArg (fun x ↦ ((p₀ - p₁) * (p₂ - p₃)) * x) heq
        have hl : (p₀ - p₁) * (p₂ - p₃) *
              ((p₀ - p₁) * ((p₃ - p₀) * (p₁ - p₂) / ((p₀ - p₁) * (p₂ - p₃))) + (p₁ - p₂)) =
            (p₀ - p₁) * ((p₁ - p₂) * (p₂ - p₀)) := by
          field_simp [hm0, hp23']; ring
        rw [hl, mul_zero] at hm
        exact (mul_eq_zero.mp hm).resolve_left hm0
      exact hp12 (sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right (sub_ne_zero.mpr hp20)))
  rcases hinf0 hm0 with ⟨hA0_val, hB0_val, hC0_val⟩
  have hA0 : 2 - ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c = 0 := by rw [hinfA, sub_self]
  let Af : ℂ → ℂ := fun c' ↦
    if m * c' + n = 0 then 2 - ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c
    else A₁ ((k * c' + l) / (m * c' + n))
  let Bf : ℂ → ℂ := fun c' ↦
    if m * c' + n = 0 then ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (B₁ c + c * C₁ c)
    else B₁ ((k * c' + l) / (m * c' + n))
  let Cf : ℂ → ℂ := fun c' ↦
    if m * c' + n = 0 then
      ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ),
        (2 * m * (k - m * c) * B₁ c - (k - m * c) ^ 2 * C₁ c) / (k * n - l * m)
    else
      (-2 * m * (k - m * ((k * c' + l) / (m * c' + n))) * B₁ ((k * c' + l) / (m * c' + n)) +
        (k - m * ((k * c' + l) / (m * c' + n))) ^ 2 * C₁ ((k * c' + l) / (m * c' + n))) /
        (k * n - l * m)
  have hCf0 : Cf (-n / m) = 0 := by
    dsimp only [Cf]
    dsimp only at hC0_val
    rw [hC0_val, hinfB, hinfC]
    ring
  dsimp only at hCsum' hA0_val hB0_val hC0_val hpt
  dsimp only [invT] at hAfin
  simp only [hm0, ↓reduceIte, hAfin] at hCsum' hpt
  rw [Finset.sum_insert hm_n_notin] at hCsum'
  dsimp only [Cf] at hCf0
  rw [hCf0, zero_add] at hCsum'
  have hroots : ∀ c : ℂ, ∃ r₁ r₂ : ℂ,
      ∀ X : ℂ, X ^ 2 + (Af c - 1) * X + Bf c = (X - r₁) * (X - r₂) :=
    fun c ↦ exists_quadratic_roots (Af c - 1) (Bf c)
  choose ρ ρ' hρ_all using hroots
  obtain ⟨q, α, β, γ, δ, _, _, _, hred⟩ :=
    fuchsian_zero_one_a_to_heun ha0 ha1 Af Bf Cf ρ ρ' hCsum' (fun c _ ↦ hρ_all c) hUo hU
  refine ⟨q, α, β, γ, δ, ρ 0, ρ 1, ρ a, ha0, ha1, ?_⟩
  intro w hw hode u
  have hm : ∀ ζ ∈ U, m * ζ + n ≠ 0 := hUm
  have hw' : DifferentiableOn ℂ w ((fun ζ ↦ (k * ζ + l) / (m * ζ + n)) '' U) := hw
  have hmob_ode := ode_comp_mobius_iff
    (f := fun z ↦ ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c / (z - c))
    (g := fun z ↦ ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)))
    hD hUo hm hw'
  rcases hmob_ode with ⟨hv_diff, hv_iff⟩
  have hu_diff : DifferentiableOn ℂ u U := by
    have hP_diff : DifferentiableOn ℂ
        (fun ζ ↦ ζ ^ (-ρ 0) * (ζ - 1) ^ (-ρ 1) * (ζ - a) ^ (-ρ a)) U := by
      refine (((DifferentiableOn.cpow (differentiableOn_id) (differentiableOn_const _) ?_).mul
        (DifferentiableOn.cpow (differentiableOn_id.sub (differentiableOn_const 1))
          (differentiableOn_const _) ?_)).mul
        (DifferentiableOn.cpow (differentiableOn_id.sub (differentiableOn_const a))
          (differentiableOn_const _) ?_))
      · intro ζ hζ; exact (hU ζ hζ).left
      · intro ζ hζ; exact (hU ζ hζ).right.left
      · intro ζ hζ; exact (hU ζ hζ).right.right
    exact hP_diff.mul hv_diff
  have hback : ∀ ζ ∈ U, ζ ^ ρ 0 * (ζ - 1) ^ ρ 1 * (ζ - a) ^ ρ a * u ζ = w (T ζ) := by
    intro ζ hζ
    rcases hU ζ hζ with ⟨hz0, hz1, hza⟩
    have h0 : ζ ≠ 0 := slitPlane_ne_zero hz0
    have h1 : ζ - 1 ≠ 0 := slitPlane_ne_zero hz1
    have ha' : ζ - a ≠ 0 := slitPlane_ne_zero hza
    dsimp only [u]
    calc ζ ^ ρ 0 * (ζ - 1) ^ ρ 1 * (ζ - a) ^ ρ a *
          (ζ ^ (-ρ 0) * (ζ - 1) ^ (-ρ 1) * (ζ - a) ^ (-ρ a) * w (T ζ))
        = (ζ ^ ρ 0 * ζ ^ (-ρ 0)) * ((ζ - 1) ^ ρ 1 * (ζ - 1) ^ (-ρ 1)) *
            ((ζ - a) ^ ρ a * (ζ - a) ^ (-ρ a)) * w (T ζ) := by ring
      _ = 1 * 1 * 1 * w (T ζ) := by
          rw [← Complex.cpow_add _ _ h0, add_neg_cancel, Complex.cpow_zero,
            ← Complex.cpow_add _ _ h1, add_neg_cancel, Complex.cpow_zero,
            ← Complex.cpow_add _ _ ha', add_neg_cancel, Complex.cpow_zero]
      _ = w (T ζ) := by ring
  refine ⟨?_, fun ζ hζ ↦ (hback ζ hζ).symm⟩
  rcases hred hu_diff with ⟨_, hheun⟩
  refine hheun.mp fun ζ hζ ↦ ?_
  have hev : (fun x ↦ x ^ ρ 0 * (x - 1) ^ ρ 1 * (x - a) ^ ρ a * u x) =ᶠ[𝓝 ζ] fun x ↦ w (T x) :=
    Filter.eventually_of_mem (hUo.mem_nhds hζ) hback
  have hd1 := hev.deriv
  have hd2 := hd1.deriv
  dsimp only
  rw [hd2.eq_of_nhds, hd1.eq_of_nhds, hback ζ hζ]
  have hveq : ∀ x ∈ U,
      deriv (deriv (fun y ↦ w (T y))) x +
        (∑ c ∈ ({0, 1, a} : Finset ℂ), Af c / (x - c)) * deriv (fun y ↦ w (T y)) x +
        (∑ c ∈ ({0, 1, a} : Finset ℂ), (Bf c / (x - c) ^ 2 + Cf c / (x - c))) * w (T x) = 0 := by
    intro x hx
    have hxnotin : x ∉ insert (-n / m) ({0, 1, a} : Finset ℂ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h0 ↦ ?_, ?_, ?_, ?_⟩
      · have hmx : m * x + n = 0 := by rw [h0]; field_simp [hm0]; ring
        exact hUm x hx hmx
      · exact slitPlane_ne_zero (hU x hx).left
      · exact sub_ne_zero.mp (slitPlane_ne_zero (hU x hx).right.left)
      · exact sub_ne_zero.mp (slitPlane_ne_zero (hU x hx).right.right)
    rcases hpt x hxnotin with ⟨_, _, hfx, hgx⟩
    have hvx := (hv_iff.mpr fun y hy ↦ hode (T y) (Set.mem_image_of_mem _ hy)) x hx
    dsimp only at hvx
    rw [Finset.sum_insert hm_n_notin] at hfx hgx
    have hAf0 : Af (-n / m) = 0 := by
      have hmn' : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
      dsimp only [Af]
      simp only [hmn', ↓reduceIte]
      exact hA0
    have hBf0 : Bf (-n / m) = 0 := by
      have hmn' : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
      dsimp only [Bf]
      simp only [hmn', ↓reduceIte]
      exact hinfB
    dsimp only [Af] at hAf0
    dsimp only [Bf] at hBf0
    rw [hAf0, zero_div, zero_add] at hfx
    rw [hBf0, hCf0, zero_div, zero_div, zero_add, zero_add] at hgx
    rw [hfx, hgx] at hvx
    exact hvx
  exact hveq ζ hζ

/-! ### Section 1.4: The normal form -/

/-- **The normal form of Heun's equation** (DLMF 31.2.2–31.2.4; Ronveaux Part A, §2.3). On an
open set `U` where `z`, `z - 1`, `z - a` lie in the slit plane,
`w = z^{-γ/2} (z - 1)^{-δ/2} (z - a)^{-ε/2} W` solves Heun's equation if and only if
`W'' = (A/z + B/(z - 1) + C/(z - a) + D/z² + E/(z - 1)² + F/(z - a)²) W`, with the
coefficients of DLMF 31.2.4; and `A + B + C = 0`. -/
theorem heun_normal_form {a q α β γ δ : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) {U : Set ℂ}
    (hU : IsOpen U) (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U) :
    let ε := heunEps α β γ δ
    let cA := -(γ * δ) / 2 - γ * ε / (2 * a) + q / a
    let cB := γ * δ / 2 - δ * ε / (2 * (a - 1)) - (q - α * β) / (a - 1)
    let cC := γ * ε / (2 * a) + δ * ε / (2 * (a - 1)) - (a * α * β - q) / (a * (a - 1))
    (IsHeunSolutionOn a q α β γ δ
        (fun z ↦ z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) U ↔
      ∀ z ∈ U, deriv (deriv W) z = (cA / z + cB / (z - 1) + cC / (z - a)
        + γ / 2 * (γ / 2 - 1) / z ^ 2 + δ / 2 * (δ / 2 - 1) / (z - 1) ^ 2
        + ε / 2 * (ε / 2 - 1) / (z - a) ^ 2) * W z) ∧ cA + cB + cC = 0 := by
  intro ε cA cB cC
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  let A : Finset ℂ := {0, 1, a}
  have h01 : (0 : ℂ) ∉ ({1, a} : Finset ℂ) := by simp [ha₀.symm]
  have h1a : (1 : ℂ) ∉ ({a} : Finset ℂ) := by simp [ha₁.symm]
  let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else ε
  let B₁ : ℂ → ℂ := fun _ ↦ 0
  let C₁ : ℂ → ℂ := fun c ↦
    if c = 0 then -q / a else if c = 1 then (q - α * β) / (a - 1)
    else (a * α * β - q) / (a * (a - 1))
  have hCsum : ∑ c ∈ A, C₁ c = 0 := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
    simp [C₁, ha₀, ha₁]
    field_simp [ha₀, ha1']
    ring
  have hUA : ∀ z ∈ U, ∀ c ∈ A, z - c ∈ slitPlane := by
    intro z hz c hc
    rcases hU' z hz with ⟨hz0, hz1, hza⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · simpa using hz0
    · exact hz1
    · exact hza
  have hnf := fuchsian_normal_form A₁ B₁ C₁ hCsum hU hUA hW
  rcases hnf with ⟨hw_diff', hqsum, hiff⟩
  have hPeq : ∀ z : ℂ,
      (∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W z =
        z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z := by
    intro z
    dsimp only [A]
    rw [Finset.prod_insert h01, Finset.prod_insert h1a, Finset.prod_singleton, sub_zero]
    simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
    ring
  have hq0 : -C₁ 0 + (1 / 2) * ∑ k ∈ A.erase 0, (A₁ 0 * A₁ k) / (0 - k) = cA := by
    have her : A.erase 0 = {1, a} := by
      dsimp only [A]; rw [Finset.erase_insert h01]
    rw [her, Finset.sum_insert h1a, Finset.sum_singleton]
    simp only [A₁, C₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
    dsimp only [cA]
    field_simp [ha₀]
    ring
  have hq1 : -C₁ 1 + (1 / 2) * ∑ k ∈ A.erase 1, (A₁ 1 * A₁ k) / (1 - k) = cB := by
    have her : A.erase 1 = {0, a} := by
      ext x
      simp only [A, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, ne_eq]
      exact ⟨fun ⟨h1, h01a⟩ ↦ h01a.elim Or.inl fun h ↦ h.elim (fun h' ↦ absurd h' h1) Or.inr,
        fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ zero_ne_one, Or.inl h0⟩)
          fun ha' ↦ ⟨ha' ▸ ha₁, Or.inr (Or.inr ha')⟩⟩
    have h0a : (0 : ℂ) ∉ ({a} : Finset ℂ) := by simp [ha₀.symm]
    rw [her, Finset.sum_insert h0a, Finset.sum_singleton]
    simp only [A₁, C₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
    dsimp only [cB]
    field_simp [ha1']
    ring
  have hqa : -C₁ a + (1 / 2) * ∑ k ∈ A.erase a, (A₁ a * A₁ k) / (a - k) = cC := by
    have her : A.erase a = {0, 1} := by
      ext x
      simp only [A, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, ne_eq]
      exact ⟨fun ⟨ha', h01a⟩ ↦ h01a.elim Or.inl fun h ↦ h.elim Or.inr fun h' ↦ absurd h' ha',
        fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ ha₀.symm, Or.inl h0⟩)
          fun h1 ↦ ⟨h1 ▸ ha₁.symm, Or.inr (Or.inl h1)⟩⟩
    have h01' : (0 : ℂ) ∉ ({1} : Finset ℂ) := by simp
    rw [her, Finset.sum_insert h01', Finset.sum_singleton]
    simp only [A₁, C₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
    dsimp only [cC]
    field_simp [ha₀, ha1']
    ring
  refine ⟨?_, ?_⟩
  · have hw_diff : DifferentiableOn ℂ
        (fun z ↦ z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) U :=
      hw_diff'.congr fun z _ ↦ (hPeq z).symm
    have hiff1 : IsHeunSolutionOn a q α β γ δ
          (fun z ↦ z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) U ↔
        ∀ z ∈ U,
          deriv (deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x)) z +
            (∑ c ∈ A, A₁ c / (z - c)) *
              deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x) z +
            (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) *
              ((∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W z) = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨hw_diff, ?_⟩⟩
      · intro z hz
        rcases hU' z hz with ⟨hz0, hz1, hza⟩
        have hz0' : z ≠ 0 := slitPlane_ne_zero hz0
        have hz1' : z ≠ 1 := sub_ne_zero.mp (slitPlane_ne_zero hz1)
        have hza' : z ≠ a := sub_ne_zero.mp (slitPlane_ne_zero hza)
        have hev : (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x) =ᶠ[𝓝 z]
            fun x ↦ x ^ (-γ / 2) * (x - 1) ^ (-δ / 2) * (x - a) ^ (-ε / 2) * W x :=
          Filter.eventually_of_mem (hU.mem_nhds hz) fun x _ ↦ hPeq x
        have hd1 := hev.deriv
        have hd2 := hd1.deriv
        rw [hd2.eq_of_nhds, hd1.eq_of_nhds, hPeq z]
        have hf_eq : ∑ c ∈ A, A₁ c / (z - c) = γ / z + δ / (z - 1) + ε / (z - a) := by
          dsimp only [A]
          rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
          simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
          ring
        have hg_eq : ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) =
            (α * β * z - q) / (z * (z - 1) * (z - a)) := by
          dsimp only [A]
          rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
          simp only [B₁, C₁, ↓reduceIte, one_ne_zero, zero_div, zero_add, ha₀, ha₁]
          field_simp [hz0', sub_ne_zero.mpr hz1', sub_ne_zero.mpr hza', ha₀, ha1']
          ring
        rw [hf_eq, hg_eq]
        exact h.right z hz
      · intro z hz
        rcases hU' z hz with ⟨hz0, hz1, hza⟩
        have hz0' : z ≠ 0 := slitPlane_ne_zero hz0
        have hz1' : z ≠ 1 := sub_ne_zero.mp (slitPlane_ne_zero hz1)
        have hza' : z ≠ a := sub_ne_zero.mp (slitPlane_ne_zero hza)
        have hev : (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x) =ᶠ[𝓝 z]
            fun x ↦ x ^ (-γ / 2) * (x - 1) ^ (-δ / 2) * (x - a) ^ (-ε / 2) * W x :=
          Filter.eventually_of_mem (hU.mem_nhds hz) fun x _ ↦ hPeq x
        have hd1 := hev.deriv
        have hd2 := hd1.deriv
        have h0 := h z hz
        rw [hd2.eq_of_nhds, hd1.eq_of_nhds, hPeq z] at h0
        have hf_eq : ∑ c ∈ A, A₁ c / (z - c) = γ / z + δ / (z - 1) + ε / (z - a) := by
          dsimp only [A]
          rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
          simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
          ring
        have hg_eq : ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) =
            (α * β * z - q) / (z * (z - 1) * (z - a)) := by
          dsimp only [A]
          rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
          simp only [B₁, C₁, ↓reduceIte, one_ne_zero, zero_div, zero_add, ha₀, ha₁]
          field_simp [hz0', sub_ne_zero.mpr hz1', sub_ne_zero.mpr hza', ha₀, ha1']
          ring
        rwa [hf_eq, hg_eq] at h0
    rw [hiff1, hiff]
    refine forall₂_congr fun z _ ↦ ?_
    have hcoeff : ∑ j ∈ A, (((A₁ j / 2) * (A₁ j / 2 - 1) - B₁ j) / (z - j) ^ 2 +
          (-C₁ j + (1 / 2) * ∑ k ∈ A.erase j, (A₁ j * A₁ k) / (j - k)) / (z - j)) =
        cA / z + cB / (z - 1) + cC / (z - a) +
          γ / 2 * (γ / 2 - 1) / z ^ 2 + δ / 2 * (δ / 2 - 1) / (z - 1) ^ 2 +
          ε / 2 * (ε / 2 - 1) / (z - a) ^ 2 := by
      dsimp only [A]
      rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
      have h0eq : (-C₁ 0 + (1 / 2) * ∑ k ∈ ({0, 1, a} : Finset ℂ).erase 0,
          (A₁ 0 * A₁ k) / (0 - k)) = cA := hq0
      have h1eq : (-C₁ 1 + (1 / 2) * ∑ k ∈ ({0, 1, a} : Finset ℂ).erase 1,
          (A₁ 1 * A₁ k) / (1 - k)) = cB := hq1
      have haeq : (-C₁ a + (1 / 2) * ∑ k ∈ ({0, 1, a} : Finset ℂ).erase a,
          (A₁ a * A₁ k) / (a - k)) = cC := hqa
      rw [h0eq, h1eq, haeq]
      simp only [A₁, B₁, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]
      ring
    rw [hcoeff]
  · dsimp only [A] at hqsum
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton] at hqsum
    rw [hq0, hq1, hqa] at hqsum
    linear_combination hqsum

/-- **Check of 1.4 (`γ = δ = ε = 1`)**: when `γ = δ = ε = 1` (corresponding to exponent difference
`0` at each finite singularity), the three quadratic coefficients in the normal form all equal
`-1/4`. -/
theorem heun_normal_form_unit :
    (1 : ℂ) / 2 * ((1 : ℂ) / 2 - 1) = -1 / 4 := by norm_num

/-- **Negative control of 1.4**: using the full-exponent prefactor
`z^{-γ}(z - 1)^{-δ}(z - a)^{-ε}` instead of half-exponents leaves a nonzero first-derivative term
`-(γ/z + δ/(z - 1) + ε/(z - a)) W'(z)` whenever `γ/z + δ/(z - 1) + ε/(z - a) ≠ 0`. -/
theorem heun_normal_form_full_cpow_neg_control {a q α β γ δ : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {U : Set ℂ} (hUo : IsOpen U)
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U) :
    let ε := heunEps α β γ δ
    let P : ℂ → ℂ := fun z ↦ z ^ (-γ) * (z - 1) ^ (-δ) * (z - a) ^ (-ε)
    ∀ z ∈ U, P z ≠ 0 ∧
      deriv (deriv (fun x ↦ P x * W x)) z +
        (γ / z + δ / (z - 1) + ε / (z - a)) * deriv (fun x ↦ P x * W x) z +
        (α * β * z - q) / (z * (z - 1) * (z - a)) * (P z * W z) =
      P z * (deriv (deriv W) z - (γ / z + δ / (z - 1) + ε / (z - a)) * deriv W z +
        (((α * β * z - q) / (z * (z - 1) * (z - a)) +
          (γ / z ^ 2 + δ / (z - 1) ^ 2 + ε / (z - a) ^ 2)) * W z)) := by
  intro ε P z hz
  let A : Finset ℂ := {0, 1, a}
  have h01 : (0 : ℂ) ∉ ({1, a} : Finset ℂ) := by simp [ha₀.symm]
  have h1a : (1 : ℂ) ∉ ({a} : Finset ℂ) := by simp [ha₁.symm]
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else ε
  let B₁ : ℂ → ℂ := fun _ ↦ 0
  let C₁ : ℂ → ℂ := fun c ↦
    if c = 0 then -q / a else if c = 1 then (q - α * β) / (a - 1)
    else (a * α * β - q) / (a * (a - 1))
  have hCsum : ∑ c ∈ A, C₁ c = 0 := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]
    simp [C₁, ha₀, ha₁]
    field_simp [ha₀, ha1']
    ring
  have hUA : ∀ x ∈ U, ∀ c ∈ A, x - c ∈ slitPlane := by
    intro x hx c hc
    rcases hU' x hx with ⟨hx0, hx1, hxa⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · simpa using hx0
    · exact hx1
    · exact hxa
  have hprod := fuchsian_mul_cpow_prod A₁ B₁ C₁ (fun c ↦ -A₁ c) hCsum hUo hUA hW
  rcases hprod with ⟨_, _, hrel, _⟩
  rcases hrel z hz with ⟨hPz', heq⟩
  have hPeq : ∀ x : ℂ, (∏ c ∈ A, (x - c) ^ (-A₁ c)) = P x := fun x ↦ by
    dsimp only [A, P]
    rw [Finset.prod_insert h01, Finset.prod_insert h1a, Finset.prod_singleton, sub_zero]
    simp [A₁, ha₀, ha₁]
    ring
  have hPz : P z ≠ 0 := by
    dsimp only at hPz'
    rwa [hPeq z] at hPz'
  refine ⟨hPz, ?_⟩
  rcases hU' z hz with ⟨hz0, hz1, hza⟩
  have hz0' : z ≠ 0 := slitPlane_ne_zero hz0
  have hz1' : z - 1 ≠ 0 := slitPlane_ne_zero hz1
  have hza' : z - a ≠ 0 := slitPlane_ne_zero hza
  have hev : (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c)) * W x) =ᶠ[𝓝 z] fun x ↦ P x * W x :=
    Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hPeq x]
  have hd1 := hev.deriv
  have hd2 := hd1.deriv
  dsimp only at heq
  rw [hd2.eq_of_nhds, hd1.eq_of_nhds, hPeq z] at heq
  have hf_eq : ∑ c ∈ A, A₁ c / (z - c) = γ / z + δ / (z - 1) + ε / (z - a) := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
    simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
    ring
  have hg_eq : ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) =
      (α * β * z - q) / (z * (z - 1) * (z - a)) := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
    simp only [B₁, C₁, ↓reduceIte, one_ne_zero, zero_div, zero_add, ha₀, ha₁]
    field_simp [hz0', hz1', hza', ha₀, ha1']
    ring
  have hf'_eq : ∑ c ∈ A, (A₁ c + 2 * (-A₁ c)) / (z - c) =
      -(γ / z + δ / (z - 1) + ε / (z - a)) := by
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
    simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
    ring
  have hg'_eq : ∑ c ∈ A, ((B₁ c + A₁ c * (-A₁ c) + (-A₁ c) * (-A₁ c - 1)) / (z - c) ^ 2 +
        (C₁ c + ∑ k ∈ A.erase c, (A₁ c * (-A₁ k) + (-A₁ c) * A₁ k + 2 * (-A₁ c) * (-A₁ k)) /
          (c - k)) / (z - c)) =
      (α * β * z - q) / (z * (z - 1) * (z - a)) +
        (γ / z ^ 2 + δ / (z - 1) ^ 2 + ε / (z - a) ^ 2) := by
    have hzero : ∀ c : ℂ,
        ∑ k ∈ A.erase c, (A₁ c * (-A₁ k) + (-A₁ c) * A₁ k + 2 * (-A₁ c) * (-A₁ k)) / (c - k) = 0 :=
      fun c ↦ Finset.sum_eq_zero fun k _ ↦ by
        have hnum : A₁ c * (-A₁ k) + (-A₁ c) * A₁ k + 2 * (-A₁ c) * (-A₁ k) = 0 := by ring
        rw [hnum, zero_div]
    have hcongr : ∑ c ∈ A, ((B₁ c + A₁ c * (-A₁ c) + (-A₁ c) * (-A₁ c - 1)) / (z - c) ^ 2 +
          (C₁ c + ∑ k ∈ A.erase c, (A₁ c * (-A₁ k) + (-A₁ c) * A₁ k + 2 * (-A₁ c) * (-A₁ k)) /
            (c - k)) / (z - c)) =
        ∑ c ∈ A, (A₁ c / (z - c) ^ 2 + C₁ c / (z - c)) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hzero c, add_zero]
      have hb : B₁ c = 0 := rfl
      rw [hb]
      have hsq : 0 + A₁ c * (-A₁ c) + (-A₁ c) * (-A₁ c - 1) = A₁ c := by ring
      rw [hsq]
    rw [hcongr]
    dsimp only [A]
    rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton, sub_zero]
    simp only [A₁, C₁, ↓reduceIte, one_ne_zero, ha₀, ha₁]
    field_simp [hz0', hz1', hza', ha₀, ha1']
    ring
  rw [hf_eq, hg_eq, hf'_eq, hg'_eq] at heq
  rw [heq]
  ring

end TauCeti
