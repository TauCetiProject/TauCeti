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
  have hexp : z * (z - 1) * (z - a) *
        (deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z +
          (α * β * z - q) / (z * (z - 1) * (z - a)) * w z) =
      z * (z - 1) * (z - a) * deriv (deriv w) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) +
          heunEps α β γ δ * z * (z - 1)) * deriv w z +
        (α * β * z - q) * w z := by
    field_simp [hz0, hz1, hza]
  constructor <;> intro h
  · have hmul := congrArg (fun x ↦ z * (z - 1) * (z - a) * x) h
    rw [mul_zero] at hmul; rwa [← hexp]
  · refine (mul_eq_zero.mp ?_).resolve_left hprod; rw [hexp, h]

namespace IsHeunSolutionOn

/-- A solution of Heun's equation on `U` is complex differentiable on `U`. -/
theorem differentiableOn {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ w U) : DifferentiableOn ℂ w U :=
  hw.left

/-- A solution of Heun's equation on `U` satisfies the differential equation at every point of
`U`. -/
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
  rw [hev.deriv.deriv.eq_of_nhds, hev.deriv.eq_of_nhds, heq z hz]
  exact hw.right z hz

/-- The zero function solves Heun's equation on every set `U`. -/
theorem zero (a q α β γ δ : ℂ) (U : Set ℂ) :
    IsHeunSolutionOn a q α β γ δ (fun _ ↦ 0) U := by
  refine ⟨differentiableOn_const 0, fun z _ ↦ ?_⟩
  rw [show deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
    deriv_const]; ring

/-- Negation of a solution of Heun's equation on an open set `U`. -/
theorem neg {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw : IsHeunSolutionOn a q α β γ δ w U) :
    IsHeunSolutionOn a q α β γ δ (-w) U := by
  refine ⟨hw.left.neg, fun z hz ↦ ?_⟩
  have hd1 : deriv (-w) =ᶠ[𝓝 z] fun x ↦ -deriv w x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦
      (hw.left.differentiableAt (hUo.mem_nhds hx)).hasDerivAt.neg.deriv
  have hd2 : deriv (deriv (-w)) z = -deriv (deriv w) z := by
    rw [hd1.deriv.eq_of_nhds]
    exact ((hw.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)).hasDerivAt.neg.deriv
  rw [hd2, hd1.eq_of_nhds]; change _ + _ + _ * (-w z) = 0; linear_combination -(hw.right z hz)

/-- Sum of two solutions of Heun's equation on an open set `U`. -/
theorem add {a q α β γ δ : ℂ} {w₁ w₂ : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw₁ : IsHeunSolutionOn a q α β γ δ w₁ U)
    (hw₂ : IsHeunSolutionOn a q α β γ δ w₂ U) :
    IsHeunSolutionOn a q α β γ δ (w₁ + w₂) U := by
  refine ⟨hw₁.left.add hw₂.left, fun z hz ↦ ?_⟩
  have hd1 : deriv (w₁ + w₂) =ᶠ[𝓝 z] fun x ↦ deriv w₁ x + deriv w₂ x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦
      ((hw₁.left.differentiableAt (hUo.mem_nhds hx)).hasDerivAt.add
        (hw₂.left.differentiableAt (hUo.mem_nhds hx)).hasDerivAt).deriv
  have hd2 : deriv (deriv (w₁ + w₂)) z = deriv (deriv w₁) z + deriv (deriv w₂) z := by
    rw [hd1.deriv.eq_of_nhds]
    exact (((hw₁.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)).hasDerivAt.add
      ((hw₂.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)).hasDerivAt).deriv
  rw [hd2, hd1.eq_of_nhds]; change _ + _ + _ * (w₁ z + w₂ z) = 0
  linear_combination hw₁.right z hz + hw₂.right z hz

/-- Constant scalar multiple of a solution of Heun's equation on an open set `U`. -/
theorem smul {a q α β γ δ : ℂ} (c : ℂ) {w : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw : IsHeunSolutionOn a q α β γ δ w U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ c * w z) U := by
  refine ⟨hw.left.const_mul c, fun z hz ↦ ?_⟩
  have hd1 : deriv (fun x ↦ c * w x) =ᶠ[𝓝 z] fun x ↦ c * deriv w x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun x hx ↦
      ((hw.left.differentiableAt (hUo.mem_nhds hx)).hasDerivAt.const_mul c).deriv
  have hd2 : deriv (deriv (fun x ↦ c * w x)) z = c * deriv (deriv w) z := by
    rw [hd1.deriv.eq_of_nhds]
    exact (((hw.left.deriv hUo).differentiableAt (hUo.mem_nhds hz)).hasDerivAt.const_mul c).deriv
  rw [hd2, hd1.eq_of_nhds]; linear_combination c * hw.right z hz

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
`(αβz - q)/(z(z - 1)(z - a))` with `q = -a C₀`, and the map `(C₀, C₁, C_a) ↦ q` is
injective on such triples. -/
theorem heun_accessory_parameter {a α β C₀ C₁ Ca : ℂ} (ha₁ : a ≠ 1)
    (hsum : C₀ + C₁ + Ca = 0) (hinf : C₁ + a * Ca = α * β) :
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ a →
      C₀ / z + C₁ / (z - 1) + Ca / (z - a) =
        (α * β * z - (-a * C₀)) / (z * (z - 1) * (z - a)))
    ∧ ∀ {D₀ D₁ Da : ℂ},
      D₀ + D₁ + Da = 0 → D₁ + a * Da = α * β → D₀ = C₀ →
      D₁ = C₁ ∧ Da = Ca := by
  refine ⟨fun z hz0 hz1' hza' ↦ ?_, fun {D₀ D₁ Da} hDsum hDinf hD0 ↦ ?_⟩
  · have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
    have hza : z - a ≠ 0 := sub_ne_zero.mpr hza'
    field_simp [hz0, hz1, hza]
    linear_combination (z ^ 2 - (a + 1) * z) * hsum + z * hinf
  · have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
    have hDa : Da = Ca := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hDinf - hinf - (hDsum - hsum) + hD0 :
        (a - 1) * (Da - Ca) = 0)).resolve_left ha1')
    exact ⟨by linear_combination hDsum - hsum - hD0 - hDa, hDa⟩

/-- **Negative control for `heun_accessory_parameter`**: without the Fuchs condition
`C₀ + C₁ + C_a = 0`, `∞` is irregular and no `q : ℂ` makes
`C₀/z + C₁/(z - 1) + C_a/(z - a) = (αβz - q)/(z(z - 1)(z - a))` hold identically off
`{0, 1, a}`. -/
theorem heun_accessory_parameter_ne_sum {a α β C₀ C₁ Ca : ℂ}
    (hsum : C₀ + C₁ + Ca ≠ 0) :
    ¬ ∃ q : ℂ, ∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ a →
      C₀ / z + C₁ / (z - 1) + Ca / (z - a) = (α * β * z - q) / (z * (z - 1) * (z - a)) := by
  rintro ⟨q, hq⟩
  obtain ⟨z₁, hz1⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset ℂ)
  obtain ⟨z₂, hz2⟩ := Infinite.exists_notMem_finset (insert z₁ ({0, 1, a} : Finset ℂ))
  obtain ⟨z₃, hz3⟩ :=
    Infinite.exists_notMem_finset (insert z₂ (insert z₁ ({0, 1, a} : Finset ℂ)))
  rw [Finset.mem_insert, not_or] at hz2
  rw [Finset.mem_insert, not_or, Finset.mem_insert, not_or] at hz3
  have hpoly : ∀ z : ℂ, z ∉ ({0, 1, a} : Finset ℂ) →
      (C₀ + C₁ + Ca) * z ^ 2 -
        (C₀ * (1 + a) + C₁ * a + Ca + α * β) * z + (a * C₀ + q) = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hz1' := sub_ne_zero.mpr hz.right.left
    have hza' := sub_ne_zero.mpr hz.right.right
    have hmul := congrArg (fun x ↦ z * (z - 1) * (z - a) * x)
      (hq z hz.left hz.right.left hz.right.right)
    field_simp [hz.left, hz1', hza'] at hmul
    linear_combination hmul
  have hvan : (C₀ + C₁ + Ca) * ((z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃)) = 0 := by
    linear_combination (z₂ - z₃) * hpoly z₁ hz1 +
      (z₃ - z₁) * hpoly z₂ hz2.right + (z₁ - z₂) * hpoly z₃ hz3.right.right
  have hne : (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz2.left))
      (sub_ne_zero.mpr (Ne.symm hz3.right.left)))
    (sub_ne_zero.mpr (Ne.symm hz3.left))
  exact hsum ((mul_eq_zero.mp hvan).resolve_right hne)

private lemma sum_01a {a : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) (f : ℂ → ℂ) :
    ∑ c ∈ ({0, 1, a} : Finset ℂ), f c = f 0 + f 1 + f a := by
  have h01 : (0 : ℂ) ∉ ({1, a} : Finset ℂ) := by simp [ha₀.symm]
  have h1a : (1 : ℂ) ∉ ({a} : Finset ℂ) := by simp [ha₁.symm]
  rw [Finset.sum_insert h01, Finset.sum_insert h1a, Finset.sum_singleton]; ring

private lemma prod_01a {a : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) (f : ℂ → ℂ) :
    ∏ c ∈ ({0, 1, a} : Finset ℂ), f c = f 0 * f 1 * f a := by
  have h01 : (0 : ℂ) ∉ ({1, a} : Finset ℂ) := by simp [ha₀.symm]
  have h1a : (1 : ℂ) ∉ ({a} : Finset ℂ) := by simp [ha₁.symm]
  rw [Finset.prod_insert h01, Finset.prod_insert h1a, Finset.prod_singleton]; ring

private lemma mem_slitPlane_01a {a : ℂ} {U : Set ℂ}
    (hU : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane) :
    ∀ z ∈ U, ∀ c ∈ ({0, 1, a} : Finset ℂ), z - c ∈ slitPlane := by
  intro z hz c hc
  rcases hU z hz with ⟨hz0, hz1, hza⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · simpa using hz0
  · exact hz1
  · exact hza

private def heunC1 (a q α β c : ℂ) : ℂ :=
  if c = 0 then -q / a else if c = 1 then (q - α * β) / (a - 1)
  else (a * α * β - q) / (a * (a - 1))

private lemma heunC1_sum {a q α β : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) :
    ∑ c ∈ ({0, 1, a} : Finset ℂ), heunC1 a q α β c = 0 := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  rw [sum_01a ha₀ ha₁]; simp only [heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁]
  field_simp [ha₀, ha1']; ring

private lemma heun_coeff_sums {a q α β γ δ z : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hza : z ≠ a) :
    let A₁ : ℂ → ℂ :=
      fun c ↦ if c = 0 then γ else if c = 1 then δ else heunEps α β γ δ
    (∑ c ∈ ({0, 1, a} : Finset ℂ), A₁ c / (z - c) =
        γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) ∧
      (∑ c ∈ ({0, 1, a} : Finset ℂ),
          ((0 : ℂ) / (z - c) ^ 2 + heunC1 a q α β c / (z - c)) =
        (α * β * z - q) / (z * (z - 1) * (z - a))) := by
  intro A₁
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  rw [sum_01a ha₀ ha₁, sum_01a ha₀ ha₁]
  simp only [A₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero, zero_div, zero_add]
  exact ⟨trivial, by field_simp [hz0, hz1', hza', ha₀, ha1']; ring⟩

/-- **Check of 1.1 and 1.3 (Heun's equation and the Fuchs relation)**: for `A = {0, 1, a}` with
`a ∉ {0, 1}`, exponents `{0, 1 - γ}`, `{0, 1 - δ}`, `{0, 1 - ε}` (`ε = heunEps α β γ δ`),
and `{α, β}` at `∞`, the indicial polynomial at `∞` factors as `(X - α)(X - β)` and the
total exponent sum is `2 = #A - 1`. -/
theorem heun_fuchs_relation {a α β γ δ q : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) :
    let A : Finset ℂ := {0, 1, a}
    let A₁ : ℂ → ℂ :=
      fun c ↦ if c = 0 then γ else if c = 1 then δ else heunEps α β γ δ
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
    rw [sum_01a ha₀ ha₁]; simp [A₁, ha₀, ha₁]
  have hCsum : ∑ c ∈ A, C₁ c = 0 := heunC1_sum ha₀ ha₁
  have hBC : ∑ c ∈ A, (B₁ c + c * C₁ c) = α * β := by
    rw [sum_01a ha₀ ha₁]; simp [B₁, C₁, ha₀, ha₁]; field_simp [ha₀, ha1']; ring
  have hρ : ∀ c ∈ A, ∀ X : ℂ,
      X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c) :=
    fun _ _ _ ↦ by dsimp only [B₁, ρ, ρ']; ring
  have hσ : ∀ X : ℂ,
      X ^ 2 + (1 - ∑ c ∈ A, A₁ c) * X + ∑ c ∈ A, (B₁ c + c * C₁ c) =
      (X - α) * (X - β) := fun X ↦ by rw [hsumA1, hBC, heunEps_add]; ring
  exact ⟨hcard, hCsum, hρ, hσ, fuchs_relation A₁ B₁ C₁ ρ ρ' α β hρ hσ⟩

private lemma exists_quadratic_roots (b c : ℂ) :
    ∃ r₁ r₂ : ℂ, ∀ X : ℂ, X ^ 2 + b * X + c = (X - r₁) * (X - r₂) := by
  let Δ := b ^ 2 - 4 * c
  let s := Δ ^ (1 / 2 : ℂ)
  have hs : s ^ 2 = Δ := by
    by_cases hΔ : Δ = 0
    · simp [s, hΔ]
    · dsimp only [s]; rw [sq, ← Complex.cpow_add _ _ hΔ]; norm_num
  refine ⟨(-b + s) / 2, (-b - s) / 2, fun X ↦ ?_⟩
  linear_combination (1 / 4 : ℂ) * hs

/-- **Gauge reduction of a Fuchsian equation on `{0, 1, a, ∞}` to Heun's equation**: for any
Fuchsian equation with finite singular points `A = {0, 1, a}` (`a ∉ {0, 1}`) and exponents
`{ρ(c), ρ'(c)}` at `c ∈ {0, 1, a}`, writing
`w(z) = z^{ρ(0)} (z - 1)^{ρ(1)} (z - a)^{ρ(a)} u(z)` carries the Fuchsian equation
equivalently into `IsHeunSolutionOn a q α β γ δ u U` with `γ = 1 + ρ(0) - ρ'(0)`,
`δ = 1 + ρ(1) - ρ'(1)`, `ε = 1 + ρ(a) - ρ'(a) = heunEps α β γ δ`, where `{α, β}` are the
shifted exponents at `∞` (`{σ + ∑ ρ, σ' + ∑ ρ}`). -/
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
                (∑ c ∈ ({0, 1, a} : Finset ℂ),
                  (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) ↔
            IsHeunSolutionOn a q α β γ δ u U) := by
  let A : Finset ℂ := {0, 1, a}
  have h0A : (0 : ℂ) ∈ A := by simp [A]
  have h1A : (1 : ℂ) ∈ A := by simp [A]
  have haA : a ∈ A := by simp [A]
  let A₁' : ℂ → ℂ := fun j ↦ A₁ j + 2 * ρ j
  let B₁' : ℂ → ℂ := fun j ↦ B₁ j + A₁ j * ρ j + ρ j * (ρ j - 1)
  let C₁' : ℂ → ℂ := fun j ↦
    C₁ j + ∑ k ∈ A.erase j, (A₁ j * ρ k + ρ j * A₁ k + 2 * ρ j * ρ k) / (j - k)
  have hA1_root : ∀ c ∈ A, A₁ c = 1 - (ρ c + ρ' c) ∧ B₁ c = ρ c * ρ' c := fun c hc ↦
    ⟨by linear_combination hρ c hc 1 - hρ c hc 0, by linear_combination hρ c hc 0⟩
  have hA1' : ∀ c ∈ A, A₁' c = 1 + ρ c - ρ' c := fun c hc ↦ by
    dsimp only [A₁']; rw [(hA1_root c hc).left]; ring
  have hB1' : ∀ c ∈ A, B₁' c = 0 := fun c hc ↦ by
    dsimp only [B₁']; rw [(hA1_root c hc).left, (hA1_root c hc).right]; ring
  have hCsum' : ∑ c ∈ A, C₁' c = 0 :=
    (fuchsian_mul_cpow_prod A₁ B₁ C₁ ρ hCsum isOpen_empty (fun _ h ↦ False.elim h)
      (differentiableOn_const 0)).right.left
  have hC01a : C₁' 0 + C₁' 1 + C₁' a = 0 := by
    rw [← sum_01a ha₀ ha₁ C₁']; exact hCsum'
  obtain ⟨α, β, hinf⟩ :=
    exists_quadratic_roots (1 - (A₁' 0 + A₁' 1 + A₁' a)) (C₁' 1 + a * C₁' a)
  have hαβ_sum : α + β = A₁' 0 + A₁' 1 + A₁' a - 1 := by
    linear_combination hinf 1 - hinf 0
  have hαβ_mul : α * β = C₁' 1 + a * C₁' a := by linear_combination -(hinf 0)
  let γ := A₁' 0
  let δ := A₁' 1
  let ε := A₁' a
  have hε : heunEps α β γ δ = ε := by
    dsimp only [heunEps, γ, δ, ε]; linear_combination hαβ_sum
  refine ⟨-a * C₁' 0, α, β, γ, δ, hA1' 0 h0A, hA1' 1 h1A, hε.trans (hA1' a haA), ?_⟩
  intro u hu w
  have hprod := fuchsian_mul_cpow_prod A₁ B₁ C₁ ρ hCsum hUo (mem_slitPlane_01a hU) hu
  rcases hprod with ⟨hw_diff', _, _, hiff⟩
  have hPeq : ∀ z : ℂ, (∏ c ∈ A, (z - c) ^ ρ c) * u z = w z := fun z ↦ by
    dsimp only [A, w]; rw [prod_01a ha₀ ha₁, sub_zero]
  refine ⟨hw_diff'.congr fun z _ ↦ (hPeq z).symm, ?_⟩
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
    rw [hev.deriv.deriv.eq_of_nhds, hev.deriv.eq_of_nhds, hPeq z]
  rw [hode_eq, hiff]
  have hacc := (heun_accessory_parameter ha₁ hC01a hαβ_mul.symm).left
  dsimp only [C₁'] at hacc
  have hfg : ∀ z ∈ U,
      (∑ c ∈ A, (A₁ c + 2 * ρ c) / (z - c) =
        γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) ∧
      (∑ c ∈ A, ((B₁ c + A₁ c * ρ c + ρ c * (ρ c - 1)) / (z - c) ^ 2 +
        (C₁ c + ∑ k ∈ A.erase c,
          (A₁ c * ρ k + ρ c * A₁ k + 2 * ρ c * ρ k) / (c - k)) / (z - c)) =
        (α * β * z - (-a * C₁' 0)) / (z * (z - 1) * (z - a))) := fun z hz ↦ by
    rcases hU z hz with ⟨hz0, hz1, hza⟩
    refine ⟨?_, ?_⟩
    · rw [sum_01a ha₀ ha₁, sub_zero, hε]
    · rw [sum_01a ha₀ ha₁]
      have hb0 := hB1' 0 h0A; have hb1 := hB1' 1 h1A; have hba := hB1' a haA
      dsimp only [B₁'] at hb0 hb1 hba
      rw [hb0, hb1, hba, zero_div, zero_div, zero_div, zero_add, zero_add, zero_add, sub_zero]
      exact hacc z (slitPlane_ne_zero hz0) (sub_ne_zero.mp (slitPlane_ne_zero hz1))
        (sub_ne_zero.mp (slitPlane_ne_zero hza))
  exact ⟨fun h ↦ ⟨hu, fun z hz ↦ by
      rcases hfg z hz with ⟨hf_eq, hg_eq⟩
      have hz_eq := h z hz; dsimp only at hz_eq; rwa [hf_eq, hg_eq] at hz_eq⟩,
    fun h z hz ↦ by
      rcases hfg z hz with ⟨hf_eq, hg_eq⟩
      dsimp only; rw [hf_eq, hg_eq]; exact h.right z hz⟩

private theorem mobius_to_heun_aux {S : Finset ℂ} {A₁ B₁ C₁ Af Bf Cf : ℂ → ℂ}
    {k l m n a : ℂ} (hD : k * n - l * m ≠ 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hCsum' : ∑ c ∈ ({0, 1, a} : Finset ℂ), Cf c = 0)
    {U : Set ℂ} (hUo : IsOpen U) (hm : ∀ ζ ∈ U, m * ζ + n ≠ 0)
    (hU : ∀ ζ ∈ U, ζ ∈ slitPlane ∧ ζ - 1 ∈ slitPlane ∧ ζ - a ∈ slitPlane)
    (hfx_eq : ∀ x ∈ U,
      (∑ c ∈ S, A₁ c / ((k * x + l) / (m * x + n) - c)) *
          ((k * n - l * m) / (m * x + n) ^ 2) +
        2 * m / (m * x + n) = ∑ c ∈ ({0, 1, a} : Finset ℂ), Af c / (x - c))
    (hgx_eq : ∀ x ∈ U,
      (∑ c ∈ S, (B₁ c / ((k * x + l) / (m * x + n) - c) ^ 2 +
          C₁ c / ((k * x + l) / (m * x + n) - c))) * ((k * n - l * m) / (m * x + n) ^ 2) ^ 2 =
        ∑ c ∈ ({0, 1, a} : Finset ℂ), (Bf c / (x - c) ^ 2 + Cf c / (x - c))) :
    ∃ q α β γ δ ρ₀ μ ν : ℂ, a ≠ 0 ∧ a ≠ 1 ∧
      ∀ {w : ℂ → ℂ},
        DifferentiableOn ℂ w ((fun ζ ↦ (k * ζ + l) / (m * ζ + n)) '' U) →
        (∀ z ∈ (fun ζ ↦ (k * ζ + l) / (m * ζ + n)) '' U,
          deriv (deriv w) z + (∑ c ∈ S, A₁ c / (z - c)) * deriv w z +
            (∑ c ∈ S, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) →
        let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
        let u : ℂ → ℂ :=
          fun ζ ↦ ζ ^ (-ρ₀) * (ζ - 1) ^ (-μ) * (ζ - a) ^ (-ν) * w (T ζ)
        IsHeunSolutionOn a q α β γ δ u U ∧
          ∀ ζ ∈ U, w (T ζ) = ζ ^ ρ₀ * (ζ - 1) ^ μ * (ζ - a) ^ ν * u ζ := by
  choose ρ ρ' hρ_all using fun c ↦ exists_quadratic_roots (Af c - 1) (Bf c)
  obtain ⟨q, α, β, γ, δ, _, _, _, hred⟩ :=
    fuchsian_zero_one_a_to_heun ha0 ha1 Af Bf Cf ρ ρ' hCsum' (fun c _ ↦ hρ_all c) hUo hU
  refine ⟨q, α, β, γ, δ, ρ 0, ρ 1, ρ a, ha0, ha1, fun {w} hw hode ↦ ?_⟩
  intro T u
  have hmob_ode := ode_comp_mobius_iff
    (f := fun z ↦ ∑ c ∈ S, A₁ c / (z - c))
    (g := fun z ↦ ∑ c ∈ S, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) hD hUo hm hw
  rcases hmob_ode with ⟨hv_diff, hv_iff⟩
  have hu_diff : DifferentiableOn ℂ u U :=
    (((DifferentiableOn.cpow differentiableOn_id (differentiableOn_const _)
        fun ζ hζ ↦ (hU ζ hζ).left).mul
      (DifferentiableOn.cpow (differentiableOn_id.sub (differentiableOn_const 1))
        (differentiableOn_const _) fun ζ hζ ↦ (hU ζ hζ).right.left)).mul
      (DifferentiableOn.cpow (differentiableOn_id.sub (differentiableOn_const a))
        (differentiableOn_const _) fun ζ hζ ↦ (hU ζ hζ).right.right)).mul hv_diff
  have hback : ∀ ζ ∈ U, ζ ^ ρ 0 * (ζ - 1) ^ ρ 1 * (ζ - a) ^ ρ a * u ζ = w (T ζ) := by
    intro ζ hζ
    rcases hU ζ hζ with ⟨hz0, hz1, hza⟩
    dsimp only [u]
    calc ζ ^ ρ 0 * (ζ - 1) ^ ρ 1 * (ζ - a) ^ ρ a *
          (ζ ^ (-ρ 0) * (ζ - 1) ^ (-ρ 1) * (ζ - a) ^ (-ρ a) * w (T ζ))
        = (ζ ^ ρ 0 * ζ ^ (-ρ 0)) * ((ζ - 1) ^ ρ 1 * (ζ - 1) ^ (-ρ 1)) *
            ((ζ - a) ^ ρ a * (ζ - a) ^ (-ρ a)) * w (T ζ) := by ring
      _ = 1 * 1 * 1 * w (T ζ) := by
          rw [← Complex.cpow_add _ _ (slitPlane_ne_zero hz0), add_neg_cancel, Complex.cpow_zero,
            ← Complex.cpow_add _ _ (slitPlane_ne_zero hz1), add_neg_cancel, Complex.cpow_zero,
            ← Complex.cpow_add _ _ (slitPlane_ne_zero hza), add_neg_cancel, Complex.cpow_zero]
      _ = w (T ζ) := by ring
  refine ⟨(hred hu_diff).right.mp fun ζ hζ ↦ ?_, fun ζ hζ ↦ (hback ζ hζ).symm⟩
  have hev : (fun x ↦ x ^ ρ 0 * (x - 1) ^ ρ 1 * (x - a) ^ ρ a * u x) =ᶠ[𝓝 ζ]
      fun x ↦ w (T x) :=
    Filter.eventually_of_mem (hUo.mem_nhds hζ) hback
  dsimp only
  rw [hev.deriv.deriv.eq_of_nhds, hev.deriv.eq_of_nhds, hback ζ hζ]
  have hvx := (hv_iff.mpr fun y hy ↦ hode (T y) (Set.mem_image_of_mem _ hy)) ζ hζ
  dsimp only at hvx
  rwa [hfx_eq ζ hζ, hgx_eq ζ hζ] at hvx

/-- **Reduction of a Fuchsian equation with three finite singular points `{p₀, p₁, p₃}`
and `∞` to Heun's equation**: sending `(p₀, p₁, p₃)` to `(0, 1, a)` via
`T(ζ) = (p₁ - p₀) ζ + p₀` (`a = (p₃ - p₀) / (p₁ - p₀) ∉ {0, 1}`) and factoring out
`ζ^{ρ₀} (ζ - 1)^{μ} (ζ - a)^{ν}` transforms every solution `w` on `T '' U` into a
solution `u` of Heun's equation on `U`. -/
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
            (∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ),
              (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) →
        let u : ℂ → ℂ :=
          fun ζ ↦ ζ ^ (-ρ₀) * (ζ - 1) ^ (-μ) * (ζ - a) ^ (-ν) * w (T ζ)
        IsHeunSolutionOn a q α β γ δ u U ∧
          ∀ ζ ∈ U, w (T ζ) = ζ ^ ρ₀ * (ζ - 1) ^ μ * (ζ - a) ^ ν * u ζ := by
  intro a T
  have h10 : p₁ - p₀ ≠ 0 := sub_ne_zero.mpr hp01.symm
  have ha0 : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp03.symm) h10
  have ha1 : a ≠ 1 := fun h ↦
    hp13 (by have := (div_eq_one_iff_eq h10).mp h; linear_combination -this)
  have hD : (p₁ - p₀) * 1 - p₀ * 0 ≠ 0 := by simpa using h10
  have hmob :=
    fuchsian_comp_mobius A₁ B₁ C₁ hCsum (k := p₁ - p₀) (l := p₀) (m := 0) (n := 1) hD
  rcases hmob with ⟨hCsum', _, _, hpt⟩
  have hS : ({p₀, p₁, p₃} : Finset ℂ).filter (fun c ↦ (p₁ - p₀) - 0 * c ≠ 0) =
      {p₀, p₁, p₃} := by
    ext c; simp [h10]
  have hi0 : (1 * p₀ - p₀) / ((p₁ - p₀) - 0 * p₀) = 0 := by simp
  have hi1 : (1 * p₁ - p₀) / ((p₁ - p₀) - 0 * p₁) = 1 := by simp [div_self h10]
  have hia : (1 * p₃ - p₀) / ((p₁ - p₀) - 0 * p₃) = a := by simp [a]
  dsimp only at hCsum' hpt
  simp only [↓reduceIte, hS, Finset.image_insert, Finset.image_singleton, hi0, hi1, hia]
    at hCsum' hpt
  let Af := fun c ↦ A₁ ((p₁ - p₀) * c + p₀)
  let Bf := fun c ↦ B₁ ((p₁ - p₀) * c + p₀)
  let Cf := fun c ↦ (p₁ - p₀) ^ 2 * C₁ ((p₁ - p₀) * c + p₀) / (p₁ - p₀)
  have hCsum01a : ∑ c ∈ ({0, 1, a} : Finset ℂ), Cf c = 0 := by simpa [Cf] using hCsum'
  have hT_eq : (fun ζ ↦ ((p₁ - p₀) * ζ + p₀) / ((0 : ℂ) * ζ + 1)) = T := by
    ext ζ; simp [T]
  have haux :=
    mobius_to_heun_aux (S := {p₀, p₁, p₃}) (A₁ := A₁) (B₁ := B₁) (C₁ := C₁)
      (Af := Af) (Bf := Bf) (Cf := Cf) hD ha0 ha1 hCsum01a hUo (fun _ _ ↦ by simp) hU
      (fun x hx ↦ by
        rcases hU x hx with ⟨hx0, hx1, hxa⟩
        have hxnotin : x ∉ ({0, 1, a} : Finset ℂ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨slitPlane_ne_zero hx0, sub_ne_zero.mp (slitPlane_ne_zero hx1),
            sub_ne_zero.mp (slitPlane_ne_zero hxa)⟩
        simpa [Af] using (hpt x hxnotin).right.right.left)
      (fun x hx ↦ by
        rcases hU x hx with ⟨hx0, hx1, hxa⟩
        have hxnotin : x ∉ ({0, 1, a} : Finset ℂ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨slitPlane_ne_zero hx0, sub_ne_zero.mp (slitPlane_ne_zero hx1),
            sub_ne_zero.mp (slitPlane_ne_zero hxa)⟩
        simpa [Bf, Cf] using (hpt x hxnotin).right.right.right)
  rcases haux with ⟨q, α, β, γ, δ, ρ₀, μ, ν, ha0', ha1', hrest⟩
  refine ⟨q, α, β, γ, δ, ρ₀, μ, ν, ha0', ha1', fun hw hode ↦ ?_⟩
  rw [← hT_eq] at hw hode
  simpa [hT_eq] using hrest hw hode

/-- **Reduction of a general four-point Fuchsian equation `{p₀, p₁, p₂, p₃}`
(`∞` ordinary) to Heun's equation** (Ronveaux Part A, §2.3, (2.3.3)–(2.3.5), p. 19): the
Möbius transformation sending `(p₀, p₁, p₂, p₃)` to `(0, 1, ∞, a)` with cross-ratio
`a = ((p₃ - p₀)(p₁ - p₂)) / ((p₀ - p₁)(p₂ - p₃)) ∉ {0, 1}` together with a
power-product gauge factor `ζ^{λ} (ζ - 1)^{μ} (ζ - a)^{ν}` carries every solution `w` on
`T '' U` into a solution `u` of Heun's equation on `U`. -/
theorem fuchsian_four_singular_points_to_heun {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (A₁ B₁ C₁ : ℂ → ℂ)
    (hCsum : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), C₁ c = 0)
    (hinfA : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c = 2)
    (hinfB : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (B₁ c + c * C₁ c) = 0)
    (hinfC :
      ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (2 * c * B₁ c + c ^ 2 * C₁ c) = 0)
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
        let u : ℂ → ℂ :=
          fun ζ ↦ ζ ^ (-ρ₀) * (ζ - 1) ^ (-μ) * (ζ - a) ^ (-ν) * w (T ζ)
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
      dsimp only [k, l, m, n]; ring
    rw [hDeq]; exact mul_ne_zero (mul_ne_zero hm0 hn0) (sub_ne_zero.mpr hp20)
  have ha0 : a ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp03.symm) hn0)
    (mul_ne_zero hm0 hp23')
  have ha1 : a ≠ 1 := by
    intro h; dsimp only [a] at h; rw [div_eq_one_iff_eq (mul_ne_zero hm0 hp23')] at h
    have hfac : (p₃ - p₁) * (p₀ - p₂) = 0 := by linear_combination h
    exact absurd (mul_eq_zero.mp hfac) (by simp [sub_ne_zero.mpr hp13.symm, sub_ne_zero.mpr hp02])
  have hmob := fuchsian_comp_mobius A₁ B₁ C₁ hCsum (k := k) (l := l) (m := m) (n := n) hD
  rcases hmob with ⟨hCsum', _, hinf0, hpt⟩
  have hkm0 : k - m * p₀ ≠ 0 := by
    rw [show k - m * p₀ = (p₀ - p₁) * (p₂ - p₀) by dsimp only [k, m]; ring]
    exact mul_ne_zero hm0 (sub_ne_zero.mpr hp20)
  have hkm1 : k - m * p₁ ≠ 0 := by
    rw [show k - m * p₁ = (p₀ - p₁) * (p₂ - p₁) by dsimp only [k, m]; ring]
    exact mul_ne_zero hm0 (sub_ne_zero.mpr hp12.symm)
  have hkm2 : k - m * p₂ = 0 := by dsimp only [k, m]; ring
  have hkm3 : k - m * p₃ ≠ 0 := by
    rw [show k - m * p₃ = (p₀ - p₁) * (p₂ - p₃) by dsimp only [k, m]; ring]
    exact mul_ne_zero hm0 hp23'
  have hS : ({p₀, p₁, p₂, p₃} : Finset ℂ).filter (fun c ↦ k - m * c ≠ 0) =
      {p₀, p₁, p₃} := by
    ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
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
    dsimp only [invT]; rw [show n * p₀ - l = 0 by dsimp only [n, l]; ring, zero_div]
  have hi1 : invT p₁ = 1 := by
    dsimp only [invT, k, l, m, n]; rw [div_eq_one_iff_eq hkm1]; ring
  have hia : invT p₃ = a := by dsimp only [invT, a, k, l, m, n]; field_simp [hm0, hp23']
  have hAfin :
      (({p₀, p₁, p₂, p₃} : Finset ℂ).filter (fun c ↦ k - m * c ≠ 0)).image invT =
        {0, 1, a} := by
    rw [hS, Finset.image_insert, Finset.image_insert, Finset.image_singleton, hi0, hi1, hia]
  have hm_n_notin : -n / m ∉ ({0, 1, a} : Finset ℂ) := by
    intro hmem
    have hmn' : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | ha
    · rw [h0] at hmn'; exact hp12 (sub_eq_zero.mp (by linear_combination hmn'))
    · rw [h1] at hmn'; exact hp02 (sub_eq_zero.mp (by linear_combination hmn'))
    · rw [ha] at hmn'; dsimp only [m, n, a] at hmn'
      have hm_eq := congrArg (fun x ↦ ((p₀ - p₁) * (p₂ - p₃)) * x) hmn'
      have hl : (p₀ - p₁) * (p₂ - p₃) *
            ((p₀ - p₁) * ((p₃ - p₀) * (p₁ - p₂) / ((p₀ - p₁) * (p₂ - p₃))) +
              (p₁ - p₂)) =
          (p₀ - p₁) * ((p₁ - p₂) * (p₂ - p₀)) := by field_simp [hm0, hp23']; ring
      rw [hl, mul_zero] at hm_eq
      exact hp12 (sub_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp hm_eq).resolve_left hm0)).resolve_right
          (sub_ne_zero.mpr hp20)))
  rcases hinf0 hm0 with ⟨_, _, hC0_val⟩
  have hA0 : 2 - ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c = 0 := by
    rw [hinfA, sub_self]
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
    dsimp only [Cf]; dsimp only at hC0_val; rw [hC0_val, hinfB, hinfC]; ring
  dsimp only at hCsum' hpt; dsimp only [invT] at hAfin
  simp only [hm0, ↓reduceIte, hAfin] at hCsum' hpt
  rw [Finset.sum_insert hm_n_notin] at hCsum'
  dsimp only [Cf] at hCf0
  rw [hCf0, zero_add] at hCsum'
  have hmn_zero : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
  have hAf0 : Af (-n / m) = 0 := by dsimp only [Af]; simp only [hmn_zero, ↓reduceIte, hA0]
  have hBf0 : Bf (-n / m) = 0 := by dsimp only [Bf]; simp only [hmn_zero, ↓reduceIte, hinfB]
  have hx_notin : ∀ x ∈ U, x ∉ insert (-n / m) ({0, 1, a} : Finset ℂ) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h0 ↦ hUm x hx (by rw [h0]; field_simp [hm0]; ring),
      slitPlane_ne_zero (hU x hx).left,
      sub_ne_zero.mp (slitPlane_ne_zero (hU x hx).right.left),
      sub_ne_zero.mp (slitPlane_ne_zero (hU x hx).right.right)⟩
  have hfx : ∀ x ∈ U, (∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ),
        A₁ c / ((k * x + l) / (m * x + n) - c)) * ((k * n - l * m) / (m * x + n) ^ 2) +
      2 * m / (m * x + n) = ∑ c ∈ ({0, 1, a} : Finset ℂ), Af c / (x - c) := fun x hx ↦ by
    have h := (hpt x (hx_notin x hx)).right.right.left
    rw [Finset.sum_insert hm_n_notin] at h
    dsimp only [Af] at hAf0; rwa [hAf0, zero_div, zero_add] at h
  have hgx : ∀ x ∈ U, (∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ),
        (B₁ c / ((k * x + l) / (m * x + n) - c) ^ 2 +
          C₁ c / ((k * x + l) / (m * x + n) - c))) *
      ((k * n - l * m) / (m * x + n) ^ 2) ^ 2 =
      ∑ c ∈ ({0, 1, a} : Finset ℂ), (Bf c / (x - c) ^ 2 + Cf c / (x - c)) := fun x hx ↦ by
    have h := (hpt x (hx_notin x hx)).right.right.right
    rw [Finset.sum_insert hm_n_notin] at h
    dsimp only [Bf] at hBf0; rwa [hBf0, hCf0, zero_div, zero_div, zero_add, zero_add] at h
  exact mobius_to_heun_aux hD ha0 ha1 hCsum' hUo hUm hU hfx hgx

/-! ### Section 1.4: The normal form -/

/-- **The normal form of Heun's equation** (DLMF 31.2.2–31.2.4; Ronveaux Part A, §2.3). On an
open set `U` where `z`, `z - 1`, `z - a` lie in the slit plane,
`w = z^{-γ/2} (z - 1)^{-δ/2} (z - a)^{-ε/2} W` solves Heun's equation if and only if
`W'' = (A/z + B/(z - 1) + C/(z - a) + D/z² + E/(z - 1)² + F/(z - a)²) W`, with the
coefficients of DLMF 31.2.4; and `A + B + C = 0`. -/
theorem heun_normal_form {a q α β γ δ : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {U : Set ℂ} (hU : IsOpen U)
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane)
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
  let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else ε
  let B₁ : ℂ → ℂ := fun _ ↦ 0
  let C₁ : ℂ → ℂ := heunC1 a q α β
  have hnf :=
    fuchsian_normal_form A₁ B₁ C₁ (heunC1_sum ha₀ ha₁) hU (mem_slitPlane_01a hU') hW
  rcases hnf with ⟨hw_diff', hqsum, hiff⟩
  have hPeq : ∀ z : ℂ, (∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W z =
      z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z := fun z ↦ by
    rw [prod_01a ha₀ ha₁]
    simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]
  have hq0 : -C₁ 0 + (1 / 2) * ∑ k ∈ A.erase 0, (A₁ 0 * A₁ k) / (0 - k) = cA := by
    rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]
    simp only [A₁, C₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_self,
      div_zero, sub_zero]
    dsimp only [cA]; field_simp [ha₀]; ring
  have hq1 : -C₁ 1 + (1 / 2) * ∑ k ∈ A.erase 1, (A₁ 1 * A₁ k) / (1 - k) = cB := by
    rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]
    simp only [A₁, C₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_self,
      div_zero, sub_zero]
    dsimp only [cB]; field_simp [ha1']; ring
  have hqa : -C₁ a + (1 / 2) * ∑ k ∈ A.erase a, (A₁ a * A₁ k) / (a - k) = cC := by
    rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]
    simp only [A₁, C₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_self,
      div_zero, sub_zero]
    dsimp only [cC]; field_simp [ha₀, ha1']; ring
  refine ⟨?_, ?_⟩
  · have hw_diff : DifferentiableOn ℂ
        (fun z ↦ z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) U :=
      hw_diff'.congr fun z _ ↦ (hPeq z).symm
    have heq_ode : ∀ z ∈ U,
        (deriv (deriv (fun x ↦
            x ^ (-γ / 2) * (x - 1) ^ (-δ / 2) * (x - a) ^ (-ε / 2) * W x)) z +
          (γ / z + δ / (z - 1) + ε / (z - a)) *
            deriv (fun x ↦
              x ^ (-γ / 2) * (x - 1) ^ (-δ / 2) * (x - a) ^ (-ε / 2) * W x) z +
          (α * β * z - q) / (z * (z - 1) * (z - a)) *
            (z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) = 0) ↔
        (deriv (deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x)) z +
          (∑ c ∈ A, A₁ c / (z - c)) *
            deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x) z +
          (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) *
            ((∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W z) = 0) := by
      intro z hz
      rcases hU' z hz with ⟨hz0, hz1, hza⟩
      obtain ⟨hf_eq, hg_eq⟩ :=
        heun_coeff_sums (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
          ha₀ ha₁ (slitPlane_ne_zero hz0) (sub_ne_zero.mp (slitPlane_ne_zero hz1))
          (sub_ne_zero.mp (slitPlane_ne_zero hza))
      have hev : (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x) =ᶠ[𝓝 z]
          fun x ↦ x ^ (-γ / 2) * (x - 1) ^ (-δ / 2) * (x - a) ^ (-ε / 2) * W x :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun x _ ↦ hPeq x
      rw [hev.deriv.deriv.eq_of_nhds, hev.deriv.eq_of_nhds, hPeq z]
      dsimp only [A₁, ε, B₁, C₁] at hf_eq hg_eq ⊢
      rw [hf_eq, hg_eq]
    have hiff1 : IsHeunSolutionOn a q α β γ δ
          (fun z ↦ z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) U ↔
        ∀ z ∈ U,
          deriv (deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x)) z +
            (∑ c ∈ A, A₁ c / (z - c)) *
              deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x) z +
            (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) *
              ((∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W z) = 0 :=
      ⟨fun h z hz ↦ (heq_ode z hz).mp (h.right z hz),
       fun h ↦ ⟨hw_diff, fun z hz ↦ (heq_ode z hz).mpr (h z hz)⟩⟩
    rw [hiff1, hiff]
    refine forall₂_congr fun z _ ↦ ?_
    have hcoeff : ∑ j ∈ A, (((A₁ j / 2) * (A₁ j / 2 - 1) - B₁ j) / (z - j) ^ 2 +
          (-C₁ j + (1 / 2) * ∑ k ∈ A.erase j, (A₁ j * A₁ k) / (j - k)) / (z - j)) =
        cA / z + cB / (z - 1) + cC / (z - a) +
          γ / 2 * (γ / 2 - 1) / z ^ 2 + δ / 2 * (δ / 2 - 1) / (z - 1) ^ 2 +
          ε / 2 * (ε / 2 - 1) / (z - a) ^ 2 := by
      rw [sum_01a ha₀ ha₁]
      rw [show -C₁ 0 + 1 / 2 * ∑ k ∈ ({0, 1, a} : Finset ℂ).erase 0,
            A₁ 0 * A₁ k / (0 - k) = cA from hq0,
        show -C₁ 1 + 1 / 2 * ∑ k ∈ ({0, 1, a} : Finset ℂ).erase 1,
            A₁ 1 * A₁ k / (1 - k) = cB from hq1,
        show -C₁ a + 1 / 2 * ∑ k ∈ ({0, 1, a} : Finset ℂ).erase a,
            A₁ a * A₁ k / (a - k) = cC from hqa]
      simp only [A₁, B₁, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]; ring
    rw [hcoeff]
  · rw [sum_01a ha₀ ha₁, hq0, hq1, hqa] at hqsum; exact hqsum

/-- **Check of 1.4 (`γ = δ = ε = 1`)**: when `γ = δ = ε = 1` (corresponding to exponent
difference `0` at each finite singularity), the three quadratic coefficients in the normal form
all equal `-1/4`. -/
theorem heun_normal_form_unit :
    (1 : ℂ) / 2 * ((1 : ℂ) / 2 - 1) = -1 / 4 := by norm_num

/-- **Negative control of 1.4**: using the full-exponent prefactor
`z^{-γ}(z - 1)^{-δ}(z - a)^{-ε}` instead of half-exponents leaves a nonzero first-derivative term
`-(γ/z + δ/(z - 1) + ε/(z - a)) W'(z)` whenever `γ/z + δ/(z - 1) + ε/(z - a) ≠ 0`. -/
theorem heun_normal_form_full_cpow_neg_control {a q α β γ δ : ℂ}
    (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) {U : Set ℂ} (hUo : IsOpen U)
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
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else ε
  let B₁ : ℂ → ℂ := fun _ ↦ 0
  let C₁ : ℂ → ℂ := heunC1 a q α β
  have hprod :=
    fuchsian_mul_cpow_prod A₁ B₁ C₁ (fun c ↦ -A₁ c) (heunC1_sum ha₀ ha₁) hUo
      (mem_slitPlane_01a hU') hW
  obtain ⟨hPz', heq⟩ := hprod.right.right.left z hz
  have hPeq : ∀ x : ℂ, (∏ c ∈ A, (x - c) ^ (-A₁ c)) = P x := fun x ↦ by
    rw [prod_01a ha₀ ha₁]; simp [A₁, P, ha₀, ha₁]
  refine ⟨by dsimp only at hPz'; rwa [hPeq z] at hPz', ?_⟩
  rcases hU' z hz with ⟨hz0, hz1, hza⟩
  have hz0' : z ≠ 0 := slitPlane_ne_zero hz0
  have hz1' : z - 1 ≠ 0 := slitPlane_ne_zero hz1
  have hza' : z - a ≠ 0 := slitPlane_ne_zero hza
  have hev :
      (fun x ↦ (∏ c ∈ A, (x - c) ^ (-A₁ c)) * W x) =ᶠ[𝓝 z] fun x ↦ P x * W x :=
    Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hPeq x]
  dsimp only at heq
  rw [hev.deriv.deriv.eq_of_nhds, hev.deriv.eq_of_nhds, hPeq z] at heq
  obtain ⟨hf_eq, hg_eq⟩ := heun_coeff_sums (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
    ha₀ ha₁ hz0' (sub_ne_zero.mp hz1') (sub_ne_zero.mp hza')
  have hf'_eq : ∑ c ∈ A, (A₁ c + 2 * (-A₁ c)) / (z - c) =
      -(γ / z + δ / (z - 1) + ε / (z - a)) := by
    rw [sum_01a ha₀ ha₁]
    simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]; ring
  have hg'_eq :
      ∑ c ∈ A, ((B₁ c + A₁ c * (-A₁ c) + (-A₁ c) * (-A₁ c - 1)) / (z - c) ^ 2 +
        (C₁ c + ∑ k ∈ A.erase c,
          (A₁ c * (-A₁ k) + (-A₁ c) * A₁ k + 2 * (-A₁ c) * (-A₁ k)) / (c - k)) /
          (z - c)) =
      (α * β * z - q) / (z * (z - 1) * (z - a)) +
        (γ / z ^ 2 + δ / (z - 1) ^ 2 + ε / (z - a) ^ 2) := by
    have hcongr :
        ∑ c ∈ A, ((B₁ c + A₁ c * (-A₁ c) + (-A₁ c) * (-A₁ c - 1)) / (z - c) ^ 2 +
          (C₁ c + ∑ k ∈ A.erase c,
            (A₁ c * (-A₁ k) + (-A₁ c) * A₁ k + 2 * (-A₁ c) * (-A₁ k)) / (c - k)) /
            (z - c)) =
        ∑ c ∈ A, (A₁ c / (z - c) ^ 2 + C₁ c / (z - c)) :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [Finset.sum_eq_zero fun k _ ↦ by
          rw [show A₁ c * (-A₁ k) + (-A₁ c) * A₁ k + 2 * (-A₁ c) * (-A₁ k) = 0 by ring,
            zero_div],
          add_zero, show B₁ c = 0 from rfl,
          show 0 + A₁ c * (-A₁ c) + (-A₁ c) * (-A₁ c - 1) = A₁ c by ring]
    rw [hcongr, sum_01a ha₀ ha₁]
    simp only [A₁, C₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]
    field_simp [hz0', hz1', hza', ha₀, ha1']; ring
  dsimp only [A₁, ε, B₁, C₁] at hf_eq hg_eq hf'_eq hg'_eq ⊢
  rw [hf_eq, hg_eq, hf'_eq, hg'_eq] at heq
  rw [heq]; ring

end TauCeti
