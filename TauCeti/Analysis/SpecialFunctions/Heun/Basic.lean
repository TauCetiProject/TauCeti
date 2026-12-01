/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.ODE.Complex.Fuchsian.Basic
import TauCeti.Analysis.ODE.Complex.Fuchsian.Transform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Heun's differential equation

This file defines Heun's differential equation (DLMF 31.2.1) and its fifth exponent parameter
`heunEps`, and proves the accessory-parameter characterization, the reduction of four-point
Fuchsian equations to Heun's equation, and the Liouville normal form:

* `TauCeti.heunEps`: the fifth exponent parameter `ε = α + β + 1 - γ - δ` fixed by the Fuchs
  relation.
* `TauCeti.IsHeunSolutionOn`: predicate asserting that `w` is complex differentiable on `U` and
  solves Heun's equation
  `w'' + (γ/z + δ/(z - 1) + ε/(z - a)) w' + (αβz - q)/(z(z - 1)(z - a)) w = 0`.
* `TauCeti.heun_accessory_parameter`, `TauCeti.not_exists_heun_coeff_eq_of_sum_ne_zero`,
  `TauCeti.heun_fuchs_relation`: accessory-parameter characterization on `{0, 1, a, ∞}` and the
  Fuchs relation for Heun's equation.
* `TauCeti.fuchsian_zero_one_a_to_heun`, `TauCeti.fuchsian_three_finite_to_heun`,
  `TauCeti.fuchsian_four_singular_points_to_heun`: every second-order Fuchsian equation with four
  regular singular points reduces to Heun's equation by a Möbius transformation and a power-product
  gauge factor.
* `TauCeti.heun_normal_form`, `TauCeti.heun_operator_mul_prod_cpow_neg_eq`: Liouville normal form
  (DLMF 31.2.2–31.2.4) and full-exponent power gauge transformation.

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
@[expose] def heunEps (α β γ δ : ℂ) : ℂ := α + β + 1 - γ - δ

/-- Heun's equation (DLMF 31.2.1) holds for `w` on the set `U`: `w` is complex differentiable on
`U` and `w'' + (γ/z + δ/(z - 1) + ε/(z - a)) w' + (αβz - q)/(z(z - 1)(z - a)) w = 0` at each
point of `U`. Used for open `U` avoiding `0`, `1`, `a`. -/
@[expose] def IsHeunSolutionOn (a q α β γ δ : ℂ) (w : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
    deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z
      + (α * β * z - q) / (z * (z - 1) * (z - a)) * w z = 0

/-- The Fuchs exponent balance `γ + δ + heunEps α β γ δ = α + β + 1`. -/
theorem heunEps_add (α β γ δ : ℂ) : γ + δ + heunEps α β γ δ = α + β + 1 := by
  dsimp only [heunEps]
  ring

/-- Symmetry of `heunEps` in `α` and `β`. -/
theorem heunEps_comm (α β γ δ : ℂ) : heunEps α β γ δ = heunEps β α γ δ := by
  dsimp only [heunEps]
  ring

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
  rw [secondOrderODE_eq_of_eventuallyEq (Filter.eventually_of_mem (hUo.mem_nhds hz) heq)]
  exact hw.right z hz

/-- The zero function solves Heun's equation on every set `U`. -/
theorem zero (a q α β γ δ : ℂ) (U : Set ℂ) :
    IsHeunSolutionOn a q α β γ δ (fun _ ↦ 0) U :=
  ⟨differentiableOn_const 0, fun _ _ ↦ by simp⟩

private theorem linearComb {a q α β γ δ : ℂ} (c₁ c₂ : ℂ) {w₁ w₂ : ℂ → ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hw₁ : IsHeunSolutionOn a q α β γ δ w₁ U)
    (hw₂ : IsHeunSolutionOn a q α β γ δ w₂ U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ c₁ * w₁ z + c₂ * w₂ z) U := by
  refine ⟨(hw₁.left.const_mul c₁).add (hw₂.left.const_mul c₂), fun z hz ↦ ?_⟩
  have ha₁ : AnalyticAt ℂ w₁ z := hw₁.left.analyticOnNhd hUo z hz
  have ha₂ : AnalyticAt ℂ w₂ z := hw₂.left.analyticOnNhd hUo z hz
  have hd1 : deriv (fun x ↦ c₁ * w₁ x + c₂ * w₂ x) z = c₁ * deriv w₁ z + c₂ * deriv w₂ z := by
    rw [deriv_fun_add (ha₁.differentiableAt.const_mul c₁) (ha₂.differentiableAt.const_mul c₂),
      deriv_const_mul_field, deriv_const_mul_field]
  have hev1 : deriv (fun x ↦ c₁ * w₁ x) = fun x ↦ c₁ * deriv w₁ x :=
    funext fun _ ↦ deriv_const_mul_field c₁
  have hev2 : deriv (fun x ↦ c₂ * w₂ x) = fun x ↦ c₂ * deriv w₂ x :=
    funext fun _ ↦ deriv_const_mul_field c₂
  have hd2 : deriv (deriv fun x ↦ c₁ * w₁ x + c₂ * w₂ x) z =
      c₁ * deriv (deriv w₁) z + c₂ * deriv (deriv w₂) z := by
    have h1 : ContDiffAt ℂ 2 (fun x ↦ c₁ * w₁ x) z := (analyticAt_const.mul ha₁).contDiffAt
    have h2 : ContDiffAt ℂ 2 (fun x ↦ c₂ * w₂ x) z := (analyticAt_const.mul ha₂).contDiffAt
    rw [TauCeti.deriv_deriv_fun_add h1 h2, hev1, hev2, deriv_const_mul_field,
      deriv_const_mul_field]
  rw [hd2, hd1]
  linear_combination c₁ * hw₁.right z hz + c₂ * hw₂.right z hz

/-- Sum of two solutions of Heun's equation on an open set `U`. -/
theorem add {a q α β γ δ : ℂ} {w₁ w₂ : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw₁ : IsHeunSolutionOn a q α β γ δ w₁ U)
    (hw₂ : IsHeunSolutionOn a q α β γ δ w₂ U) :
    IsHeunSolutionOn a q α β γ δ (w₁ + w₂) U :=
  (hw₁.linearComb 1 1 hUo hw₂).congr hUo fun _ _ ↦ by simp

/-- Constant scalar multiple of a solution of Heun's equation on an open set `U`. -/
theorem smul {a q α β γ δ : ℂ} (c : ℂ) {w : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw : IsHeunSolutionOn a q α β γ δ w U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ c * w z) U :=
  (hw.linearComb c 0 hUo (zero a q α β γ δ U)).congr hUo fun _ _ ↦ by ring

/-- Negation of a solution of Heun's equation on an open set `U`. -/
theorem neg {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hw : IsHeunSolutionOn a q α β γ δ w U) :
    IsHeunSolutionOn a q α β γ δ (-w) U :=
  (hw.smul (-1) hUo).congr hUo fun _ _ ↦ by simp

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

/-! ### Four singular points and the accessory parameter -/

/-- **The accessory parameter** (Ronveaux Part A, §1.1, p. 7; Kristensson §4.4.1, p. 56). A
Fuchsian equation with singular points `0, 1, a, ∞` and exponents `{0, 1 - γ}`, `{0, 1 - δ}`,
`{0, 1 - ε}`, `{α, β}` has `w`-coefficient `C₀/z + C₁/(z - 1) + C_a/(z - a)` with
`C₀ + C₁ + C_a = 0` and `C₁ + a C_a = αβ`; it equals Heun's coefficient
`(αβz - q)/(z(z - 1)(z - a))` with `q = -a C₀`, and when `a ≠ 0` the map `(C₀, C₁, C_a) ↦ q`
is injective on such triples. -/
theorem heun_accessory_parameter {a α β C₀ C₁ Ca : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    (hsum : C₀ + C₁ + Ca = 0) (hinf : C₁ + a * Ca = α * β) :
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ a →
      C₀ / z + C₁ / (z - 1) + Ca / (z - a) =
        (α * β * z - (-a * C₀)) / (z * (z - 1) * (z - a)))
    ∧ ∀ {D₀ D₁ Da : ℂ},
      D₀ + D₁ + Da = 0 → D₁ + a * Da = α * β → -a * D₀ = -a * C₀ →
      D₁ = C₁ ∧ Da = Ca := by
  refine ⟨fun z hz0 hz1' hza' ↦ ?_, fun {D₀ D₁ Da} hDsum hDinf hDq ↦ ?_⟩
  · have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
    have hza : z - a ≠ 0 := sub_ne_zero.mpr hza'
    field_simp [hz0, hz1, hza]
    linear_combination (z ^ 2 - (a + 1) * z) * hsum + z * hinf
  · have hD0 : D₀ = C₀ := mul_left_cancel₀ (neg_ne_zero.mpr ha₀) hDq
    have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
    have hDa : Da = Ca := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hDinf - hinf - (hDsum - hsum) + hD0 :
        (a - 1) * (Da - Ca) = 0)).resolve_left ha1')
    exact ⟨by linear_combination hDsum - hsum - hD0 - hDa, hDa⟩

/-- Without the Fuchs condition `C₀ + C₁ + C_a = 0`, no `q : ℂ` makes
`C₀/z + C₁/(z - 1) + C_a/(z - a) = (αβz - q)/(z(z - 1)(z - a))` hold identically off
`{0, 1, a}`. -/
theorem not_exists_heun_coeff_eq_of_sum_ne_zero {a α β C₀ C₁ Ca : ℂ}
    (hsum : C₀ + C₁ + Ca ≠ 0) :
    ¬ ∃ q : ℂ, ∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ a →
      C₀ / z + C₁ / (z - 1) + Ca / (z - a) = (α * β * z - q) / (z * (z - 1) * (z - a)) := by
  rintro ⟨q, hq⟩
  obtain ⟨z₁, hz1⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset ℂ)
  obtain ⟨z₂, hz2⟩ := Infinite.exists_notMem_finset (insert z₁ ({0, 1, a} : Finset ℂ))
  obtain ⟨z₃, hz3⟩ := Infinite.exists_notMem_finset (insert z₂ (insert z₁ ({0, 1, a} : Finset ℂ)))
  rw [Finset.mem_insert, not_or] at hz2 hz3
  rw [Finset.mem_insert, not_or] at hz3
  have hpoly : ∀ z : ℂ, z ∉ ({0, 1, a} : Finset ℂ) →
      (C₀ + C₁ + Ca) * z ^ 2 - (C₀ * (1 + a) + C₁ * a + Ca + α * β) * z + (a * C₀ + q) = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hmul := congrArg (fun x ↦ z * (z - 1) * (z - a) * x) (hq z hz.1 hz.2.1 hz.2.2)
    field_simp [hz.1, sub_ne_zero.mpr hz.2.1, sub_ne_zero.mpr hz.2.2] at hmul
    linear_combination hmul
  have hvan : (C₀ + C₁ + Ca) * ((z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃)) = 0 := by
    linear_combination (z₂ - z₃) * hpoly z₁ hz1 +
      (z₃ - z₁) * hpoly z₂ hz2.2 + (z₁ - z₂) * hpoly z₃ hz3.2.2
  have hne : (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz2.1)) (sub_ne_zero.mpr (Ne.symm hz3.2.1)))
    (sub_ne_zero.mpr (Ne.symm hz3.1))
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

/-- **Fuchs relation for Heun's equation**: for `A = {0, 1, a}` with `a ∉ {0, 1}`, exponents
`{0, 1 - γ}`, `{0, 1 - δ}`, `{0, 1 - ε}` (`ε = heunEps α β γ δ`), and `{α, β}` at `∞`, the
indicial polynomial at `∞` factors as `(X - α)(X - β)` and the total exponent sum is
`2 = #A - 1`. -/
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

private lemma fuchsian_zero_one_a_mul_alg {a α₀ β₀ : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {A₁ B₁ C₁ ρ ρ' : ℂ → ℂ}
    (hρ : ∀ c ∈ ({0, 1, a} : Finset ℂ),
      ∀ X : ℂ, X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c))
    (hαβ₀_sum : α₀ + β₀ = A₁ 0 + A₁ 1 + A₁ a - 1)
    (hαβ₀_mul : α₀ * β₀ = B₁ 0 + B₁ 1 + B₁ a + C₁ 1 + a * C₁ a) :
    let A : Finset ℂ := {0, 1, a}
    let C₁' : ℂ → ℂ := fun j ↦
      C₁ j + ∑ k ∈ A.erase j, (A₁ j * ρ k + ρ j * A₁ k + 2 * ρ j * ρ k) / (j - k)
    (α₀ + ρ 0 + ρ 1 + ρ a) * (β₀ + ρ 0 + ρ 1 + ρ a) = C₁' 1 + a * C₁' a := by
  intro A C₁'
  have hA1_root : ∀ c ∈ A, A₁ c = 1 - (ρ c + ρ' c) ∧ B₁ c = ρ c * ρ' c := fun c hc ↦
    ⟨by linear_combination hρ c hc 1 - hρ c hc 0, by linear_combination hρ c hc 0⟩
  have ⟨hA0, hB0⟩ := hA1_root 0 (by simp [A])
  have ⟨hA1, hB1⟩ := hA1_root 1 (by simp [A])
  have ⟨hAa, hBa⟩ := hA1_root a (by simp [A])
  have he1 : ∑ k ∈ A.erase 1, (A₁ 1 * ρ k + ρ 1 * A₁ k + 2 * ρ 1 * ρ k) / (1 - k) =
      (A₁ 1 * ρ 0 + ρ 1 * A₁ 0 + 2 * ρ 1 * ρ 0) / (1 - 0) +
        (A₁ 1 * ρ a + ρ 1 * A₁ a + 2 * ρ 1 * ρ a) / (1 - a) := by
    rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]; simp
  have hea : ∑ k ∈ A.erase a, (A₁ a * ρ k + ρ a * A₁ k + 2 * ρ a * ρ k) / (a - k) =
      (A₁ a * ρ 0 + ρ a * A₁ 0 + 2 * ρ a * ρ 0) / (a - 0) +
        (A₁ a * ρ 1 + ρ a * A₁ 1 + 2 * ρ a * ρ 1) / (a - 1) := by
    rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]; simp
  dsimp only [C₁']; rw [he1, hea, ← sub_eq_zero,
    show (α₀ + ρ 0 + ρ 1 + ρ a) * (β₀ + ρ 0 + ρ 1 + ρ a) =
      α₀ * β₀ + (α₀ + β₀) * (ρ 0 + ρ 1 + ρ a) + (ρ 0 + ρ 1 + ρ a) ^ 2 by ring,
    hαβ₀_mul, hαβ₀_sum, hA0, hA1, hAa, hB0, hB1, hBa]
  field_simp [ha₀, sub_ne_zero.mpr ha₁, sub_ne_zero.mpr ha₁.symm]; ring

private lemma fuchsian_zero_one_a_coeff_eq {a α β : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {A₁ B₁ C₁ ρ : ℂ → ℂ} {C₁' : ℂ → ℂ}
    (hC₁' : ∀ j, C₁' j =
      C₁ j + ∑ k ∈ ({0, 1, a} : Finset ℂ).erase j,
        (A₁ j * ρ k + ρ j * A₁ k + 2 * ρ j * ρ k) / (j - k))
    (hC01a : C₁' 0 + C₁' 1 + C₁' a = 0) (hαβ_mul : C₁' 1 + a * C₁' a = α * β)
    (hB1' : ∀ c ∈ ({0, 1, a} : Finset ℂ), B₁ c + A₁ c * ρ c + ρ c * (ρ c - 1) = 0)
    (hε : heunEps α β (A₁ 0 + 2 * ρ 0) (A₁ 1 + 2 * ρ 1) = A₁ a + 2 * ρ a)
    {z : ℂ} (hz0 : z ∈ slitPlane) (hz1 : z - 1 ∈ slitPlane) (hza : z - a ∈ slitPlane) :
    (∑ c ∈ ({0, 1, a} : Finset ℂ), (A₁ c + 2 * ρ c) / (z - c) =
        (A₁ 0 + 2 * ρ 0) / z + (A₁ 1 + 2 * ρ 1) / (z - 1) +
          heunEps α β (A₁ 0 + 2 * ρ 0) (A₁ 1 + 2 * ρ 1) / (z - a)) ∧
      (∑ c ∈ ({0, 1, a} : Finset ℂ),
          ((B₁ c + A₁ c * ρ c + ρ c * (ρ c - 1)) / (z - c) ^ 2 +
            (C₁ c + ∑ k ∈ ({0, 1, a} : Finset ℂ).erase c,
              (A₁ c * ρ k + ρ c * A₁ k + 2 * ρ c * ρ k) / (c - k)) / (z - c)) =
        (α * β * z - (-a * C₁' 0)) / (z * (z - 1) * (z - a))) := by
  refine ⟨by rw [sum_01a ha₀ ha₁, sub_zero, hε], ?_⟩
  have hacc := (heun_accessory_parameter ha₀ ha₁ hC01a hαβ_mul).left
  rw [sum_01a ha₀ ha₁, hB1' 0 (by simp), hB1' 1 (by simp), hB1' a (by simp),
    zero_div, zero_div, zero_div, zero_add, zero_add, zero_add, sub_zero]
  rw [← hC₁' 0, ← hC₁' 1, ← hC₁' a]
  exact hacc z (slitPlane_ne_zero hz0) (sub_ne_zero.mp (slitPlane_ne_zero hz1))
    (sub_ne_zero.mp (slitPlane_ne_zero hza))

private lemma fuchsian_zero_one_a_ode_equiv {a α β : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {A₁ B₁ C₁ ρ : ℂ → ℂ} (hCsum : ∑ c ∈ ({0, 1, a} : Finset ℂ), C₁ c = 0)
    (hC01a :
      (C₁ 0 + ∑ k ∈ ({0, 1, a} : Finset ℂ).erase 0,
        (A₁ 0 * ρ k + ρ 0 * A₁ k + 2 * ρ 0 * ρ k) / (0 - k)) +
      (C₁ 1 + ∑ k ∈ ({0, 1, a} : Finset ℂ).erase 1,
        (A₁ 1 * ρ k + ρ 1 * A₁ k + 2 * ρ 1 * ρ k) / (1 - k)) +
      (C₁ a + ∑ k ∈ ({0, 1, a} : Finset ℂ).erase a,
        (A₁ a * ρ k + ρ a * A₁ k + 2 * ρ a * ρ k) / (a - k)) = 0)
    (hαβ_mul : α * β =
      (C₁ 1 + ∑ k ∈ ({0, 1, a} : Finset ℂ).erase 1,
        (A₁ 1 * ρ k + ρ 1 * A₁ k + 2 * ρ 1 * ρ k) / (1 - k)) +
      a * (C₁ a + ∑ k ∈ ({0, 1, a} : Finset ℂ).erase a,
        (A₁ a * ρ k + ρ a * A₁ k + 2 * ρ a * ρ k) / (a - k)))
    (hB1' : ∀ c ∈ ({0, 1, a} : Finset ℂ), B₁ c + A₁ c * ρ c + ρ c * (ρ c - 1) = 0)
    (hε : heunEps α β (A₁ 0 + 2 * ρ 0) (A₁ 1 + 2 * ρ 1) = A₁ a + 2 * ρ a)
    {U : Set ℂ} (hUo : IsOpen U)
    (hU : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U) :
    let A : Finset ℂ := {0, 1, a}
    let A₁' : ℂ → ℂ := fun j ↦ A₁ j + 2 * ρ j
    let C₁' : ℂ → ℂ := fun j ↦
      C₁ j + ∑ k ∈ A.erase j, (A₁ j * ρ k + ρ j * A₁ k + 2 * ρ j * ρ k) / (j - k)
    let w : ℂ → ℂ := fun z ↦ z ^ ρ 0 * (z - 1) ^ ρ 1 * (z - a) ^ ρ a * u z
    DifferentiableOn ℂ w U ∧
      ((∀ z ∈ U, deriv (deriv w) z + (∑ c ∈ A, A₁ c / (z - c)) * deriv w z +
          (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) ↔
        IsHeunSolutionOn a (-a * C₁' 0) α β (A₁' 0) (A₁' 1) u U) := by
  intro A A₁' C₁' w
  rcases fuchsian_mul_cpow_prod A₁ B₁ C₁ ρ hCsum hUo (mem_slitPlane_01a hU) hu
    with ⟨hw_diff', _, _, hiff⟩
  have hPeq : ∀ z : ℂ, (∏ c ∈ A, (z - c) ^ ρ c) * u z = w z := fun z ↦ by
    dsimp only [A, w]; rw [prod_01a ha₀ ha₁, sub_zero]
  refine ⟨hw_diff'.congr fun z _ ↦ (hPeq z).symm, ?_⟩
  have hode_eq : (∀ z ∈ U, deriv (deriv w) z + (∑ c ∈ A, A₁ c / (z - c)) * deriv w z +
        (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) ↔
      ∀ z ∈ U, deriv (deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ ρ c) * u x)) z +
        (∑ c ∈ A, A₁ c / (z - c)) * deriv (fun x ↦ (∏ c ∈ A, (x - c) ^ ρ c) * u x) z +
        (∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) *
          ((∏ c ∈ A, (z - c) ^ ρ c) * u z) = 0 := forall₂_congr fun z hz ↦ by
    rw [secondOrderODE_eq_of_eventuallyEq
      (Filter.eventually_of_mem (hUo.mem_nhds hz) fun x _ ↦ (hPeq x).symm)]
  rw [hode_eq, hiff]
  have hfg : ∀ z ∈ U, (∑ c ∈ A, A₁' c / (z - c) =
        A₁' 0 / z + A₁' 1 / (z - 1) + heunEps α β (A₁' 0) (A₁' 1) / (z - a)) ∧
      (∑ c ∈ A, ((B₁ c + A₁ c * ρ c + ρ c * (ρ c - 1)) / (z - c) ^ 2 + C₁' c / (z - c)) =
        (α * β * z - (-a * C₁' 0)) / (z * (z - 1) * (z - a))) := fun z hz ↦
    fuchsian_zero_one_a_coeff_eq ha₀ ha₁ (fun _ ↦ rfl) hC01a hαβ_mul.symm hB1' hε
      (hU z hz).1 (hU z hz).2.1 (hU z hz).2.2
  exact ⟨fun h ↦ ⟨hu, fun z hz ↦ by
      rcases hfg z hz with ⟨hf_eq, hg_eq⟩
      have hz_eq := h z hz; dsimp only [A₁', C₁'] at hf_eq hg_eq hz_eq
      rwa [hf_eq, hg_eq] at hz_eq⟩,
    fun h z hz ↦ by
      rcases hfg z hz with ⟨hf_eq, hg_eq⟩
      dsimp only [A₁', C₁'] at hf_eq hg_eq ⊢
      rw [hf_eq, hg_eq]; exact h.right z hz⟩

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
      (∀ X : ℂ, X ^ 2 + (1 - (A₁ 0 + A₁ 1 + A₁ a)) * X +
          (B₁ 0 + B₁ 1 + B₁ a + C₁ 1 + a * C₁ a) =
        (X - (α - ρ 0 - ρ 1 - ρ a)) * (X - (β - ρ 0 - ρ 1 - ρ a))) ∧
      ∀ {u : ℂ → ℂ}, DifferentiableOn ℂ u U →
        let w : ℂ → ℂ := fun z ↦ z ^ ρ 0 * (z - 1) ^ ρ 1 * (z - a) ^ ρ a * u z
        DifferentiableOn ℂ w U ∧
          ((∀ z ∈ U,
              deriv (deriv w) z +
                (∑ c ∈ ({0, 1, a} : Finset ℂ), A₁ c / (z - c)) * deriv w z +
                (∑ c ∈ ({0, 1, a} : Finset ℂ),
                  (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) ↔
            IsHeunSolutionOn a q α β γ δ u U) := by
  -- Compute shifted exponents `(γ, δ, ε, α, β)` and solve the quadratic indicial equation at `∞`.
  let A : Finset ℂ := {0, 1, a}
  let A₁' : ℂ → ℂ := fun j ↦ A₁ j + 2 * ρ j
  let B₁' : ℂ → ℂ := fun j ↦ B₁ j + A₁ j * ρ j + ρ j * (ρ j - 1)
  let C₁' : ℂ → ℂ := fun j ↦
    C₁ j + ∑ k ∈ A.erase j, (A₁ j * ρ k + ρ j * A₁ k + 2 * ρ j * ρ k) / (j - k)
  have hA1' : ∀ c ∈ A, A₁' c = 1 + ρ c - ρ' c := fun c hc ↦ by
    have hA : A₁ c = 1 - (ρ c + ρ' c) := by linear_combination hρ c hc 1 - hρ c hc 0
    dsimp only [A₁']; rw [hA]; ring
  have hB1' : ∀ c ∈ A, B₁' c = 0 := fun c hc ↦ by
    have hA : A₁ c = 1 - (ρ c + ρ' c) := by linear_combination hρ c hc 1 - hρ c hc 0
    have hB : B₁ c = ρ c * ρ' c := by linear_combination hρ c hc 0
    dsimp only [B₁']; rw [hA, hB]; ring
  have hC01a : C₁' 0 + C₁' 1 + C₁' a = 0 := by
    rw [← sum_01a ha₀ ha₁ C₁']
    exact (fuchsian_mul_cpow_prod A₁ B₁ C₁ ρ hCsum isOpen_empty
      (fun _ h ↦ False.elim h) (differentiableOn_const 0)).2.1
  let b₀ := 1 - (A₁ 0 + A₁ 1 + A₁ a)
  let c₀ := B₁ 0 + B₁ 1 + B₁ a + C₁ 1 + a * C₁ a
  obtain ⟨α₀, hr₀⟩ := exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.isSquare (discrim 1 b₀ c₀))
  let β₀ := -b₀ - α₀
  have hinf₀ : ∀ X : ℂ, X ^ 2 + b₀ * X + c₀ = (X - α₀) * (X - β₀) := fun X ↦ by
    dsimp only [β₀]; linear_combination hr₀
  let α := α₀ + ρ 0 + ρ 1 + ρ a; let β := β₀ + ρ 0 + ρ 1 + ρ a
  have hαβ_sum : α + β = A₁' 0 + A₁' 1 + A₁' a - 1 := by
    dsimp only [α, β, A₁']; linear_combination hinf₀ 1 - hinf₀ 0
  have hαβ_mul : α * β = C₁' 1 + a * C₁' a :=
    fuchsian_zero_one_a_mul_alg ha₀ ha₁ hρ (by linear_combination hinf₀ 1 - hinf₀ 0)
      (by linear_combination -(hinf₀ 0))
  have hε : heunEps α β (A₁' 0) (A₁' 1) = A₁' a := by
    dsimp only [heunEps]; linear_combination hαβ_sum
  exact ⟨-a * C₁' 0, α, β, A₁' 0, A₁' 1, hA1' 0 (by simp [A]), hA1' 1 (by simp [A]),
    hε.trans (hA1' a (by simp [A])), fun X ↦ by
      simpa only [show α - ρ 0 - ρ 1 - ρ a = α₀ by dsimp [α]; ring,
        show β - ρ 0 - ρ 1 - ρ a = β₀ by dsimp [β]; ring] using hinf₀ X,
    fun hu ↦ fuchsian_zero_one_a_ode_equiv ha₀ ha₁ hCsum hC01a hαβ_mul hB1' hε hUo hU hu⟩

private theorem mobius_to_heun_aux {S : Finset ℂ} {A₁ B₁ C₁ Af Bf Cf ρ ρ' : ℂ → ℂ}
    {k l m n a : ℂ} (hD : k * n - l * m ≠ 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hCsum' : ∑ c ∈ ({0, 1, a} : Finset ℂ), Cf c = 0)
    (hρ : ∀ c ∈ ({0, 1, a} : Finset ℂ),
      ∀ X : ℂ, X ^ 2 + (Af c - 1) * X + Bf c = (X - ρ c) * (X - ρ' c))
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
    ∃ q α β γ δ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧
      γ = 1 + ρ 0 - ρ' 0 ∧
      δ = 1 + ρ 1 - ρ' 1 ∧
      heunEps α β γ δ = 1 + ρ a - ρ' a ∧
      (∀ X : ℂ, X ^ 2 + (1 - (Af 0 + Af 1 + Af a)) * X +
          (Bf 0 + Bf 1 + Bf a + Cf 1 + a * Cf a) =
        (X - (α - ρ 0 - ρ 1 - ρ a)) * (X - (β - ρ 0 - ρ 1 - ρ a))) ∧
      ∀ {w : ℂ → ℂ},
        DifferentiableOn ℂ w ((fun ζ ↦ (k * ζ + l) / (m * ζ + n)) '' U) →
        (∀ z ∈ (fun ζ ↦ (k * ζ + l) / (m * ζ + n)) '' U,
          deriv (deriv w) z + (∑ c ∈ S, A₁ c / (z - c)) * deriv w z +
            (∑ c ∈ S, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) →
        let T : ℂ → ℂ := fun ζ ↦ (k * ζ + l) / (m * ζ + n)
        let u : ℂ → ℂ :=
          fun ζ ↦ ζ ^ (-ρ 0) * (ζ - 1) ^ (-ρ 1) * (ζ - a) ^ (-ρ a) * w (T ζ)
        IsHeunSolutionOn a q α β γ δ u U ∧
          ∀ ζ ∈ U, w (T ζ) = ζ ^ ρ 0 * (ζ - 1) ^ ρ 1 * (ζ - a) ^ ρ a * u ζ := by
  obtain ⟨q, α, β, γ, δ, hγ, hδ, hε, hinf_poly, hred⟩ :=
    fuchsian_zero_one_a_to_heun ha0 ha1 Af Bf Cf ρ ρ' hCsum' hρ hUo hU
  refine ⟨q, α, β, γ, δ, ha0, ha1, hγ, hδ, hε, hinf_poly, fun {w} hw hode ↦ ?_⟩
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
  rw [secondOrderODE_eq_of_eventuallyEq (Filter.eventually_of_mem (hUo.mem_nhds hζ) hback)]
  have hvx := (hv_iff.mpr fun y hy ↦ hode (T y) (Set.mem_image_of_mem _ hy)) ζ hζ
  dsimp only at hvx
  rwa [hfx_eq ζ hζ, hgx_eq ζ hζ] at hvx

private lemma fuchsian_three_finite_inf_poly {p₀ p₁ p₃ : ℂ} (hp01 : p₀ ≠ p₁)
    (hp03 : p₀ ≠ p₃) (hp13 : p₁ ≠ p₃) {A₁ B₁ C₁ : ℂ → ℂ} {α β : ℂ} {ρp0 ρp1 ρp3 : ℂ}
    (hCsum : ∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), C₁ c = 0)
    (hinf' : ∀ X : ℂ, X ^ 2 + (1 - (A₁ p₀ + A₁ p₁ + A₁ p₃)) * X +
        (B₁ p₀ + B₁ p₁ + B₁ p₃ + (p₁ - p₀) ^ 2 * C₁ p₁ / (p₁ - p₀) +
          (p₃ - p₀) / (p₁ - p₀) * ((p₁ - p₀) ^ 2 * C₁ p₃ / (p₁ - p₀))) =
      (X - (α - ρp0 - ρp1 - ρp3)) * (X - (β - ρp0 - ρp1 - ρp3))) :
    ∀ X : ℂ, X ^ 2 + (1 - (A₁ p₀ + A₁ p₁ + A₁ p₃)) * X +
        (B₁ p₀ + p₀ * C₁ p₀ + (B₁ p₁ + p₁ * C₁ p₁) + (B₁ p₃ + p₃ * C₁ p₃)) =
      (X - (α - ρp0 - ρp1 - ρp3)) * (X - (β - ρp0 - ρp1 - ρp3)) := by
  intro X
  have h10 : p₁ - p₀ ≠ 0 := sub_ne_zero.mpr hp01.symm
  have hC013 : C₁ p₀ + C₁ p₁ + C₁ p₃ = 0 := by
    rw [Finset.sum_insert (by simp [hp01, hp03]), Finset.sum_insert (by simp [hp13]),
      Finset.sum_singleton] at hCsum
    linear_combination hCsum
  have hCeq : (p₁ - p₀) ^ 2 * C₁ p₁ / (p₁ - p₀) +
      (p₃ - p₀) / (p₁ - p₀) * ((p₁ - p₀) ^ 2 * C₁ p₃ / (p₁ - p₀)) =
      p₀ * C₁ p₀ + p₁ * C₁ p₁ + p₃ * C₁ p₃ := by
    field_simp [h10]; linear_combination -p₀ * hC013
  have h := hinf' X
  rw [add_assoc (B₁ p₀ + B₁ p₁ + B₁ p₃), hCeq] at h
  linear_combination h

/-- **Reduction of a Fuchsian equation with three finite singular points `{p₀, p₁, p₃}`
and `∞` to Heun's equation**: given exponents `{ρ(c), ρ'(c)}` at `c ∈ {p₀, p₁, p₃}`,
sending `(p₀, p₁, p₃)` to `(0, 1, a)` via `T(ζ) = (p₁ - p₀) ζ + p₀`
(`a = (p₃ - p₀) / (p₁ - p₀) ∉ {0, 1}`) and factoring out
`ζ^{ρ(p₀)} (ζ - 1)^{ρ(p₁)} (ζ - a)^{ρ(p₃)}` transforms every solution `w` on `T '' U` into a
solution `u` of Heun's equation on `U` with `γ = 1 + ρ(p₀) - ρ'(p₀)`, `δ = 1 + ρ(p₁) - ρ'(p₁)`,
`ε = 1 + ρ(p₃) - ρ'(p₃)`, and `{α - ∑ ρ, β - ∑ ρ}` the exponents at `∞`. -/
theorem fuchsian_three_finite_to_heun {p₀ p₁ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp03 : p₀ ≠ p₃) (hp13 : p₁ ≠ p₃)
    (A₁ B₁ C₁ ρ ρ' : ℂ → ℂ) (hCsum : ∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), C₁ c = 0)
    (hρ : ∀ c ∈ ({p₀, p₁, p₃} : Finset ℂ),
      ∀ X : ℂ, X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c))
    {U : Set ℂ} (hUo : IsOpen U)
    (hU : ∀ ζ ∈ U, ζ ∈ slitPlane ∧ ζ - 1 ∈ slitPlane ∧
      ζ - (p₃ - p₀) / (p₁ - p₀) ∈ slitPlane) :
    let a : ℂ := (p₃ - p₀) / (p₁ - p₀)
    let T : ℂ → ℂ := fun ζ ↦ (p₁ - p₀) * ζ + p₀
    ∃ q α β γ δ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧
      γ = 1 + ρ p₀ - ρ' p₀ ∧
      δ = 1 + ρ p₁ - ρ' p₁ ∧
      heunEps α β γ δ = 1 + ρ p₃ - ρ' p₃ ∧
      (∀ X : ℂ,
        X ^ 2 + (1 - (A₁ p₀ + A₁ p₁ + A₁ p₃)) * X +
          (B₁ p₀ + p₀ * C₁ p₀ + (B₁ p₁ + p₁ * C₁ p₁) + (B₁ p₃ + p₃ * C₁ p₃)) =
          (X - (α - ρ p₀ - ρ p₁ - ρ p₃)) * (X - (β - ρ p₀ - ρ p₁ - ρ p₃))) ∧
      ∀ {w : ℂ → ℂ}, DifferentiableOn ℂ w (T '' U) →
        (∀ z ∈ T '' U,
          deriv (deriv w) z +
            (∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ), A₁ c / (z - c)) * deriv w z +
            (∑ c ∈ ({p₀, p₁, p₃} : Finset ℂ),
              (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) →
        let u : ℂ → ℂ :=
          fun ζ ↦ ζ ^ (-ρ p₀) * (ζ - 1) ^ (-ρ p₁) * (ζ - a) ^ (-ρ p₃) * w (T ζ)
        IsHeunSolutionOn a q α β γ δ u U ∧
          ∀ ζ ∈ U, w (T ζ) = ζ ^ ρ p₀ * (ζ - 1) ^ ρ p₁ * (ζ - a) ^ ρ p₃ * u ζ := by
  -- Pull back along the affine map `ζ ↦ (p₁ - p₀) ζ + p₀`.
  intro a T
  have h10 : p₁ - p₀ ≠ 0 := sub_ne_zero.mpr hp01.symm
  have ha0 : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp03.symm) h10
  have ha1 : a ≠ 1 := fun h ↦
    hp13 (by have := (div_eq_one_iff_eq h10).mp h; linear_combination -this)
  have hD : (p₁ - p₀) * 1 - p₀ * 0 ≠ 0 := by simpa using h10
  rcases fuchsian_comp_mobius A₁ B₁ C₁ hCsum (k := p₁ - p₀) (l := p₀) (m := 0) (n := 1) hD with
    ⟨hCsum', _, _, hpt⟩
  have hS : ({p₀, p₁, p₃} : Finset ℂ).filter (fun _ ↦ p₁ - p₀ ≠ 0) = {p₀, p₁, p₃} := by
    ext c; simp [h10]
  dsimp only at hCsum' hpt
  simp only [↓reduceIte, zero_mul, sub_zero, one_mul] at hCsum' hpt
  rw [hS] at hCsum' hpt
  simp only [Finset.image_insert, Finset.image_singleton, sub_self, zero_div,
    div_self h10] at hCsum' hpt
  -- Reduce the pullback equation on `{0, 1, a, ∞}` to Heun's equation.
  let Af := fun c ↦ A₁ ((p₁ - p₀) * c + p₀); let Bf := fun c ↦ B₁ ((p₁ - p₀) * c + p₀)
  let Cf := fun c ↦ (p₁ - p₀) ^ 2 * C₁ ((p₁ - p₀) * c + p₀) / (p₁ - p₀)
  let ρtilde := fun c ↦ ρ ((p₁ - p₀) * c + p₀); let ρtilde' := fun c ↦ ρ' ((p₁ - p₀) * c + p₀)
  have hT0 : (p₁ - p₀) * 0 + p₀ = p₀ := by ring
  have hT1 : (p₁ - p₀) * 1 + p₀ = p₁ := by ring
  have hTa : (p₁ - p₀) * a + p₀ = p₃ := by dsimp only [a]; field_simp [h10]; ring
  have hρtilde : ∀ c ∈ ({0, 1, a} : Finset ℂ),
      ∀ X : ℂ, X ^ 2 + (Af c - 1) * X + Bf c = (X - ρtilde c) * (X - ρtilde' c) := by
    intro c hc X; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;>
      [simpa [Af, Bf, ρtilde, ρtilde', hT0] using hρ p₀ (by simp) X;
       simpa [Af, Bf, ρtilde, ρtilde', hT1] using hρ p₁ (by simp) X;
       simpa [Af, Bf, ρtilde, ρtilde', hTa] using hρ p₃ (by simp) X]
  have hxnotin : ∀ x ∈ U, x ∉ ({0, 1, a} : Finset ℂ) := fun x hx ↦ by
    rcases hU x hx with ⟨hx0, hx1, hxa⟩; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨slitPlane_ne_zero hx0, sub_ne_zero.mp (slitPlane_ne_zero hx1),
      sub_ne_zero.mp (slitPlane_ne_zero hxa)⟩
  obtain ⟨q, α, β, γ, δ, ha0', ha1', hγ, hδ, hε, hinf_poly, hrest⟩ :=
    mobius_to_heun_aux (S := {p₀, p₁, p₃}) (A₁ := A₁) (B₁ := B₁) (C₁ := C₁)
      (Af := Af) (Bf := Bf) (Cf := Cf) (ρ := ρtilde) (ρ' := ρtilde')
      hD ha0 ha1 (by simpa [Cf, a] using hCsum') hρtilde hUo (fun _ _ ↦ by simp) hU
      (fun x hx ↦ by simpa [Af, a] using (hpt x (hxnotin x hx)).2.2.1)
      (fun x hx ↦ by simpa [Bf, Cf, a] using (hpt x (hxnotin x hx)).2.2.2)
  have hT_eq : (fun ζ ↦ ((p₁ - p₀) * ζ + p₀) / ((0 : ℂ) * ζ + 1)) = T := by ext ζ; simp [T]
  simp only [ρtilde, ρtilde', hT0, hT1, hTa] at hγ hδ hε hinf_poly hrest
  refine ⟨q, α, β, γ, δ, ha0', ha1', hγ, hδ, hε,
    fuchsian_three_finite_inf_poly hp01 hp03 hp13 hCsum (fun X ↦ ?_), fun hw hode ↦ ?_⟩
  · simpa [Af, Bf, Cf, hT0, hT1, hTa] using hinf_poly X
  · rw [← hT_eq] at hw hode; simpa [hT_eq] using hrest hw hode

private lemma four_points_mobius_det_cross_ratio {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃) :
    let k := p₂ * (p₀ - p₁); let l := p₀ * (p₁ - p₂); let m := p₀ - p₁; let n := p₁ - p₂
    let a := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
    k * n - l * m ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 := by
  intro k l m n a
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hp01; have hn0 : n ≠ 0 := sub_ne_zero.mpr hp12
  have hp23' : p₂ - p₃ ≠ 0 := sub_ne_zero.mpr hp23
  refine ⟨?_, div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp03.symm) hn0)
      (mul_ne_zero hm0 hp23'), fun h ↦ ?_⟩
  · rw [show k * n - l * m = (p₀ - p₁) * (p₁ - p₂) * (p₂ - p₀) by dsimp only [k, l, m, n]; ring]
    exact mul_ne_zero (mul_ne_zero hm0 hn0) (sub_ne_zero.mpr hp02.symm)
  · dsimp only [a] at h; rw [div_eq_one_iff_eq (mul_ne_zero hm0 hp23')] at h
    exact absurd (mul_eq_zero.mp (by linear_combination h : (p₃ - p₁) * (p₀ - p₂) = 0))
      (by simp [sub_ne_zero.mpr hp13.symm, sub_ne_zero.mpr hp02])

private lemma four_points_invT_image {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) :
    let k := p₂ * (p₀ - p₁); let l := p₀ * (p₁ - p₂); let m := p₀ - p₁; let n := p₁ - p₂
    let a := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
    let invT : ℂ → ℂ := fun c ↦ (n * c - l) / (k - m * c)
    (({p₀, p₁, p₂, p₃} : Finset ℂ).filter (fun c ↦ k - m * c ≠ 0)).image invT = {0, 1, a} ∧
      -n / m ∉ ({0, 1, a} : Finset ℂ) := by
  intro k l m n a invT
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hp01; have hp23' : p₂ - p₃ ≠ 0 := sub_ne_zero.mpr hp23
  have hkm0 : k - m * p₀ ≠ 0 := by
    rw [show k - m * p₀ = (p₀ - p₁) * (p₂ - p₀) by dsimp only [k, m]; ring]
    exact mul_ne_zero hm0 (sub_ne_zero.mpr hp02.symm)
  have hkm1 : k - m * p₁ ≠ 0 := by
    rw [show k - m * p₁ = (p₀ - p₁) * (p₂ - p₁) by dsimp only [k, m]; ring]
    exact mul_ne_zero hm0 (sub_ne_zero.mpr hp12.symm)
  have hkm2 : k - m * p₂ = 0 := by dsimp only [k, m]; ring
  have hkm3 : k - m * p₃ ≠ 0 := by
    rw [show k - m * p₃ = (p₀ - p₁) * (p₂ - p₃) by dsimp only [k, m]; ring]
    exact mul_ne_zero hm0 hp23'
  have hS : ({p₀, p₁, p₂, p₃} : Finset ℂ).filter (fun c ↦ k - m * c ≠ 0) = {p₀, p₁, p₃} := by
    ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), absurd hkm2 hne, Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨Or.inl rfl, hkm0⟩, ⟨Or.inr (Or.inl rfl), hkm1⟩, ⟨Or.inr (Or.inr (Or.inr rfl)), hkm3⟩]
  have hi0 : invT p₀ = 0 := by
    dsimp only [invT]; rw [show n * p₀ - l = 0 by dsimp only [n, l]; ring, zero_div]
  have hi1 : invT p₁ = 1 := by dsimp only [invT, k, l, m, n]; rw [div_eq_one_iff_eq hkm1]; ring
  have hia : invT p₃ = a := by dsimp only [invT, a, k, l, m, n]; field_simp [hm0, hp23']
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [hS, Finset.image_insert, Finset.image_insert, Finset.image_singleton, hi0, hi1, hia]
  · have hmn' : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | ha
    · rw [h0] at hmn'; exact hp12 (sub_eq_zero.mp (by linear_combination hmn'))
    · rw [h1] at hmn'; exact hp02 (sub_eq_zero.mp (by linear_combination hmn'))
    · rw [ha] at hmn'; dsimp only [m, n, a] at hmn'
      have hm_eq := congrArg (fun x ↦ ((p₀ - p₁) * (p₂ - p₃)) * x) hmn'
      rw [show (p₀ - p₁) * (p₂ - p₃) *
            ((p₀ - p₁) * ((p₃ - p₀) * (p₁ - p₂) / ((p₀ - p₁) * (p₂ - p₃))) + (p₁ - p₂)) =
          (p₀ - p₁) * ((p₁ - p₂) * (p₂ - p₀)) by field_simp [hm0, hp23']; ring, mul_zero] at hm_eq
      exact hp12 (sub_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp hm_eq).resolve_left hm0)).resolve_right
          (sub_ne_zero.mpr hp02.symm)))

private lemma four_points_inf_B_eq {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃)
    {B₁ C₁ : ℂ → ℂ} (hCsum : C₁ p₀ + (C₁ p₁ + (C₁ p₂ + C₁ p₃)) = 0)
    (hinfB : B₁ p₀ + p₀ * C₁ p₀ + (B₁ p₁ + p₁ * C₁ p₁ +
      (B₁ p₂ + p₂ * C₁ p₂ + (B₁ p₃ + p₃ * C₁ p₃))) = 0)
    (hinfC : 2 * p₀ * B₁ p₀ + p₀ ^ 2 * C₁ p₀ + (2 * p₁ * B₁ p₁ + p₁ ^ 2 * C₁ p₁ +
      (2 * p₂ * B₁ p₂ + p₂ ^ 2 * C₁ p₂ + (2 * p₃ * B₁ p₃ + p₃ ^ 2 * C₁ p₃))) = 0) :
    let k := p₂ * (p₀ - p₁); let l := p₀ * (p₁ - p₂); let m := p₀ - p₁; let n := p₁ - p₂
    let a := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
    B₁ p₀ + B₁ p₁ + B₁ p₃ +
        (-2 * m * (k - m * p₁) * B₁ p₁ + (k - m * p₁) ^ 2 * C₁ p₁) / (k * n - l * m) +
        a * ((-2 * m * (k - m * p₃) * B₁ p₃ + (k - m * p₃) ^ 2 * C₁ p₃) / (k * n - l * m)) =
      B₁ p₂ := by
  intro k l m n a
  have hp02' : p₂ - p₀ ≠ 0 := sub_ne_zero.mpr hp02.symm
  rw [← sub_eq_zero]; apply mul_left_cancel₀ hp02'; rw [mul_zero]
  have hcomb : (p₂ - p₀) * (B₁ p₀ + B₁ p₁ + B₁ p₃ +
        (-2 * m * (k - m * p₁) * B₁ p₁ + (k - m * p₁) ^ 2 * C₁ p₁) / (k * n - l * m) +
        a * ((-2 * m * (k - m * p₃) * B₁ p₃ + (k - m * p₃) ^ 2 * C₁ p₃) / (k * n - l * m)) -
        B₁ p₂) =
      -(2 * p₀ * B₁ p₀ + p₀ ^ 2 * C₁ p₀ + (2 * p₁ * B₁ p₁ + p₁ ^ 2 * C₁ p₁ +
        (2 * p₂ * B₁ p₂ + p₂ ^ 2 * C₁ p₂ + (2 * p₃ * B₁ p₃ + p₃ ^ 2 * C₁ p₃)))) +
      (p₀ + p₂) * (B₁ p₀ + p₀ * C₁ p₀ + (B₁ p₁ + p₁ * C₁ p₁ +
        (B₁ p₂ + p₂ * C₁ p₂ + (B₁ p₃ + p₃ * C₁ p₃)))) -
      p₀ * p₂ * (C₁ p₀ + (C₁ p₁ + (C₁ p₂ + C₁ p₃))) := by
    dsimp only [a, k, l, m, n]
    field_simp [sub_ne_zero.mpr hp01, sub_ne_zero.mpr hp12, hp02', sub_ne_zero.mpr hp23]; ring
  rw [hcomb, hinfC, hinfB, hCsum]; ring

private lemma four_points_mobius_values {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) :
    let k := p₂ * (p₀ - p₁); let l := p₀ * (p₁ - p₂); let m := p₀ - p₁; let n := p₁ - p₂
    let a := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
    (∀ c' ∈ ({0, 1, a} : Finset ℂ), m * c' + n ≠ 0) ∧
      (k * 0 + l) / (m * 0 + n) = p₀ ∧ (k * 1 + l) / (m * 1 + n) = p₁ ∧
      (k * a + l) / (m * a + n) = p₃ := by
  intro k l m n a
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hp01
  obtain ⟨_, hm_n_notin⟩ := four_points_invT_image hp01 hp02 hp12 hp23
  have hm_ne : ∀ c' ∈ ({0, 1, a} : Finset ℂ), m * c' + n ≠ 0 := fun c' hc' hmn' ↦
    hm_n_notin ((show c' = -n / m by field_simp [hm0]; linear_combination hmn') ▸ hc')
  have hm_0 := hm_ne 0 (by simp)
  refine ⟨hm_ne, ?_, ?_, ?_⟩
  · dsimp only [k, l, m, n] at hm_0 ⊢; field_simp [hm_0]; ring
  · dsimp only [k, l, m, n]; rw [show (p₀ - p₁) * 1 + (p₁ - p₂) = p₀ - p₂ by ring]
    field_simp [sub_ne_zero.mpr hp02]; ring
  · dsimp only [k, l, m, n, a]
    field_simp [hm0, sub_ne_zero.mpr hp23, sub_ne_zero.mpr hp02.symm]; ring

private lemma four_points_inf_poly_finish {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    {A₁ B₁ C₁ : ℂ → ℂ} {α β ρ0 ρ1 ρ3 : ℂ}
    (hCsum : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), C₁ c = 0)
    (hinfA : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c = 2)
    (hinfB : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (B₁ c + c * C₁ c) = 0)
    (hinfC : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (2 * c * B₁ c + c ^ 2 * C₁ c) = 0)
    (hinf' : ∀ X : ℂ,
      let k := p₂ * (p₀ - p₁); let m := p₀ - p₁
      let a := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
      X ^ 2 + (1 - (A₁ p₀ + A₁ p₁ + A₁ p₃)) * X +
          (B₁ p₀ + B₁ p₁ + B₁ p₃ +
            (-2 * m * (k - m * p₁) * B₁ p₁ + (k - m * p₁) ^ 2 * C₁ p₁) /
              (k * (p₁ - p₂) - p₀ * (p₁ - p₂) * m) +
            a * ((-2 * m * (k - m * p₃) * B₁ p₃ + (k - m * p₃) ^ 2 * C₁ p₃) /
              (k * (p₁ - p₂) - p₀ * (p₁ - p₂) * m))) =
        (X - (α - ρ0 - ρ1 - ρ3)) * (X - (β - ρ0 - ρ1 - ρ3))) :
    ∀ X : ℂ, X ^ 2 + (A₁ p₂ - 1) * X + B₁ p₂ =
      (X - (α - ρ0 - ρ1 - ρ3)) * (X - (β - ρ0 - ρ1 - ρ3)) := by
  rw [Finset.sum_insert (by simp [hp01, hp02, hp03]), Finset.sum_insert (by simp [hp12, hp13]),
    Finset.sum_insert (by simp [hp23]), Finset.sum_singleton] at hCsum hinfA hinfB hinfC
  intro X
  have h := hinf' X; dsimp only at h
  rwa [show 1 - (A₁ p₀ + A₁ p₁ + A₁ p₃) = A₁ p₂ - 1 by linear_combination -hinfA,
    four_points_inf_B_eq hp01 hp02 hp12 hp23 hCsum hinfB hinfC] at h

private lemma four_points_hx_notin {p₀ p₁ p₂ p₃ : ℂ} (hp01 : p₀ ≠ p₁)
    {U : Set ℂ} (hUm : ∀ ζ ∈ U, (p₀ - p₁) * ζ + (p₁ - p₂) ≠ 0)
    (hU : ∀ ζ ∈ U, ζ ∈ slitPlane ∧ ζ - 1 ∈ slitPlane ∧
      ζ - ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃)) ∈ slitPlane) :
    let m := p₀ - p₁; let n := p₁ - p₂
    let a := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
    ∀ x ∈ U, x ∉ insert (-n / m) ({0, 1, a} : Finset ℂ) := fun x hx ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h0 ↦ hUm x hx (by rw [h0]; field_simp [sub_ne_zero.mpr hp01]; ring),
    slitPlane_ne_zero (hU x hx).1, sub_ne_zero.mp (slitPlane_ne_zero (hU x hx).2.1),
    sub_ne_zero.mp (slitPlane_ne_zero (hU x hx).2.2)⟩

private lemma zero_of_infBC_eq {S : Finset ℂ} {B₁ C₁ : ℂ → ℂ}
    (hinfB : ∑ c ∈ S, (B₁ c + c * C₁ c) = 0)
    (hinfC : ∑ c ∈ S, (2 * c * B₁ c + c ^ 2 * C₁ c) = 0)
    {k m D C₀ : ℂ} (hC0 : C₀ = (2 * k * m * ∑ c ∈ S, (B₁ c + c * C₁ c) -
      m ^ 2 * ∑ c ∈ S, (2 * c * B₁ c + c ^ 2 * C₁ c)) / D) : C₀ = 0 := by
  rw [hC0, hinfB, hinfC]; ring

/-- **Reduction of a general four-point Fuchsian equation `{p₀, p₁, p₂, p₃}`
(`∞` ordinary) to Heun's equation** (Ronveaux Part A, §2.3, (2.3.3)–(2.3.5), p. 19): given
exponents `{ρ(c), ρ'(c)}` at `c ∈ {p₀, p₁, p₃}`, the Möbius transformation sending
`(p₀, p₁, p₂, p₃)` to `(0, 1, ∞, a)` with cross-ratio
`a = ((p₃ - p₀)(p₁ - p₂)) / ((p₀ - p₁)(p₂ - p₃)) ∉ {0, 1}` together with the gauge factor
`ζ^{ρ(p₀)} (ζ - 1)^{ρ(p₁)} (ζ - a)^{ρ(p₃)}` carries every solution `w` on `T '' U` into a
solution `u` of Heun's equation on `U` with `γ = 1 + ρ(p₀) - ρ'(p₀)`, `δ = 1 + ρ(p₁) - ρ'(p₁)`,
`ε = 1 + ρ(p₃) - ρ'(p₃)`, and `{α - ∑ ρ, β - ∑ ρ}` the exponents at `p₂`. -/
theorem fuchsian_four_singular_points_to_heun {p₀ p₁ p₂ p₃ : ℂ}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp03 : p₀ ≠ p₃)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (A₁ B₁ C₁ ρ ρ' : ℂ → ℂ)
    (hCsum : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), C₁ c = 0)
    (hinfA : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c = 2)
    (hinfB : ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (B₁ c + c * C₁ c) = 0)
    (hinfC :
      ∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), (2 * c * B₁ c + c ^ 2 * C₁ c) = 0)
    (hρ : ∀ c ∈ ({p₀, p₁, p₃} : Finset ℂ),
      ∀ X : ℂ, X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c))
    {U : Set ℂ} (hUo : IsOpen U)
    (hUm : ∀ ζ ∈ U, (p₀ - p₁) * ζ + (p₁ - p₂) ≠ 0)
    (hU : ∀ ζ ∈ U, ζ ∈ slitPlane ∧ ζ - 1 ∈ slitPlane ∧
      ζ - ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃)) ∈ slitPlane) :
    let a : ℂ := ((p₃ - p₀) * (p₁ - p₂)) / ((p₀ - p₁) * (p₂ - p₃))
    let T : ℂ → ℂ := fun ζ ↦
      (p₂ * (p₀ - p₁) * ζ + p₀ * (p₁ - p₂)) / ((p₀ - p₁) * ζ + (p₁ - p₂))
    ∃ q α β γ δ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧
      γ = 1 + ρ p₀ - ρ' p₀ ∧
      δ = 1 + ρ p₁ - ρ' p₁ ∧
      heunEps α β γ δ = 1 + ρ p₃ - ρ' p₃ ∧
      (∀ X : ℂ, X ^ 2 + (A₁ p₂ - 1) * X + B₁ p₂ =
        (X - (α - ρ p₀ - ρ p₁ - ρ p₃)) * (X - (β - ρ p₀ - ρ p₁ - ρ p₃))) ∧
      ∀ {w : ℂ → ℂ}, DifferentiableOn ℂ w (T '' U) →
        (∀ z ∈ T '' U,
          deriv (deriv w) z +
            (∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ), A₁ c / (z - c)) * deriv w z +
            (∑ c ∈ ({p₀, p₁, p₂, p₃} : Finset ℂ),
              (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) * w z = 0) →
        let u : ℂ → ℂ :=
          fun ζ ↦ ζ ^ (-ρ p₀) * (ζ - 1) ^ (-ρ p₁) * (ζ - a) ^ (-ρ p₃) * w (T ζ)
        IsHeunSolutionOn a q α β γ δ u U ∧
          ∀ ζ ∈ U, w (T ζ) = ζ ^ ρ p₀ * (ζ - 1) ^ ρ p₁ * (ζ - a) ^ ρ p₃ * u ζ := by
  intro a T
  let k := p₂ * (p₀ - p₁); let l := p₀ * (p₁ - p₂); let m := p₀ - p₁; let n := p₁ - p₂
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hp01
  obtain ⟨hD, ha0, ha1⟩ := four_points_mobius_det_cross_ratio hp01 hp02 hp03 hp12 hp13 hp23
  obtain ⟨hAfin, hm_n_notin⟩ := four_points_invT_image hp01 hp02 hp12 hp23
  obtain ⟨hm_ne_01a, hT0, hT1, hTa⟩ := four_points_mobius_values hp01 hp02 hp12 hp23
  rcases fuchsian_comp_mobius A₁ B₁ C₁ hCsum (k := k) (l := l) (m := m) (n := n) hD with
    ⟨hCsum', _, hinf0, hpt⟩
  rcases hinf0 hm0 with ⟨_, _, hC0_val⟩
  let Af : ℂ → ℂ := fun c' ↦ if m * c' + n = 0 then 2 - ∑ c ∈ {p₀, p₁, p₂, p₃}, A₁ c
    else A₁ ((k * c' + l) / (m * c' + n))
  let Bf : ℂ → ℂ := fun c' ↦ if m * c' + n = 0 then ∑ c ∈ {p₀, p₁, p₂, p₃}, (B₁ c + c * C₁ c)
    else B₁ ((k * c' + l) / (m * c' + n))
  have hmn_zero : m * (-n / m) + n = 0 := by field_simp [hm0]; ring
  have hAf0 : Af (-n / m) = 0 := by simp [Af, hmn_zero, hinfA]
  have hBf0 : Bf (-n / m) = 0 := by simp [Bf, hmn_zero, hinfB]
  have hCf0 := zero_of_infBC_eq hinfB hinfC hC0_val
  dsimp only at hCf0
  simp only [hm0, ↓reduceIte] at hCsum' hpt; rw [hAfin] at hCsum' hpt
  rw [Finset.sum_insert hm_n_notin, show -(p₁ - p₂) / (p₀ - p₁) = -n / m from rfl, hCf0, zero_add]
    at hCsum'
  have hm_0 := hm_ne_01a 0 (by simp); have hm_1 := hm_ne_01a 1 (by simp)
  have hm_a := hm_ne_01a a (by dsimp only [a]; simp); dsimp only [a] at hm_a hTa
  have hx_notin := four_points_hx_notin hp01 hUm hU
  obtain ⟨q, α, β, γ, δ, ha0', ha1', hγ, hδ, hε, hinf_poly, hrest⟩ :=
    mobius_to_heun_aux (Af := Af) (Bf := Bf) hD ha0 ha1 hCsum'
      (ρ := fun c ↦ ρ ((k * c + l) / (m * c + n))) (ρ' := fun c ↦ ρ' ((k * c + l) / (m * c + n)))
      (fun c hc X ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · simp only [Af, Bf, k, l, m, n, hm_0, ↓reduceIte, hT0]; exact hρ p₀ (by simp) X
        · simp only [Af, Bf, k, l, m, n, hm_1, ↓reduceIte, hT1]; exact hρ p₁ (by simp) X
        · simp only [Af, Bf, k, l, m, n, hm_a, ↓reduceIte, hTa]; exact hρ p₃ (by simp) X)
      hUo hUm hU
      (fun x hx ↦ by
        have h := (hpt x (hx_notin x hx)).2.2.1
        rw [Finset.sum_insert hm_n_notin, show -(p₁ - p₂) / (p₀ - p₁) = -n / m from rfl] at h
        dsimp only [Af] at hAf0; rwa [hAf0, zero_div, zero_add] at h)
      (fun x hx ↦ by
        have h := (hpt x (hx_notin x hx)).2.2.2
        rw [Finset.sum_insert hm_n_notin, show -(p₁ - p₂) / (p₀ - p₁) = -n / m from rfl] at h
        dsimp only [Bf] at hBf0; rwa [hBf0, hCf0, zero_div, zero_div, zero_add, zero_add] at h)
  dsimp only [k, l, m, n] at hγ hδ hε hinf_poly hrest
  simp only [hT0, hT1, hTa] at hγ hδ hε hinf_poly hrest
  refine ⟨q, α, β, γ, δ, ha0', ha1', hγ, hδ, hε,
    four_points_inf_poly_finish hp01 hp02 hp03 hp12 hp13 hp23 hCsum hinfA hinfB hinfC fun X ↦ ?_,
    fun hw hode ↦ hrest hw hode⟩
  have hinf' := hinf_poly X; dsimp only [Af, Bf, k, l, m, n] at hinf'; dsimp only
  simpa only [hm_0, hm_1, hm_a, ↓reduceIte, hT0, hT1, hTa] using hinf'

/-! ### The normal form -/

private lemma heun_normal_form_q_coeffs {a q α β γ δ : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) :
    let ε := heunEps α β γ δ
    let A : Finset ℂ := {0, 1, a}
    let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else ε
    let C₁ : ℂ → ℂ := heunC1 a q α β
    let cA := -(γ * δ) / 2 - γ * ε / (2 * a) + q / a
    let cB := γ * δ / 2 - δ * ε / (2 * (a - 1)) - (q - α * β) / (a - 1)
    let cC := γ * ε / (2 * a) + δ * ε / (2 * (a - 1)) - (a * α * β - q) / (a * (a - 1))
    (-C₁ 0 + (1 / 2) * ∑ k ∈ A.erase 0, (A₁ 0 * A₁ k) / (0 - k) = cA) ∧
      (-C₁ 1 + (1 / 2) * ∑ k ∈ A.erase 1, (A₁ 1 * A₁ k) / (1 - k) = cB) ∧
      (-C₁ a + (1 / 2) * ∑ k ∈ A.erase a, (A₁ a * A₁ k) / (a - k) = cC) := by
  intro ε A A₁ C₁ cA cB cC
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]
    simp only [A₁, C₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_self, div_zero, sub_zero]
    dsimp only [cA]; field_simp [ha₀]; ring
  · rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]
    simp only [A₁, C₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_self, div_zero, sub_zero]
    dsimp only [cB]; field_simp [ha1']; ring
  · rw [Finset.sum_erase_eq_sub (by simp [A]), sum_01a ha₀ ha₁]
    simp only [A₁, C₁, heunC1, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_self, div_zero, sub_zero]
    dsimp only [cC]; field_simp [ha₀, ha1']; ring

private lemma heun_normal_form_ode_iff {a q α β γ δ : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {U : Set ℂ} (hU : IsOpen U)
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane)
    (W : ℂ → ℂ) :
    let ε := heunEps α β γ δ
    let A : Finset ℂ := {0, 1, a}
    let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else ε
    let B₁ : ℂ → ℂ := fun _ ↦ 0
    let C₁ : ℂ → ℂ := heunC1 a q α β
    ∀ z ∈ U,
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
  intro ε A A₁ B₁ C₁ z hz
  have hPeq : ∀ x : ℂ, (∏ c ∈ A, (x - c) ^ (-A₁ c / 2)) * W x =
      x ^ (-γ / 2) * (x - 1) ^ (-δ / 2) * (x - a) ^ (-ε / 2) * W x := fun x ↦ by
    rw [prod_01a ha₀ ha₁]; simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]
  rcases hU' z hz with ⟨hz0, hz1, hza⟩
  obtain ⟨hf_eq, hg_eq⟩ := heun_coeff_sums (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
    ha₀ ha₁ (slitPlane_ne_zero hz0) (sub_ne_zero.mp (slitPlane_ne_zero hz1))
    (sub_ne_zero.mp (slitPlane_ne_zero hza))
  dsimp only [A, A₁, ε, B₁, C₁] at hf_eq hg_eq hPeq ⊢
  rw [hf_eq, hg_eq, secondOrderODE_eq_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hz) fun x _ ↦ (hPeq x).symm)]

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
  -- Apply the general Fuchsian normal form to `A = {0, 1, a}` and match the three residues.
  intro ε cA cB cC
  let A : Finset ℂ := {0, 1, a}
  let A₁ : ℂ → ℂ := fun c ↦ if c = 0 then γ else if c = 1 then δ else ε
  let B₁ : ℂ → ℂ := fun _ ↦ 0
  let C₁ : ℂ → ℂ := heunC1 a q α β
  rcases fuchsian_normal_form A₁ B₁ C₁ (heunC1_sum ha₀ ha₁) hU (mem_slitPlane_01a hU') hW with
    ⟨hw_diff', hqsum, hiff⟩
  obtain ⟨hq0, hq1, hqa⟩ := heun_normal_form_q_coeffs (q := q) (α := α) (β := β) (γ := γ)
    (δ := δ) ha₀ ha₁
  have hPeq : ∀ z : ℂ, (∏ c ∈ A, (z - c) ^ (-A₁ c / 2)) * W z =
      z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z := fun z ↦ by
    rw [prod_01a ha₀ ha₁]; simp only [A₁, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]
  refine ⟨?_, ?_⟩
  · have hw_diff : DifferentiableOn ℂ
        (fun z ↦ z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) U :=
      hw_diff'.congr fun z _ ↦ (hPeq z).symm
    have heq_ode := heun_normal_form_ode_iff (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
      ha₀ ha₁ hU hU' W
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
      dsimp only [A] at hq0 hq1 hqa ⊢
      rw [sum_01a ha₀ ha₁, hq0, hq1, hqa]
      simp only [A₁, B₁, ↓reduceIte, one_ne_zero, ha₀, ha₁, sub_zero]; ring
    rw [hcoeff]
  · rw [sum_01a ha₀ ha₁, hq0, hq1, hqa] at hqsum; exact hqsum

/-- **Full-exponent power gauge**: multiplying `W` by the full-exponent prefactor
`P(z) = z^{-γ}(z - 1)^{-δ}(z - a)^{-ε}` (rather than half-exponents) yields a nonvanishing
factor `P(z) ≠ 0` and transforms the Heun operator on `P * W` into `P` times an operator whose
first-order coefficient is `-(γ/z + δ/(z - 1) + ε/(z - a))`. -/
theorem heun_operator_mul_prod_cpow_neg_eq {a q α β γ δ : ℂ} {U : Set ℂ} (hUo : IsOpen U)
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
  rcases hU' z hz with ⟨hz0, hz1, hza⟩
  have hz0' := slitPlane_ne_zero hz0
  have hz1' := slitPlane_ne_zero hz1
  have hza' := slitPlane_ne_zero hza
  have hPz : P z ≠ 0 := mul_ne_zero
    (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hz0')) (cpow_ne_zero_iff.mpr (Or.inl hz1')))
    (cpow_ne_zero_iff.mpr (Or.inl hza'))
  refine ⟨hPz, ?_⟩
  let L : ℂ → ℂ := fun x ↦ -(γ / x + δ / (x - 1) + ε / (x - a))
  have hP_d : ∀ {x : ℂ}, x ∈ U → HasDerivAt P (P x * L x) x := fun {x} hx ↦ by
    rcases hU' x hx with ⟨hx0, hx1, hxa⟩
    have h0 : HasDerivAt (fun y : ℂ ↦ y ^ (-γ)) (x ^ (-γ) * (-γ / x)) x := by
      simpa using hasDerivAt_sub_cpow (c₁ := 0) (ρ := -γ) (by simpa using hx0)
    have h1 := hasDerivAt_sub_cpow (c₁ := 1) (ρ := -δ) hx1
    have ha := hasDerivAt_sub_cpow (c₁ := a) (ρ := -ε) hxa
    refine ((h0.fun_mul h1).fun_mul ha).congr_deriv ?_
    dsimp only [P, L]; ring
  have hL_d : HasDerivAt L (γ / z ^ 2 + δ / (z - 1) ^ 2 + ε / (z - a) ^ 2) z := by
    have hd (c t : ℂ) (ht : z - t ≠ 0) : HasDerivAt (fun x ↦ c / (x - t)) (-c / (z - t) ^ 2) z :=
      ((hasDerivAt_const z c).div ((hasDerivAt_id z).sub_const t) ht).congr_deriv
        (by simp only [id, zero_mul, zero_sub, mul_one])
    have hd0 : HasDerivAt (fun x ↦ γ / x) (-γ / z ^ 2) z := by
      simpa only [sub_zero] using hd γ 0 (by simpa using hz0')
    refine ((hd0.add (hd δ 1 hz1')).add (hd ε a hza')).neg.congr_deriv ?_
    ring
  have hP_dd := hasDerivAt_deriv_of_eventually_hasDerivAt_mul
    (Filter.eventually_of_mem (hUo.mem_nhds hz) fun _ hx ↦ hP_d hx) hL_d
  have hPa : AnalyticAt ℂ P z :=
    ((analyticAt_id.cpow analyticAt_const hz0).mul
      ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hz1)).mul
      ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hza)
  have hW_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ W x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun _ hx ↦ hW.differentiableAt (hUo.mem_nhds hx)
  have hcomp := TauCeti.hasDerivAt_deriv_mul_comp
    (hPa.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (analyticAt_id.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hW_ev
    hPa.deriv.differentiableAt (by simp : DifferentiableAt ℂ (deriv (id : ℂ → ℂ)) z)
    ((hW.deriv hUo).differentiableAt (hUo.mem_nhds hz))
  have hev_d := TauCeti.deriv_mul_comp_eventuallyEq
    (hPa.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (analyticAt_id.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt) hW_ev
  rw [show (fun x ↦ P x * W x) = fun x ↦ P x * W (id x) from rfl, hev_d.eq_of_nhds,
    hcomp.deriv, deriv_id z, show deriv (deriv (id : ℂ → ℂ)) z = 0 by simp, one_pow, mul_one,
    mul_one, mul_zero, add_zero, hP_dd.deriv, (hP_d hz).deriv]
  dsimp only [id, L]; ring

end TauCeti
