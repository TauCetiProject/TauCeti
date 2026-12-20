/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.Fuchsian
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Contour.PolarPart.PartialFraction

/-!
# Fuchsian equations with at most three singular points

A second-order Fuchsian equation `w'' + f(z) w' + g(z) w = 0` has coefficients in partial
fractions, `f(z) = ∑ A₁(c) / (z - c)` and `g(z) = ∑ (B₁(c) / (z - c)² + C₁(c) / (z - c))` with
`∑ C₁(c) = 0` (`TauCeti.fuchsian_partial_fractions`). With three singular points on the sphere
the exponents determine these coefficients, and the equation is Riemann's equation
(DLMF 15.11.1) with the same exponents.

For the singular points `α`, `β`, `∞` with exponents `{a₁, a₂}`, `{b₁, b₂}`, `{c₁, c₂}`,

`f(z) = (1 - a₁ - a₂)/(z - α) + (1 - b₁ - b₂)/(z - β)`,
`g(z) = ((α - β) a₁ a₂/(z - α) + (β - α) b₁ b₂/(z - β) + c₁ c₂) / ((z - α)(z - β))`,

and for three finite singular points `α`, `β`, `γ`, with `∞` an ordinary point,

`f(z) = (1 - a₁ - a₂)/(z - α) + (1 - b₁ - b₂)/(z - β) + (1 - c₁ - c₂)/(z - γ)`,
`g(z) = ((α - β)(α - γ) a₁ a₂/(z - α) + (β - α)(β - γ) b₁ b₂/(z - β)
  + (γ - α)(γ - β) c₁ c₂/(z - γ)) / ((z - α)(z - β)(z - γ))`.

In both cases the exponents sum to `1`.

## Main results

* `TauCeti.fuchsian_two_points_iff_riemann`: the equations in partial fractions with poles `α`, `β`
  and given exponents at `α`, `β`, `∞` are Riemann's equations with these exponents.
* `TauCeti.fuchsian_three_points_iff_riemann`: the same for three finite poles and an ordinary
  point `∞`.
* `TauCeti.exists_riemann_of_fuchsian_two_points`,
  `TauCeti.exists_riemann_of_fuchsian_three_points`: coefficients that are holomorphic off two,
  respectively three, regular singular points are those of Riemann's equation for some exponents.
* `TauCeti.exists_euler_of_fuchsian_one_point`: coefficients that are holomorphic off one regular
  singular point `c` are `(1 - ρ - ρ')/(z - c)` and `ρ ρ'/(z - c)²` for some exponents `ρ`, `ρ'`.

The solutions of Riemann's equation are expressed by those of the hypergeometric equation in
`TauCeti.riemannEquation_iff_hypergeometricEquation`. For two singular points `c`, `∞` the
solutions are in `TauCeti.Analysis.ODE.Complex.EulerEquation`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §10.7, p. 206.
* K. Iwasaki, H. Kimura, S. Shimomura, M. Yoshida, *From Gauss to Painlevé*, Vieweg, 1991,
  Chapter 2, Proposition 1.1.1, p. 28.
* Y. Haraoka, *Linear Differential Equations in the Complex Domain*, Lecture Notes in Mathematics
  2271, Springer, 2020, §7.2, p. 126.
* *NIST Digital Library of Mathematical Functions*, [§15.11](https://dlmf.nist.gov/15.11).
-/

public section

open Bornology Filter Topology

namespace TauCeti

/-! ### The coefficients in terms of the exponents -/

section Field

variable {K : Type*} [Field K]

/-- The coefficients of a monic quadratic polynomial in terms of its roots. -/
private theorem eq_and_eq_of_forall_mul_eq {r r' b c : K}
    (h : ∀ X, (X - r) * (X - r') = X ^ 2 + b * X + c) : b = -(r + r') ∧ c = r * r' :=
  ⟨by linear_combination h 0 - h 1, by linear_combination -h 0⟩

/-- Riemann's equation with singular points `α`, `β`, `∞` in partial fractions. -/
private theorem riemann_two_points_eq {α β z : K} (hα : z - α ≠ 0) (hβ : z - β ≠ 0)
    (B B' C E : K) (hC : E = B + B' + (α - β) * C) :
    B / (z - α) ^ 2 + C / (z - α) + (B' / (z - β) ^ 2 + -C / (z - β)) =
      ((α - β) * B / (z - α) + (β - α) * B' / (z - β) + E) / ((z - α) * (z - β)) := by
  rw [hC]
  field_simp
  ring

/-- **A Fuchsian equation with singular points `α`, `β`, `∞` is determined by its exponents**, and
it is Riemann's equation. Let `α ≠ β`. The functions `f` and `g` have the partial fractions of a
Fuchsian equation with poles `α`, `β`, with exponents `ρ c`, `ρ' c` at `c ∈ {α, β}` and `σ`, `σ'`
at `∞`, if and only if these six exponents sum to `1` and `f`, `g` are the coefficients of
Riemann's equation with singular points `α`, `β`, `∞` and these exponents. -/
theorem fuchsian_two_points_iff_riemann [DecidableEq K] {α β : K} (hαβ : α ≠ β) (ρ ρ' : K → K)
    (σ σ' : K) {f g : K → K} :
    (∃ A₁ B₁ C₁ : K → K, ∑ c ∈ {α, β}, C₁ c = 0 ∧
      (∀ c ∈ ({α, β} : Finset K), ∀ X,
        (X - ρ c) * (X - ρ' c) = X ^ 2 + (A₁ c - 1) * X + B₁ c) ∧
      (∀ X, (X - σ) * (X - σ') =
        X ^ 2 + (1 - ∑ c ∈ {α, β}, A₁ c) * X + ∑ c ∈ {α, β}, (B₁ c + c * C₁ c)) ∧
      ∀ z ∉ ({α, β} : Finset K), f z = ∑ c ∈ {α, β}, A₁ c / (z - c) ∧
        g z = ∑ c ∈ {α, β}, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) ↔
    ρ α + ρ' α + ρ β + ρ' β + σ + σ' = 1 ∧ ∀ z ∉ ({α, β} : Finset K),
      f z = (1 - ρ α - ρ' α) / (z - α) + (1 - ρ β - ρ' β) / (z - β) ∧
        g z = ((α - β) * ρ α * ρ' α / (z - α) + (β - α) * ρ β * ρ' β / (z - β) + σ * σ') /
          ((z - α) * (z - β)) := by
  have hne : α - β ≠ 0 := sub_ne_zero.2 hαβ
  simp only [Finset.sum_pair hαβ, Finset.mem_insert, Finset.mem_singleton, not_or,
    forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨A₁, B₁, C₁, hC, ⟨hα, hβ⟩, hσ, h⟩
    obtain ⟨hAα, hBα⟩ := eq_and_eq_of_forall_mul_eq hα
    obtain ⟨hAβ, hBβ⟩ := eq_and_eq_of_forall_mul_eq hβ
    obtain ⟨hA, hB⟩ := eq_and_eq_of_forall_mul_eq hσ
    refine ⟨by linear_combination hAα + hAβ + hA, fun z hz => ?_⟩
    obtain ⟨hf, hg⟩ := h z hz
    have e := riemann_two_points_eq (sub_ne_zero.2 hz.1) (sub_ne_zero.2 hz.2) (B₁ α) (B₁ β)
      (C₁ α) (σ * σ') (by linear_combination -hB + β * hC)
    rw [hf, hg, eq_neg_of_add_eq_zero_right hC, e, hBα, hBβ, sub_eq_iff_eq_add.1 hAα,
      sub_eq_iff_eq_add.1 hAβ]
    constructor <;> ring
  · rintro ⟨hsum, h⟩
    refine ⟨fun c => 1 - ρ c - ρ' c, fun c => ρ c * ρ' c,
      fun c => (if c = α then 1 else -1) * ((σ * σ' - ρ α * ρ' α - ρ β * ρ' β) / (α - β)),
      ?_, ⟨fun X => by ring, fun X => by ring⟩, fun X => ?_, fun z hz => ⟨(h z hz).1, ?_⟩⟩
    · simp [hαβ.symm]
    · simp only [ite_true, hαβ.symm, ite_false]
      field_simp
      linear_combination -X * (α - β) * hsum
    · have e := riemann_two_points_eq (sub_ne_zero.2 hz.1) (sub_ne_zero.2 hz.2) (ρ α * ρ' α)
        (ρ β * ρ' β) ((σ * σ' - ρ α * ρ' α - ρ β * ρ' β) / (α - β)) (σ * σ') (by field_simp; ring)
      rw [(h z hz).2]
      simp only [ite_true, hαβ.symm, ite_false, one_mul, neg_one_mul]
      rw [e]
      ring

/-- Riemann's equation with singular points `α`, `β`, `γ` in partial fractions. The three
hypotheses say that the right side has the residues `C`, `C'`, `C''`. -/
private theorem riemann_three_points_eq {α β γ z : K} (hαβ : α - β ≠ 0) (hαγ : α - γ ≠ 0)
    (hβγ : β - γ ≠ 0) (hα : z - α ≠ 0) (hβ : z - β ≠ 0) (hγ : z - γ ≠ 0) {B B' B'' C C' C'' : K}
    (hC : C = -((2 * α - β - γ) * B + (β - γ) * B' + (γ - β) * B'') / ((α - β) * (α - γ)))
    (hC' : C' = ((2 * β - α - γ) * B' + (α - γ) * B + (γ - α) * B'') / ((α - β) * (β - γ)))
    (hC'' : C'' = -((2 * γ - α - β) * B'' + (α - β) * B + (β - α) * B') /
      ((α - γ) * (β - γ))) :
    B / (z - α) ^ 2 + C / (z - α) + (B' / (z - β) ^ 2 + C' / (z - β) +
      (B'' / (z - γ) ^ 2 + C'' / (z - γ))) =
      ((α - β) * (α - γ) * B / (z - α) + (β - α) * (β - γ) * B' / (z - β) +
        (γ - α) * (γ - β) * B'' / (z - γ)) / ((z - α) * (z - β) * (z - γ)) := by
  rw [hC, hC', hC'']
  field_simp
  ring

/-- **A Fuchsian equation with three finite singular points is determined by its exponents**, and
it is Riemann's equation. Let `α`, `β`, `γ` be distinct. The functions `f` and `g` have the partial
fractions of a Fuchsian equation with poles `α`, `β`, `γ`, with exponents `ρ c`, `ρ' c` at
`c ∈ {α, β, γ}` and with `∞` as an ordinary point, if and only if these six exponents sum to `1` and
`f`, `g` are the coefficients of Riemann's equation with singular points `α`, `β`, `γ` and these
exponents. That `∞` is an ordinary point is expressed by the equations `∑ A₁(c) = 2`,
`∑ (B₁(c) + c C₁(c)) = 0` and `∑ (2 c B₁(c) + c² C₁(c)) = 0`, which say that `z f(z) → 2` and that
`z⁴ g(z)` is bounded near `∞`. -/
theorem fuchsian_three_points_iff_riemann [DecidableEq K] {α β γ : K} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) (ρ ρ' : K → K) {f g : K → K} :
    (∃ A₁ B₁ C₁ : K → K, ∑ c ∈ {α, β, γ}, C₁ c = 0 ∧
      (∀ c ∈ ({α, β, γ} : Finset K), ∀ X,
        (X - ρ c) * (X - ρ' c) = X ^ 2 + (A₁ c - 1) * X + B₁ c) ∧
      ∑ c ∈ {α, β, γ}, A₁ c = 2 ∧ ∑ c ∈ {α, β, γ}, (B₁ c + c * C₁ c) = 0 ∧
      ∑ c ∈ {α, β, γ}, (2 * c * B₁ c + c ^ 2 * C₁ c) = 0 ∧
      ∀ z ∉ ({α, β, γ} : Finset K), f z = ∑ c ∈ {α, β, γ}, A₁ c / (z - c) ∧
        g z = ∑ c ∈ {α, β, γ}, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) ↔
    ρ α + ρ' α + ρ β + ρ' β + ρ γ + ρ' γ = 1 ∧ ∀ z ∉ ({α, β, γ} : Finset K),
      f z = (1 - ρ α - ρ' α) / (z - α) + (1 - ρ β - ρ' β) / (z - β) +
          (1 - ρ γ - ρ' γ) / (z - γ) ∧
        g z = ((α - β) * (α - γ) * ρ α * ρ' α / (z - α) +
          (β - α) * (β - γ) * ρ β * ρ' β / (z - β) +
            (γ - α) * (γ - β) * ρ γ * ρ' γ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) := by
  have h₁ : α - β ≠ 0 := sub_ne_zero.2 hαβ
  have h₂ : α - γ ≠ 0 := sub_ne_zero.2 hαγ
  have h₃ : β - γ ≠ 0 := sub_ne_zero.2 hβγ
  have hα' : α ∉ ({β, γ} : Finset K) := by simp [hαβ, hαγ]
  simp only [Finset.sum_insert hα', Finset.sum_pair hβγ, Finset.mem_insert, Finset.mem_singleton,
    not_or, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨A₁, B₁, C₁, hC, ⟨hα, hβ, hγ⟩, hA, hB, hD, h⟩
    obtain ⟨hAα, hBα⟩ := eq_and_eq_of_forall_mul_eq hα
    obtain ⟨hAβ, hBβ⟩ := eq_and_eq_of_forall_mul_eq hβ
    obtain ⟨hAγ, hBγ⟩ := eq_and_eq_of_forall_mul_eq hγ
    refine ⟨by linear_combination hAα + hAβ + hAγ - hA, fun z ⟨hzα, hzβ, hzγ⟩ => ?_⟩
    obtain ⟨hf, hg⟩ := h z ⟨hzα, hzβ, hzγ⟩
    have e := riemann_three_points_eq h₁ h₂ h₃ (sub_ne_zero.2 hzα) (sub_ne_zero.2 hzβ)
      (sub_ne_zero.2 hzγ) (B := B₁ α) (B' := B₁ β) (B'' := B₁ γ)
      (C := C₁ α) (C' := C₁ β) (C'' := C₁ γ)
      (by field_simp; linear_combination hD - (β + γ) * hB + β * γ * hC)
      (by field_simp; linear_combination -hD + (α + γ) * hB - α * γ * hC)
      (by field_simp; linear_combination hD - (α + β) * hB + α * β * hC)
    rw [hf, hg, e, hBα, hBβ, hBγ, sub_eq_iff_eq_add.1 hAα, sub_eq_iff_eq_add.1 hAβ,
      sub_eq_iff_eq_add.1 hAγ]
    constructor <;> ring
  · rintro ⟨hsum, h⟩
    set Cα := -((2 * α - β - γ) * (ρ α * ρ' α) + (β - γ) * (ρ β * ρ' β) +
      (γ - β) * (ρ γ * ρ' γ)) / ((α - β) * (α - γ)) with hCα
    set Cβ := ((2 * β - α - γ) * (ρ β * ρ' β) + (α - γ) * (ρ α * ρ' α) +
      (γ - α) * (ρ γ * ρ' γ)) / ((α - β) * (β - γ)) with hCβ
    set Cγ := -((2 * γ - α - β) * (ρ γ * ρ' γ) + (α - β) * (ρ α * ρ' α) +
      (β - α) * (ρ β * ρ' β)) / ((α - γ) * (β - γ)) with hCγ
    refine ⟨fun c => 1 - ρ c - ρ' c, fun c => ρ c * ρ' c,
      fun c => if c = α then Cα else if c = β then Cβ else Cγ, ?_,
      ⟨fun X => by ring, fun X => by ring, fun X => by ring⟩, by linear_combination -hsum, ?_, ?_,
      fun z hz => ⟨by rw [(h z hz).1, add_assoc], ?_⟩⟩ <;>
      simp only [ite_true, hαβ.symm, hαγ.symm, hβγ.symm, ite_false]
    · rw [hCα, hCβ, hCγ]
      field_simp
      ring
    · rw [hCα, hCβ, hCγ]
      field_simp
      ring
    · rw [hCα, hCβ, hCγ]
      field_simp
      ring
    · rw [riemann_three_points_eq h₁ h₂ h₃ (sub_ne_zero.2 hz.1) (sub_ne_zero.2 hz.2.1)
        (sub_ne_zero.2 hz.2.2) hCα hCβ hCγ, (h z hz).2]
      ring

end Field

/-! ### From the coefficients to Riemann's equation -/

/-- Every monic quadratic polynomial over `ℂ` has two roots, counted with multiplicity. -/
private theorem exists_forall_mul_eq (b c : ℂ) :
    ∃ r r' : ℂ, ∀ X, (X - r) * (X - r') = X ^ 2 + b * X + c := by
  obtain ⟨r, r', hs, hp⟩ := exists_add_eq_and_mul_eq_of_isSquare_discrim (s := -b) (p := c)
    (IsAlgClosed.isSquare _)
  exact ⟨r, r', fun X => by linear_combination -X * hs + hp⟩

/-- **The Euler equation from the singular points `c`, `∞`.** Let `f` and `g` be holomorphic off
`c`, meromorphic at `c` with order at least `-1`, respectively `-2`, and let `f(z) → 0` and
`z g(z) → 0` as `z → ∞`. Then `f(z) = (1 - ρ - ρ')/(z - c)` and `g(z) = ρ ρ'/(z - c)²` for some
exponents `ρ`, `ρ'`. -/
theorem exists_euler_of_fuchsian_one_point {c : ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {c}ᶜ) (hg : DifferentiableOn ℂ g {c}ᶜ)
    (hfm : MeromorphicAt f c) (hgm : MeromorphicAt g c)
    (hfo : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hgo : ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g c)
    (hf₀ : Tendsto f (cobounded ℂ) (𝓝 0)) (hg₀ : Tendsto (fun z ↦ z * g z) (cobounded ℂ) (𝓝 0)) :
    ∃ ρ ρ' : ℂ, ∀ z, z ≠ c →
      f z = (1 - ρ - ρ') / (z - c) ∧ g z = ρ * ρ' / (z - c) ^ 2 := by
  obtain ⟨A₁, B₁, C₁, hC, h⟩ := fuchsian_partial_fractions (A := {c}) (by simpa using hf)
    (by simpa using hg) (by simpa using hfm) (by simpa using hgm) (by simpa using hfo)
    (by simpa using hgo) hf₀ hg₀
  obtain ⟨ρ, ρ', hρ⟩ := exists_forall_mul_eq (A₁ c - 1) (B₁ c)
  obtain ⟨hA, hB⟩ := eq_and_eq_of_forall_mul_eq hρ
  refine ⟨ρ, ρ', fun z hz => ?_⟩
  obtain ⟨hf, hg⟩ := h z (by simpa using hz)
  simp only [Finset.sum_singleton] at hC hf hg
  rw [hf, hg, hC, hB, sub_eq_iff_eq_add.1 hA, zero_div, add_zero]
  exact ⟨by ring, rfl⟩

/-- **Riemann's equation from the singular points `α`, `β`, `∞`.** Let `f` and `g` be holomorphic
off `{α, β}`, meromorphic at `α` and `β` with order at least `-1`, respectively `-2`, and let
`f(z) → 0` and `z g(z) → 0` as `z → ∞`. Then for some exponents with sum `1`, `f` and `g` are the
coefficients of Riemann's equation with singular points `α`, `β`, `∞`. For `α = β` this is the
Euler equation, `TauCeti.exists_euler_of_fuchsian_one_point`. -/
theorem exists_riemann_of_fuchsian_two_points {α β : ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {α, β}ᶜ) (hg : DifferentiableOn ℂ g {α, β}ᶜ)
    (hfm : ∀ c ∈ ({α, β} : Set ℂ), MeromorphicAt f c)
    (hgm : ∀ c ∈ ({α, β} : Set ℂ), MeromorphicAt g c)
    (hfo : ∀ c ∈ ({α, β} : Set ℂ), ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hgo : ∀ c ∈ ({α, β} : Set ℂ), ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g c)
    (hf₀ : Tendsto f (cobounded ℂ) (𝓝 0)) (hg₀ : Tendsto (fun z ↦ z * g z) (cobounded ℂ) (𝓝 0)) :
    ∃ a₁ a₂ b₁ b₂ c₁ c₂ : ℂ, a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1 ∧ ∀ z, z ≠ α → z ≠ β →
      f z = (1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) ∧
        g z = ((α - β) * a₁ * a₂ / (z - α) + (β - α) * b₁ * b₂ / (z - β) + c₁ * c₂) /
          ((z - α) * (z - β)) := by
  rcases eq_or_ne α β with rfl | hαβ
  · obtain ⟨ρ, ρ', h⟩ := exists_euler_of_fuchsian_one_point (by simpa using hf) (by simpa using hg)
      (hfm α (by simp)) (hgm α (by simp)) (hfo α (by simp)) (hgo α (by simp)) hf₀ hg₀
    refine ⟨1 + ρ + ρ', 0, 0, 0, -ρ, -ρ', by ring, fun z hz _ ↦ ?_⟩
    rw [(h z hz).1, (h z hz).2]
    constructor <;> ring
  obtain ⟨A₁, B₁, C₁, hC, h⟩ := fuchsian_partial_fractions (A := {α, β}) (by simpa using hf)
    (by simpa using hg) (by simpa using hfm) (by simpa using hgm) (by simpa using hfo)
    (by simpa using hgo) hf₀ hg₀
  choose ρ ρ' hρ using fun c => exists_forall_mul_eq (A₁ c - 1) (B₁ c)
  obtain ⟨σ, σ', hσ⟩ := exists_forall_mul_eq (1 - ∑ c ∈ {α, β}, A₁ c)
    (∑ c ∈ {α, β}, (B₁ c + c * C₁ c))
  obtain ⟨hsum, hR⟩ := (fuchsian_two_points_iff_riemann hαβ ρ ρ' σ σ').1
    ⟨A₁, B₁, C₁, hC, fun c _ => hρ c, hσ, h⟩
  exact ⟨ρ α, ρ' α, ρ β, ρ' β, σ, σ', hsum, fun z hα hβ => hR z (by simp [hα, hβ])⟩

/-- If `∑ C(c) = 0` and `z³ ∑ (B(c)/(z - c)² + C(c)/(z - c)) → 0` as `z → ∞`, then the next two
coefficients of the expansion in `1/z` vanish. -/
private theorem sum_eq_zero_of_tendsto_pow_three_mul {A : Finset ℂ} {B C : ℂ → ℂ} {g : ℂ → ℂ}
    (hC : ∑ c ∈ A, C c = 0)
    (h : ∀ z ∉ A, g z = ∑ c ∈ A, (B c / (z - c) ^ 2 + C c / (z - c)))
    (hg : Tendsto (fun z => z ^ 3 * g z) (cobounded ℂ) (𝓝 0)) :
    ∑ c ∈ A, (B c + c * C c) = 0 ∧ ∑ c ∈ A, (2 * c * B c + c ^ 2 * C c) = 0 := by
  have hi (c : ℂ) : Tendsto (fun z : ℂ => (z - c)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded c)
  let E (c z : ℂ) : ℂ :=
    (1 + c * (z - c)⁻¹) * ((2 * c + c ^ 2 * (z - c)⁻¹) * B c + c ^ 2 * C c)
  have hE : Tendsto (fun z => ∑ c ∈ A, E c z) (cobounded ℂ)
      (𝓝 (∑ c ∈ A, (2 * c * B c + c ^ 2 * C c))) := by
    refine tendsto_finsetSum A fun c _ => ?_
    have := (((hi c).const_mul c).const_add 1).mul
      (((((hi c).const_mul (c ^ 2)).const_add (2 * c)).mul_const (B c)).add_const (c ^ 2 * C c))
    simpa only [mul_zero, add_zero, one_mul] using this
  -- The expansion `z³ g(z) = z ∑ (B(c) + c C(c)) + ∑ E(c, z)`.
  have hexp : ∀ᶠ z in cobounded ℂ,
      z ^ 3 * g z = z * ∑ c ∈ A, (B c + c * C c) + ∑ c ∈ A, E c z := by
    filter_upwards [isBounded_def.mp A.finite_toSet.isBounded] with z hz
    have hz' : z ^ 3 * g z = z ^ 2 * ∑ c ∈ A, C c + z * ∑ c ∈ A, (B c + c * C c) +
        ∑ c ∈ A, E c z := by
      rw [h z hz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have : z - c ≠ 0 := sub_ne_zero.2 fun e => hz (e ▸ hc)
      simp only [E]
      field_simp
      ring
    rw [hz', hC, mul_zero, zero_add]
  have h₁ : ∑ c ∈ A, (B c + c * C c) = 0 := by
    have hz := tendsto_inv₀_cobounded (α := ℂ)
    refine tendsto_nhds_unique (tendsto_const_nhds (f := cobounded ℂ))
      (((hz.mul (hg.sub hE)).congr' ?_).trans (by simp))
    filter_upwards [hexp, eventually_ne_cobounded 0] with z he hz₀
    rw [he]
    field_simp
    ring
  refine ⟨h₁, tendsto_nhds_unique hE (hg.congr' ?_)⟩
  filter_upwards [hexp] with z he
  rw [he, h₁, mul_zero, zero_add]

/-- **Riemann's equation from three finite singular points.** Let `α`, `β`, `γ` be distinct, let
`f` and `g` be holomorphic off `{α, β, γ}` and meromorphic at these points with order at least
`-1`, respectively `-2`, and let `z f(z) → 2` and `z³ g(z) → 0` as `z → ∞`, as happens when `∞` is
an ordinary point of `w'' + f w' + g w = 0`. Then for some exponents with sum `1`, `f` and `g` are
the coefficients of Riemann's equation with singular points `α`, `β`, `γ`. -/
theorem exists_riemann_of_fuchsian_three_points {α β γ : ℂ} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {α, β, γ}ᶜ) (hg : DifferentiableOn ℂ g {α, β, γ}ᶜ)
    (hfm : ∀ c ∈ ({α, β, γ} : Set ℂ), MeromorphicAt f c)
    (hgm : ∀ c ∈ ({α, β, γ} : Set ℂ), MeromorphicAt g c)
    (hfo : ∀ c ∈ ({α, β, γ} : Set ℂ), ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hgo : ∀ c ∈ ({α, β, γ} : Set ℂ), ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g c)
    (hf₀ : Tendsto (fun z ↦ z * f z) (cobounded ℂ) (𝓝 2))
    (hg₀ : Tendsto (fun z ↦ z ^ 3 * g z) (cobounded ℂ) (𝓝 0)) :
    ∃ a₁ a₂ b₁ b₂ c₁ c₂ : ℂ, a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1 ∧ ∀ z, z ≠ α → z ≠ β → z ≠ γ →
      f z = (1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ) ∧
        g z = ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
          (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) := by
  have hi := tendsto_inv₀_cobounded (α := ℂ)
  have hf₀' : Tendsto f (cobounded ℂ) (𝓝 0) := by
    refine ((hi.mul hf₀).congr' ?_).trans (by simp)
    filter_upwards [eventually_ne_cobounded 0] with z hz
    field_simp
  have hg₀' : Tendsto (fun z ↦ z * g z) (cobounded ℂ) (𝓝 0) := by
    refine (((hi.pow 2).mul hg₀).congr' ?_).trans (by simp)
    filter_upwards [eventually_ne_cobounded 0] with z hz
    field_simp
  obtain ⟨A₁, B₁, C₁, hC, h⟩ := fuchsian_partial_fractions (A := {α, β, γ}) (by simpa using hf)
    (by simpa using hg) (by simpa using hfm) (by simpa using hgm) (by simpa using hfo)
    (by simpa using hgo) hf₀' hg₀'
  obtain ⟨hB, hD⟩ := sum_eq_zero_of_tendsto_pow_three_mul hC (fun z hz => (h z hz).2) hg₀
  have hA : ∑ c ∈ {α, β, γ}, A₁ c = 2 := by
    refine tendsto_nhds_unique (tendsto_mul_sum_div_sub_cobounded id A₁) (hf₀.congr' ?_)
    filter_upwards [isBounded_def.mp ({α, β, γ} : Finset ℂ).finite_toSet.isBounded] with z hz
    rw [(h z hz).1]
    simp only [id]
  choose ρ ρ' hρ using fun c => exists_forall_mul_eq (A₁ c - 1) (B₁ c)
  obtain ⟨hsum, hR⟩ := (fuchsian_three_points_iff_riemann hαβ hαγ hβγ ρ ρ').1
    ⟨A₁, B₁, C₁, hC, fun c _ => hρ c, hA, hB, hD, h⟩
  exact ⟨ρ α, ρ' α, ρ β, ρ' β, ρ γ, ρ' γ, hsum, fun z hα hβ hγ => hR z (by simp [hα, hβ, hγ])⟩

end TauCeti
