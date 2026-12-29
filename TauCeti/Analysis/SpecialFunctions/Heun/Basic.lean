/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Heun's equation and the accessory parameter

Heun's equation (DLMF 31.2.1) is the second-order Fuchsian equation with the possible singular
points `0, 1, a, ∞` (distinct when `a ≠ 0, 1`; for special parameters some of them are
removable) and exponents `{0, 1 - γ}`, `{0, 1 - δ}`, `{0, 1 - ε}`, `{α, β}`:

`w'' + (γ/z + δ/(z - 1) + ε/(z - a)) w' + (αβz - q)/(z(z - 1)(z - a)) w = 0`,

where `ε = α + β + 1 - γ - δ` is fixed by the Fuchs relation. Besides `a` and the exponents it
contains the *accessory parameter* `q`, which the singular points and the exponents do not
determine.

## Main definitions

* `TauCeti.heunEps α β γ δ`: the fifth exponent parameter `ε = α + β + 1 - γ - δ`.
* `TauCeti.IsHeunSolutionOn a q α β γ δ w U`: `w` solves Heun's equation on the set `U`.
* `TauCeti.heunOperator a α β γ δ w z`: Heun's operator `D` of DLMF 31.10.4 applied to `w`, at `z`.

## Main results

* `TauCeti.heun_accessory_parameter`: a coefficient `C₀/z + C₁/(z - 1) + C_a/(z - a)` with
  `C₀ + C₁ + C_a = 0` (regularity at `∞`) and `C₁ + a C_a = αβ` (the exponents `α, β` at `∞`) is
  Heun's coefficient `(αβz - q)/(z(z - 1)(z - a))` with `q = -a C₀`, and for `a ≠ 1` the two
  conditions determine `C₁` and `C_a` from `C₀`. This is the algebraic step showing that the
  `w`-coefficient of such a Fuchsian equation is Heun's coefficient for one value of the free
  parameter `q`; it does not classify the equations with exactly four actual singularities.
* `TauCeti.isHeunSolutionOn_iff_eq_mul`: off `0`, `1` and `a`, Heun's equation is the eigenvalue
  equation `D w = q w` of Heun's operator `TauCeti.heunOperator`
  `D w = z (z - 1) (z - a) w'' + (γ (z - 1) (z - a) + δ z (z - a) + ε z (z - 1)) w' + αβ z w`.
* `TauCeti.isHeunSolutionOn_id`: `w(z) = z` solves Heun's equation off `{0, 1, a}` when
  `γ a = 0`, `γ + δ + ε + αβ = 0` and `q = -(γ (1 + a) + δ a + ε)`; for example for
  `(a, q, α, β, γ, δ) = (2, -3, -1, 1, 0, 2)`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, §1.1,
  (1.1.1)–(1.1.3), p. 7.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §4.4.1, (4.10),
  pp. 56–57.
* *NIST Digital Library of Mathematical Functions*, equation 31.2.1.

The solution predicate follows the design of `DLMF.Heun.IsHeunSolutionOn` and
`DLMF.Heun.heunEpsilon` in B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Heun/Basic/Definitions.lean`; no proofs were ported.
-/

public section

namespace TauCeti

@[expose] public section

/-- The fifth exponent parameter `ε = α + β + 1 - γ - δ` of Heun's equation, fixed by the Fuchs
relation (DLMF 31.2.1). -/
def heunEps (α β γ δ : ℂ) : ℂ := α + β + 1 - γ - δ

/-- **The Fuchs relation** for Heun's equation: `γ + δ + ε = α + β + 1`. -/
theorem add_add_heunEps (α β γ δ : ℂ) : γ + δ + heunEps α β γ δ = α + β + 1 := by
  rw [heunEps]
  ring

/-- Applying the Fuchs relation twice recovers the fourth exponent parameter. -/
@[simp] theorem heunEps_heunEps (α β γ δ : ℂ) : heunEps α β γ (heunEps α β γ δ) = δ := by
  linear_combination add_add_heunEps α β γ (heunEps α β γ δ) -
    add_add_heunEps α β γ δ

/-- Applying the Fuchs relation twice recovers the third exponent parameter. -/
@[simp] theorem heunEps_heunEps_left (α β γ δ : ℂ) : heunEps α β (heunEps α β γ δ) δ = γ := by
  rw [heunEps, heunEps]
  ring

/-- `ε` is symmetric in `α` and `β`. -/
theorem heunEps_comm (α β γ δ : ℂ) : heunEps β α γ δ = heunEps α β γ δ := by
  rw [heunEps, heunEps, add_comm β α]

/-- `ε` is symmetric in `γ` and `δ`. -/
theorem heunEps_swap (α β γ δ : ℂ) : heunEps α β δ γ = heunEps α β γ δ := by
  rw [heunEps, heunEps, sub_right_comm]

/-- Heun's equation (DLMF 31.2.1) holds for `w` on the set `U`: `w` is complex differentiable on
`U` and `w'' + (γ/z + δ/(z - 1) + ε/(z - a)) w' + (αβz - q)/(z(z - 1)(z - a)) w = 0` at each
point of `U`. It is meant for open sets `U` avoiding `0`, `1` and `a`. -/
def IsHeunSolutionOn (a q α β γ δ : ℂ) (w : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
    deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z
      + (α * β * z - q) / (z * (z - 1) * (z - a)) * w z = 0

end

variable {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U V : Set ℂ}

/-- Unfolding `IsHeunSolutionOn`. -/
theorem isHeunSolutionOn_iff :
    IsHeunSolutionOn a q α β γ δ w U ↔ DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
      deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z
        + (α * β * z - q) / (z * (z - 1) * (z - a)) * w z = 0 :=
  Iff.rfl

/-- **Heun's operator** (DLMF 31.10.4)
`D w = z (z - 1) (z - a) w'' + (γ (z - 1) (z - a) + δ z (z - a) + ε z (z - 1)) w' + αβ z w`,
evaluated at `z`. Off `0`, `1` and `a`, Heun's equation with accessory parameter `q` is the
eigenvalue equation `D w = q w` (`TauCeti.isHeunSolutionOn_iff_eq_mul`). -/
noncomputable def heunOperator (a α β γ δ : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (z - 1) * (z - a) * deriv (deriv w) z +
    (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) * deriv w z +
    α * β * z * w z

/-- Heun's operator, written out. -/
theorem heunOperator_apply (a α β γ δ : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    heunOperator a α β γ δ w z = z * (z - 1) * (z - a) * deriv (deriv w) z +
      (γ * (z - 1) * (z - a) + δ * z * (z - a) + heunEps α β γ δ * z * (z - 1)) * deriv w z +
      α * β * z * w z :=
  (rfl)

/-- Off the points `0`, `1` and `a`, Heun's equation is the eigenvalue equation `D w = q w` of
Heun's operator `D` (DLMF 31.10.4). -/
theorem isHeunSolutionOn_iff_eq_mul (hU : U ⊆ {0, 1, a}ᶜ) :
    IsHeunSolutionOn a q α β γ δ w U ↔ DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
      heunOperator a α β γ δ w z = q * w z := by
  rw [isHeunSolutionOn_iff]
  simp only [heunOperator_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  have h := hU hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h.2.1
  have ha : z - a ≠ 0 := sub_ne_zero.mpr h.2.2
  have h0 := h.1
  rw [← mul_right_inj' (mul_ne_zero (mul_ne_zero h0 h1) ha), mul_zero, ← sub_eq_zero (a := _ + _)]
  refine Eq.congr_left ?_
  field_simp
  ring

/-- A solution of Heun's equation on `U` is differentiable on `U`. -/
theorem IsHeunSolutionOn.differentiableOn (h : IsHeunSolutionOn a q α β γ δ w U) :
    DifferentiableOn ℂ w U :=
  h.1

/-- A solution of Heun's equation on `U` satisfies the equation at each point of `U`. -/
theorem IsHeunSolutionOn.eq (h : IsHeunSolutionOn a q α β γ δ w U) {z : ℂ} (hz : z ∈ U) :
    deriv (deriv w) z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * deriv w z
      + (α * β * z - q) / (z * (z - 1) * (z - a)) * w z = 0 :=
  h.2 z hz

/-- A solution of Heun's equation on `U` is a solution on every subset of `U`. -/
theorem IsHeunSolutionOn.mono (h : IsHeunSolutionOn a q α β γ δ w U) (hVU : V ⊆ U) :
    IsHeunSolutionOn a q α β γ δ w V :=
  ⟨h.differentiableOn.mono hVU, fun _ hz ↦ h.eq (hVU hz)⟩

/-- On an open set, a function that agrees with a solution of Heun's equation is a solution. -/
theorem IsHeunSolutionOn.congr {w' : ℂ → ℂ} (h : IsHeunSolutionOn a q α β γ δ w U)
    (hU : IsOpen U) (hw : Set.EqOn w w' U) : IsHeunSolutionOn a q α β γ δ w' U := by
  refine ⟨h.differentiableOn.congr fun z hz ↦ (hw hz).symm, fun z hz ↦ ?_⟩
  have e : w =ᶠ[nhds z] w' := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hw
  rw [← e.deriv_eq, ← e.deriv.deriv_eq, ← hw hz]
  exact h.eq hz

/-- Heun's equation depends on `α` and `β` only through `α + β` and `αβ`, so they can be
exchanged. -/
theorem isHeunSolutionOn_comm :
    IsHeunSolutionOn a q β α γ δ w U ↔ IsHeunSolutionOn a q α β γ δ w U := by
  rw [isHeunSolutionOn_iff, isHeunSolutionOn_iff, heunEps_comm, mul_comm β α]

/-- **The accessory parameter.** If `C₀ + C₁ + C_a = 0` and `C₁ + a C_a = αβ`, then
`C₀/z + C₁/(z - 1) + C_a/(z - a) = (αβz - q)/(z(z - 1)(z - a))` with `q = -a C₀` at every
`z ∉ {0, 1, a}`; and for `a ≠ 1` two triples satisfying the two conditions with the same `C₀`
coincide. These are the conditions on the `w`-coefficient of a Fuchsian equation with possible
singular points `0, 1, a, ∞` and exponents `{0, 1 - γ}`, `{0, 1 - δ}`, `{0, 1 - ε}`, `{α, β}`. -/
theorem heun_accessory_parameter {K : Type*} [Field K] {a α β C₀ C₁ Ca : K} (ha₁ : a ≠ 1)
    (hsum : C₀ + C₁ + Ca = 0) (hinf : C₁ + a * Ca = α * β) :
    (∀ z : K, z ≠ 0 → z ≠ 1 → z ≠ a →
      C₀ / z + C₁ / (z - 1) + Ca / (z - a) = (α * β * z - (-a * C₀)) / (z * (z - 1) * (z - a)))
    ∧ ∀ {D₀ D₁ Da : K}, D₀ + D₁ + Da = 0 → D₁ + a * Da = α * β → D₀ = C₀ →
      D₁ = C₁ ∧ Da = Ca := by
  refine ⟨fun z hz₀ hz₁ hza ↦ ?_, fun {D₀ D₁ Da} hDsum hDinf hD₀ ↦ ?_⟩
  · have h₁ : z - 1 ≠ 0 := sub_ne_zero.2 hz₁
    have ha : z - a ≠ 0 := sub_ne_zero.2 hza
    field_simp
    linear_combination (z ^ 2 - (1 + a) * z) * hsum + z * hinf
  · have hDa : Da = Ca := by
      have h : (a - 1) * (Da - Ca) = 0 := by linear_combination hDinf - hinf - hDsum + hsum + hD₀
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ha₁))
    exact ⟨by linear_combination hDsum - hsum - hD₀ - hDa, hDa⟩

/-- `w(z) = z` solves Heun's equation off `{0, 1, a}` when `γ a = 0`, `γ + δ + ε + αβ = 0` and
`q = -(γ (1 + a) + δ a + ε)`: these are the coefficients of `z⁰`, `z²` and `z¹` in
`γ (z - 1)(z - a) + δ z (z - a) + ε z (z - 1) + z (αβz - q) = 0`. For example
`(a, q, α, β, γ, δ) = (2, -3, -1, 1, 0, 2)`, with `ε = -1`. -/
theorem isHeunSolutionOn_id (hγ : γ * a = 0) (h₂ : γ + δ + heunEps α β γ δ + α * β = 0)
    (hq : q = -(γ * (1 + a) + δ * a + heunEps α β γ δ)) :
    IsHeunSolutionOn a q α β γ δ id {0, 1, a}ᶜ := by
  refine isHeunSolutionOn_iff.2 ⟨differentiableOn_id, fun z hz ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  obtain ⟨h₀, h₁, ha⟩ := hz
  have h₁' : z - 1 ≠ 0 := sub_ne_zero.2 h₁
  have ha' : z - a ≠ 0 := sub_ne_zero.2 ha
  rw [deriv_id', deriv_const, id, hq]
  field_simp
  linear_combination hγ + z ^ 2 * h₂

end TauCeti
