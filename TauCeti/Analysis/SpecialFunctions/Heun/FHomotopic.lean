/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# F-homotopic transformations of Heun's equation

Multiplying a solution of Heun's equation by a power of `z`, `z - 1` or `z - a` whose exponent is
the nonzero exponent `1 - γ`, `1 - δ` or `1 - ε` at that singular point gives a solution of
another Heun equation with the same singular points (DLMF §31.2(v); Ronveaux Part A, §2.2):

* `z ^ (1 - γ) w(z)` solves Heun's equation with `(a, q; α, β, γ, δ)` if and only if `w` solves it
  with `(a, q + (aδ + ε)(1 - γ); α + 1 - γ, β + 1 - γ, 2 - γ, δ)`;
* `(z - 1) ^ (1 - δ) w(z)`, with `(a, q + aγ(1 - δ); α + 1 - δ, β + 1 - δ, γ, 2 - δ)`;
* `(z - a) ^ (1 - ε) w(z)`, with `(a, q + γ(1 - ε); α + 1 - ε, β + 1 - ε, γ, δ)`.

The transformation at a singular point exchanges its two exponents `{0, 1 - γ}` and shifts the
exponents at `∞` by the same amount; the fifth parameter `ε` is unchanged by the first two
transformations and becomes `2 - ε` under the third. These maps move the local solution at `0`
to the second local solution there and, combined with the homographies of the singular points,
generate the automorphisms of Heun's equation.

The powers are principal (`Complex.cpow`), and each statement asks that the base of the power lie
in `Complex.slitPlane` on the open set `U`, which must also avoid the other two finite singular
points: there Lean's `x / 0 = 0` drops terms of the equation, and the dropped equations of `w` and
of the product differ.

## Main results

* `TauCeti.heun_fHomotopic_zero`, `TauCeti.heun_fHomotopic_one`, `TauCeti.heun_fHomotopic_a`:
  the three transformations, each as an equivalence of the two solution predicates, with the
  parameters of the transformed equation given by the parameter changes below.
* `TauCeti.heunEps_fHomotopic_zero`, `TauCeti.heunEps_fHomotopic_one`,
  `TauCeti.heunEps_fHomotopic_a`: the fifth parameter of the transformed equations.
* `TauCeti.heunFHomotopicZero`, `TauCeti.heunFHomotopicOne`, `TauCeti.heunFHomotopicA`: the
  parameter changes, which are commuting involutions.
* `TauCeti.heunFHomotopicComp_comp` composes the eight composites by componentwise exclusive or,
  and `TauCeti.heunFHomotopicComp_injective` shows that they are pairwise distinct.
* `TauCeti.isHeunSolutionOn_fHomotopicComp_iff`: the eight composite transformations, multiplying
  by the powers `z ^ (1 - γ)`, `(z - 1) ^ (1 - δ)`, `(z - a) ^ (1 - ε)` selected by
  `b : Bool × Bool × Bool`, with the parameter changes `TauCeti.heunFHomotopicComp a b`.
* `TauCeti.heunFHomotopicComp_snd_fst`, `TauCeti.heunFHomotopicComp_snd_snd_fst`: the composite
  selected by `b` adds to `α` and to `β` the sum of the exponents `1 - γ`, `1 - δ`, `1 - ε` that
  `b` selects.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §2.2, (2.2.1)–(2.2.5), pp. 16–18.
* *NIST Digital Library of Mathematical Functions*, §31.2(v) and 31.3.5.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti

variable {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}

/-- The fifth parameter of the equation of the F-homotopic transformation at `0`:
`heunEps (α + 1 - γ) (β + 1 - γ) (2 - γ) δ = ε`. -/
@[simp]
theorem heunEps_fHomotopic_zero (α β γ δ : ℂ) :
    heunEps (α + 1 - γ) (β + 1 - γ) (2 - γ) δ = heunEps α β γ δ := by
  simp only [heunEps]
  ring

/-- The fifth parameter of the equation of the F-homotopic transformation at `1`:
`heunEps (α + 1 - δ) (β + 1 - δ) γ (2 - δ) = ε`. -/
@[simp]
theorem heunEps_fHomotopic_one (α β γ δ : ℂ) :
    heunEps (α + 1 - δ) (β + 1 - δ) γ (2 - δ) = heunEps α β γ δ := by
  simp only [heunEps]
  ring

/-- The fifth parameter of the equation of the F-homotopic transformation at `a`:
`heunEps (α + 1 - ε) (β + 1 - ε) γ δ = 2 - ε`. -/
@[simp]
theorem heunEps_fHomotopic_a (α β γ δ : ℂ) :
    heunEps (α + 1 - heunEps α β γ δ) (β + 1 - heunEps α β γ δ) γ δ = 2 - heunEps α β γ δ := by
  simp only [heunEps]
  ring

/-- The left side of Heun's equation for `(z - c) ^ s * w z` at a point `z` near which `w` is
differentiable is `(z - c) ^ s` times the left side of the equation with the coefficients
`f + 2 s / (z - c)` and `g + s f / (z - c) + s (s - 1) / (z - c) ^ 2` for `w`, where `f` and `g` are
the coefficients of Heun's equation with parameters `(a, q; α, β, γ, δ)`. -/
private theorem heun_lhs_sub_cpow_mul {c s z : ℂ} (hz : z - c ∈ slitPlane)
    (hw : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ w y) (hw' : DifferentiableAt ℂ (deriv w) z) :
    deriv (deriv fun y ↦ (y - c) ^ s * w y) z
        + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a))
          * deriv (fun y ↦ (y - c) ^ s * w y) z
        + (α * β * z - q) / (z * (z - 1) * (z - a)) * ((z - c) ^ s * w z)
      = (z - c) ^ s * (deriv (deriv w) z
        + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a) + 2 * s / (z - c)) * deriv w z
        + ((α * β * z - q) / (z * (z - 1) * (z - a))
          + s / (z - c) * (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a))
          + s * (s - 1) / (z - c) ^ 2) * w z) := by
  -- The power `p(y) = (y - c) ^ s` has logarithmic derivative `ℓ(y) = s (y - c)⁻¹`.
  have hp : ∀ y, y - c ∈ slitPlane →
      HasDerivAt (fun y ↦ (y - c) ^ s) ((y - c) ^ s * (s * (y - c)⁻¹)) y := by
    intro y hy
    refine (((hasDerivAt_id y).sub_const c).cpow_const hy).congr_deriv ?_
    rw [id_eq, mul_one, cpow_sub _ _ (slitPlane_ne_zero hy), cpow_one]
    field_simp
  have hzc : z - c ≠ 0 := slitPlane_ne_zero hz
  have hslit : ∀ᶠ y in 𝓝 z, y - c ∈ slitPlane :=
    ((continuous_id.sub continuous_const).continuousAt (x := z)).preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds hz)
  have hℓ : HasDerivAt (fun y ↦ s * (y - c)⁻¹) (s * (-1 / (z - c) ^ 2)) z := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id z).sub_const c).fun_inv hzc).const_mul s
  -- Differentiate `(p w)' = p' w + p w'` once more.
  have hev : deriv (fun y ↦ (y - c) ^ s * w y) =ᶠ[𝓝 z]
      fun y ↦ (y - c) ^ s * (s * (y - c)⁻¹) * w y + (y - c) ^ s * deriv w y := by
    filter_upwards [hslit, hw] with y hy hwy
    exact ((hp y hy).mul hwy.hasDerivAt).deriv
  have hd := (((hp z hz).fun_mul hℓ).fun_mul hw.self_of_nhds.hasDerivAt).fun_add
    ((hp z hz).fun_mul hw'.hasDerivAt)
  rw [hev.deriv_eq, hd.deriv, ((hp z hz).fun_mul hw.self_of_nhds.hasDerivAt).deriv]
  field_simp
  ring

/-- The gauge transformation `w ↦ (z - c) ^ s w` between two Heun equations with the same `a`, on
an open set where `z - c` lies in the slit plane, given the identities of their coefficients. -/
private theorem isHeunSolutionOn_sub_cpow_mul_iff {q' α' β' γ' δ' c s : ℂ} (hU : IsOpen U)
    (hUc : ∀ z ∈ U, z - c ∈ slitPlane)
    (hf : ∀ z ∈ U, γ' / z + δ' / (z - 1) + heunEps α' β' γ' δ' / (z - a) =
      γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a) + 2 * s / (z - c))
    (hg : ∀ z ∈ U, (α' * β' * z - q') / (z * (z - 1) * (z - a)) =
      (α * β * z - q) / (z * (z - 1) * (z - a))
        + s / (z - c) * (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a))
        + s * (s - 1) / (z - c) ^ 2) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ (z - c) ^ s * w z) U ↔
      IsHeunSolutionOn a q' α' β' γ' δ' w U := by
  have hp : DifferentiableOn ℂ (fun z ↦ (z - c) ^ s) U := fun z hz ↦
    ((differentiableAt_id.sub_const c).cpow_const (hUc z hz)).differentiableWithinAt
  have hp0 : ∀ z ∈ U, (z - c) ^ s ≠ 0 := fun z hz ↦
    cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero (hUc z hz)))
  have hdiff : DifferentiableOn ℂ (fun z ↦ (z - c) ^ s * w z) U ↔ DifferentiableOn ℂ w U := by
    refine ⟨fun h ↦ (h.fun_div hp hp0).congr fun z hz ↦ ?_, hp.fun_mul⟩
    rw [mul_div_cancel_left₀ _ (hp0 z hz)]
  rw [isHeunSolutionOn_iff, isHeunSolutionOn_iff, hdiff]
  refine and_congr_right fun hw ↦ forall₂_congr fun z hz ↦ ?_
  have hw' : DifferentiableAt ℂ (deriv w) z :=
    (hw.analyticAt (hU.mem_nhds hz)).deriv.differentiableAt
  rw [heun_lhs_sub_cpow_mul (hUc z hz) (eventually_of_mem (hU.mem_nhds hz)
    fun y hy ↦ hw.differentiableAt (hU.mem_nhds hy)) hw', ← hf z hz, ← hg z hz,
    mul_eq_zero, or_iff_right (hp0 z hz)]

/-! ### The parameter changes -/

/-- The parameter change of the F-homotopic transformation at `0`, acting on `(q, α, β, γ, δ)`
for fixed `a`: `(q + (aδ + ε)(1 - γ), α + 1 - γ, β + 1 - γ, 2 - γ, δ)` with
`ε = heunEps α β γ δ`. -/
def heunFHomotopicZero (a : ℂ) : ℂ × ℂ × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ × ℂ × ℂ
  | (q, α, β, γ, δ) =>
    (q + (a * δ + heunEps α β γ δ) * (1 - γ), α + 1 - γ, β + 1 - γ, 2 - γ, δ)

/-- The parameter change of the F-homotopic transformation at `1`, acting on `(q, α, β, γ, δ)`
for fixed `a`: `(q + aγ(1 - δ), α + 1 - δ, β + 1 - δ, γ, 2 - δ)`. -/
def heunFHomotopicOne (a : ℂ) : ℂ × ℂ × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ × ℂ × ℂ
  | (q, α, β, γ, δ) => (q + a * γ * (1 - δ), α + 1 - δ, β + 1 - δ, γ, 2 - δ)

/-- The parameter change of the F-homotopic transformation at `a`, acting on `(q, α, β, γ, δ)`:
`(q + γ(1 - ε), α + 1 - ε, β + 1 - ε, γ, δ)` with `ε = heunEps α β γ δ`. Unlike the other two,
it does not depend on `a`. -/
def heunFHomotopicA : ℂ × ℂ × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ × ℂ × ℂ
  | (q, α, β, γ, δ) =>
    (q + γ * (1 - heunEps α β γ δ), α + 1 - heunEps α β γ δ, β + 1 - heunEps α β γ δ, γ, δ)

/-- Evaluation of the F-homotopic parameter change at `0`. -/
@[simp]
theorem heunFHomotopicZero_apply (a q α β γ δ : ℂ) :
    heunFHomotopicZero a (q, α, β, γ, δ) =
      (q + (a * δ + heunEps α β γ δ) * (1 - γ), α + 1 - γ, β + 1 - γ, 2 - γ, δ) :=
  (rfl)

/-- Evaluation of the F-homotopic parameter change at `1`. -/
@[simp]
theorem heunFHomotopicOne_apply (a q α β γ δ : ℂ) :
    heunFHomotopicOne a (q, α, β, γ, δ) =
      (q + a * γ * (1 - δ), α + 1 - δ, β + 1 - δ, γ, 2 - δ) :=
  (rfl)

/-- Evaluation of the F-homotopic parameter change at `a`. -/
@[simp]
theorem heunFHomotopicA_apply (q α β γ δ : ℂ) :
    heunFHomotopicA (q, α, β, γ, δ) =
      (q + γ * (1 - heunEps α β γ δ), α + 1 - heunEps α β γ δ, β + 1 - heunEps α β γ δ, γ,
        δ) :=
  (rfl)

/-! ### The transformations -/

/-- **The F-homotopic transformation at `0`** (DLMF §31.2(v); Ronveaux Part A, (2.2.5)): on an
open set `U` in the slit plane avoiding `1` and `a`, `z ^ (1 - γ) w(z)` solves Heun's equation
with `(a, q; α, β, γ, δ)` if and only if `w` solves it with the parameters
`TauCeti.heunFHomotopicZero a (q, α, β, γ, δ)`, that is
`(a, q + (aδ + ε)(1 - γ); α + 1 - γ, β + 1 - γ, 2 - γ, δ)`. -/
theorem heun_fHomotopic_zero (hU : IsOpen U) (h₁ : 1 ∉ U) (ha : a ∉ U)
    (hU' : U ⊆ slitPlane) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ z ^ (1 - γ) * w z) U ↔
      IsHeunSolutionOn a (heunFHomotopicZero a (q, α, β, γ, δ)).1
        (heunFHomotopicZero a (q, α, β, γ, δ)).2.1 (heunFHomotopicZero a (q, α, β, γ, δ)).2.2.1
        (heunFHomotopicZero a (q, α, β, γ, δ)).2.2.2.1
        (heunFHomotopicZero a (q, α, β, γ, δ)).2.2.2.2 w U := by
  -- Evaluate the parameter change to the explicit parameters.
  simp only [heunFHomotopicZero_apply]
  have h := isHeunSolutionOn_sub_cpow_mul_iff (a := a) (q := q) (α := α) (β := β) (γ := γ)
    (δ := δ) (w := w) (q' := q + (a * δ + heunEps α β γ δ) * (1 - γ)) (α' := α + 1 - γ)
    (β' := β + 1 - γ) (γ' := 2 - γ) (δ' := δ) (c := 0) (s := 1 - γ) hU
    (fun z hz ↦ by simpa using hU' hz) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · simpa only [sub_zero] using h
  all_goals
    have h₀ : z ≠ 0 := slitPlane_ne_zero (hU' hz)
    have h₁ : z - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁)
    have ha : z - a ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha)
    simp only [heunEps, sub_zero]
    field_simp
    ring

/-- **The F-homotopic transformation at `1`** (DLMF §31.2(v); Ronveaux Part A, (2.2.5)): on an
open set `U` avoiding `a` on which `z - 1` lies in the slit plane (so `U` also avoids `0`),
`(z - 1) ^ (1 - δ) w(z)` solves Heun's equation with `(a, q; α, β, γ, δ)` if and only if `w`
solves it with the parameters `TauCeti.heunFHomotopicOne a (q, α, β, γ, δ)`, that is
`(a, q + aγ(1 - δ); α + 1 - δ, β + 1 - δ, γ, 2 - δ)`. -/
theorem heun_fHomotopic_one (hU : IsOpen U) (ha : a ∉ U)
    (hU' : ∀ z ∈ U, z - 1 ∈ slitPlane) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ (z - 1) ^ (1 - δ) * w z) U ↔
      IsHeunSolutionOn a (heunFHomotopicOne a (q, α, β, γ, δ)).1
        (heunFHomotopicOne a (q, α, β, γ, δ)).2.1 (heunFHomotopicOne a (q, α, β, γ, δ)).2.2.1
        (heunFHomotopicOne a (q, α, β, γ, δ)).2.2.2.1
        (heunFHomotopicOne a (q, α, β, γ, δ)).2.2.2.2 w U := by
  -- Evaluate the parameter change to the explicit parameters.
  simp only [heunFHomotopicOne_apply]
  refine isHeunSolutionOn_sub_cpow_mul_iff hU hU' (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  all_goals
    -- `z = 0` is excluded since `0 - 1 = -1` is not in the slit plane.
    have h₀ : z ≠ 0 := by
      rintro rfl
      exact absurd (hU' 0 hz) (by simp [mem_slitPlane_iff])
    have h₁ : z - 1 ≠ 0 := slitPlane_ne_zero (hU' z hz)
    have ha : z - a ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha)
    simp only [heunEps]
    field_simp
    ring

/-- **The F-homotopic transformation at `a`** (DLMF §31.2(v); Ronveaux Part A, (2.2.5)): on an
open set `U` avoiding `0` and `1` on which `z - a` lies in the slit plane, `(z - a) ^ (1 - ε) w(z)`
solves Heun's equation with `(a, q; α, β, γ, δ)` if and only if `w` solves it with the parameters
`TauCeti.heunFHomotopicA (q, α, β, γ, δ)`, that is `(a, q + γ(1 - ε); α + 1 - ε, β + 1 - ε, γ, δ)`,
whose fifth parameter is `2 - ε` (`TauCeti.heunEps_fHomotopic_a`). -/
theorem heun_fHomotopic_a (hU : IsOpen U) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U)
    (hU' : ∀ z ∈ U, z - a ∈ slitPlane) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ (z - a) ^ (1 - heunEps α β γ δ) * w z) U ↔
      IsHeunSolutionOn a (heunFHomotopicA (q, α, β, γ, δ)).1
        (heunFHomotopicA (q, α, β, γ, δ)).2.1 (heunFHomotopicA (q, α, β, γ, δ)).2.2.1
        (heunFHomotopicA (q, α, β, γ, δ)).2.2.2.1
        (heunFHomotopicA (q, α, β, γ, δ)).2.2.2.2 w U := by
  -- Evaluate the parameter change to the explicit parameters.
  simp only [heunFHomotopicA_apply]
  refine isHeunSolutionOn_sub_cpow_mul_iff hU hU' (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  all_goals
    have h₀ : z ≠ 0 := ne_of_mem_of_not_mem hz h₀
    have h₁ : z - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁)
    have ha : z - a ≠ 0 := slitPlane_ne_zero (hU' z hz)
    simp only [heunEps]
    field_simp
    ring

/-- The F-homotopic parameter change at `0` is an involution. -/
theorem heunFHomotopicZero_involutive (a : ℂ) : Function.Involutive (heunFHomotopicZero a) := by
  rintro ⟨q, α, β, γ, δ⟩
  simp only [heunFHomotopicZero_apply, heunEps]
  ext <;> simp only <;> ring

/-- The F-homotopic parameter change at `1` is an involution. -/
theorem heunFHomotopicOne_involutive (a : ℂ) : Function.Involutive (heunFHomotopicOne a) := by
  rintro ⟨q, α, β, γ, δ⟩
  simp only [heunFHomotopicOne_apply]
  ext <;> simp only <;> ring

/-- The F-homotopic parameter change at `a` is an involution. -/
theorem heunFHomotopicA_involutive : Function.Involutive heunFHomotopicA := by
  rintro ⟨q, α, β, γ, δ⟩
  simp only [heunFHomotopicA_apply, heunEps]
  ext <;> simp only <;> ring

/-- Applying the F-homotopic parameter change at `0` twice gives the original parameters. -/
@[simp]
theorem heunFHomotopicZero_heunFHomotopicZero (a : ℂ) (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    heunFHomotopicZero a (heunFHomotopicZero a p) = p :=
  heunFHomotopicZero_involutive a p

/-- Applying the F-homotopic parameter change at `1` twice gives the original parameters. -/
@[simp]
theorem heunFHomotopicOne_heunFHomotopicOne (a : ℂ) (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    heunFHomotopicOne a (heunFHomotopicOne a p) = p :=
  heunFHomotopicOne_involutive a p

/-- Applying the F-homotopic parameter change at `a` twice gives the original parameters. -/
@[simp]
theorem heunFHomotopicA_heunFHomotopicA (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    heunFHomotopicA (heunFHomotopicA p) = p :=
  heunFHomotopicA_involutive p

/-- The F-homotopic parameter changes at `0` and at `1` commute. -/
theorem heunFHomotopicZero_comp_heunFHomotopicOne (a : ℂ) :
    heunFHomotopicZero a ∘ heunFHomotopicOne a = heunFHomotopicOne a ∘ heunFHomotopicZero a := by
  funext ⟨q, α, β, γ, δ⟩
  simp only [Function.comp_apply, heunFHomotopicZero_apply, heunFHomotopicOne_apply, heunEps]
  ext <;> simp only <;> ring

/-- The F-homotopic parameter changes at `0` and at `a` commute. -/
theorem heunFHomotopicZero_comp_heunFHomotopicA (a : ℂ) :
    heunFHomotopicZero a ∘ heunFHomotopicA = heunFHomotopicA ∘ heunFHomotopicZero a := by
  funext ⟨q, α, β, γ, δ⟩
  simp only [Function.comp_apply, heunFHomotopicZero_apply, heunFHomotopicA_apply, heunEps]
  ext <;> simp only <;> ring

/-- The F-homotopic parameter changes at `1` and at `a` commute. -/
theorem heunFHomotopicOne_comp_heunFHomotopicA (a : ℂ) :
    heunFHomotopicOne a ∘ heunFHomotopicA = heunFHomotopicA ∘ heunFHomotopicOne a := by
  funext ⟨q, α, β, γ, δ⟩
  simp only [Function.comp_apply, heunFHomotopicOne_apply, heunFHomotopicA_apply, heunEps]
  ext <;> simp only <;> ring

/-- Pointwise form of `TauCeti.heunFHomotopicZero_comp_heunFHomotopicOne`, oriented so that the
change at `0` is applied last. -/
@[simp]
theorem heunFHomotopicOne_heunFHomotopicZero (a : ℂ) (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    heunFHomotopicOne a (heunFHomotopicZero a p) = heunFHomotopicZero a (heunFHomotopicOne a p) :=
  (congrFun (heunFHomotopicZero_comp_heunFHomotopicOne a) p).symm

/-- Pointwise form of `TauCeti.heunFHomotopicZero_comp_heunFHomotopicA`, oriented so that the
change at `0` is applied last. -/
@[simp]
theorem heunFHomotopicA_heunFHomotopicZero (a : ℂ) (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    heunFHomotopicA (heunFHomotopicZero a p) = heunFHomotopicZero a (heunFHomotopicA p) :=
  (congrFun (heunFHomotopicZero_comp_heunFHomotopicA a) p).symm

/-- Pointwise form of `TauCeti.heunFHomotopicOne_comp_heunFHomotopicA`, oriented so that the
change at `a` is applied first. -/
@[simp]
theorem heunFHomotopicA_heunFHomotopicOne (a : ℂ) (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    heunFHomotopicA (heunFHomotopicOne a p) = heunFHomotopicOne a (heunFHomotopicA p) :=
  (congrFun (heunFHomotopicOne_comp_heunFHomotopicA a) p).symm

/-- The composite of the F-homotopic parameter changes selected by `(b₀, b₁, b_a)`: the change
at `0` if `b₀`, at `1` if `b₁` and at `a` if `b_a`. -/
def heunFHomotopicComp (a : ℂ) (b : Bool × Bool × Bool) :
    ℂ × ℂ × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ × ℂ × ℂ :=
  (if b.1 then heunFHomotopicZero a else id) ∘ (if b.2.1 then heunFHomotopicOne a else id) ∘
    (if b.2.2 then heunFHomotopicA else id)

/-- Unfolding `TauCeti.heunFHomotopicComp`. -/
theorem heunFHomotopicComp_def (a : ℂ) (b : Bool × Bool × Bool) :
    heunFHomotopicComp a b =
      (if b.1 then heunFHomotopicZero a else id) ∘ (if b.2.1 then heunFHomotopicOne a else id) ∘
        (if b.2.2 then heunFHomotopicA else id) :=
  (rfl)

/-- The composite selected by `(false, false, false)` is the identity. -/
@[simp]
theorem heunFHomotopicComp_false (a : ℂ) : heunFHomotopicComp a (false, false, false) = id :=
  (rfl)

/-- Composition law of the F-homotopic parameter changes: composing the composites selected by
`b` and `c` gives the composite selected by their componentwise exclusive or. -/
@[simp]
theorem heunFHomotopicComp_apply_heunFHomotopicComp (a : ℂ) (b c : Bool × Bool × Bool)
    (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    heunFHomotopicComp a b (heunFHomotopicComp a c p) =
      heunFHomotopicComp a (xor b.1 c.1, xor b.2.1 c.2.1, xor b.2.2 c.2.2) p := by
  obtain ⟨b₀, b₁, b₂⟩ := b
  obtain ⟨c₀, c₁, c₂⟩ := c
  -- The pointwise commutation lemmas sort every composite into the order
  -- (change at `0`) ∘ (change at `1`) ∘ (change at `a`), where the involution lemmas cancel pairs.
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases c₀ <;> cases c₁ <;> cases c₂ <;>
    simp [heunFHomotopicComp_def]

/-- Composition law of the F-homotopic parameter changes, as functions. -/
theorem heunFHomotopicComp_comp (a : ℂ) (b c : Bool × Bool × Bool) :
    heunFHomotopicComp a b ∘ heunFHomotopicComp a c =
      heunFHomotopicComp a (xor b.1 c.1, xor b.2.1 c.2.1, xor b.2.2 c.2.2) :=
  funext (heunFHomotopicComp_apply_heunFHomotopicComp a b c)

/-- The eight composites of the F-homotopic parameter changes are pairwise distinct: since the
three changes are commuting involutions, they generate an elementary abelian group of order `8`
acting on the parameters `(q, α, β, γ, δ)`. -/
theorem heunFHomotopicComp_injective (a : ℂ) : Function.Injective (heunFHomotopicComp a) := by
  rintro ⟨b₀, b₁, b₂⟩ ⟨c₀, c₁, c₂⟩ h
  -- At this point, γ = 2 if the change at `0` is selected, and 0 otherwise;
  -- likewise δ detects the change at `1`. Each selected change adds 1 to α, starting at -1,
  -- so once the first two choices are known, α detects the change at `a`.
  have h' := congrFun h (0, -1, 0, 0, 0)
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases c₀ <;> cases c₁ <;> cases c₂ <;>
    first | rfl | norm_num [heunFHomotopicComp_def, heunEps] at h'

/-! ### The composite transformations -/

/-- A set on which `z`, `z - 1` and `z - a` lie in the slit plane avoids `0`, `1` and `a`. -/
theorem notMem_of_forall_mem_slitPlane
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane) :
    0 ∉ U ∧ 1 ∉ U ∧ a ∉ U :=
  ⟨fun h ↦ slitPlane_ne_zero (hU' 0 h).1 rfl, fun h ↦ slitPlane_ne_zero (hU' 1 h).2.1 (sub_self 1),
    fun h ↦ slitPlane_ne_zero (hU' a h).2.2 (sub_self a)⟩

/-- The F-homotopic transformation at `0`, applied if `b`. -/
private theorem isHeunSolutionOn_ite_cpow_mul_iff_zero (b : Bool) (hU : IsOpen U)
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b then z ^ (1 - γ) else 1) * w z) U ↔
      IsHeunSolutionOn a ((if b then heunFHomotopicZero a else id) (q, α, β, γ, δ)).1
        ((if b then heunFHomotopicZero a else id) (q, α, β, γ, δ)).2.1
        ((if b then heunFHomotopicZero a else id) (q, α, β, γ, δ)).2.2.1
        ((if b then heunFHomotopicZero a else id) (q, α, β, γ, δ)).2.2.2.1
        ((if b then heunFHomotopicZero a else id) (q, α, β, γ, δ)).2.2.2.2 w U := by
  cases b
  · simp
  · exact heun_fHomotopic_zero hU (notMem_of_forall_mem_slitPlane hU').2.1
      (notMem_of_forall_mem_slitPlane hU').2.2 fun z hz ↦ (hU' z hz).1

/-- The F-homotopic transformation at `1`, applied if `b`. -/
private theorem isHeunSolutionOn_ite_cpow_mul_iff_one (b : Bool) (hU : IsOpen U)
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b then (z - 1) ^ (1 - δ) else 1) * w z) U ↔
      IsHeunSolutionOn a ((if b then heunFHomotopicOne a else id) (q, α, β, γ, δ)).1
        ((if b then heunFHomotopicOne a else id) (q, α, β, γ, δ)).2.1
        ((if b then heunFHomotopicOne a else id) (q, α, β, γ, δ)).2.2.1
        ((if b then heunFHomotopicOne a else id) (q, α, β, γ, δ)).2.2.2.1
        ((if b then heunFHomotopicOne a else id) (q, α, β, γ, δ)).2.2.2.2 w U := by
  cases b
  · simp
  · exact heun_fHomotopic_one hU (notMem_of_forall_mem_slitPlane hU').2.2
      fun z hz ↦ (hU' z hz).2.1

/-- The F-homotopic transformation at `a`, applied if `b`. -/
private theorem isHeunSolutionOn_ite_cpow_mul_iff_a (b : Bool) (hU : IsOpen U)
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane) :
    IsHeunSolutionOn a q α β γ δ
        (fun z ↦ (if b then (z - a) ^ (1 - heunEps α β γ δ) else 1) * w z) U ↔
      IsHeunSolutionOn a ((if b then heunFHomotopicA else id) (q, α, β, γ, δ)).1
        ((if b then heunFHomotopicA else id) (q, α, β, γ, δ)).2.1
        ((if b then heunFHomotopicA else id) (q, α, β, γ, δ)).2.2.1
        ((if b then heunFHomotopicA else id) (q, α, β, γ, δ)).2.2.2.1
        ((if b then heunFHomotopicA else id) (q, α, β, γ, δ)).2.2.2.2 w U := by
  cases b
  · simp
  · exact heun_fHomotopic_a hU (notMem_of_forall_mem_slitPlane hU').1
      (notMem_of_forall_mem_slitPlane hU').2.1 fun z hz ↦ (hU' z hz).2.2

/-- **The composite F-homotopic transformations** (Ronveaux Part A, (2.2.4)–(2.2.5)): on an open
set `U` on which `z`, `z - 1` and `z - a` lie in the slit plane, the product of `w` with the powers
`z ^ (1 - γ)` (if `b₀`), `(z - 1) ^ (1 - δ)` (if `b₁`) and `(z - a) ^ (1 - ε)` (if `b_a`) solves
Heun's equation with `(a, q; α, β, γ, δ)` if and only if `w` solves it with the parameters
`TauCeti.heunFHomotopicComp a (b₀, b₁, b_a) (q, α, β, γ, δ)`. These are the eight
transformations of Ronveaux's table, from the identity (`b = (false, false, false)`) to the product
of all three powers. -/
theorem isHeunSolutionOn_fHomotopicComp_iff (b : Bool × Bool × Bool) (hU : IsOpen U)
    (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b.1 then z ^ (1 - γ) else 1)
        * (if b.2.1 then (z - 1) ^ (1 - δ) else 1)
        * (if b.2.2 then (z - a) ^ (1 - heunEps α β γ δ) else 1) * w z) U ↔
      IsHeunSolutionOn a (heunFHomotopicComp a b (q, α, β, γ, δ)).1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.2 w U := by
  obtain ⟨b₀, b₁, b₂⟩ := b
  -- Peel off the power at `a`, then the one at `1`, then the one at `0`: this is the order of the
  -- composite in `heunFHomotopicComp_def`. The other two exponents are unchanged at each stage
  -- once `b₁` and `b_a` are known.
  have hfun : (fun z ↦ (if b₀ then z ^ (1 - γ) else 1) * (if b₁ then (z - 1) ^ (1 - δ) else 1)
      * (if b₂ then (z - a) ^ (1 - heunEps α β γ δ) else 1) * w z) =
      fun z ↦ (if b₂ then (z - a) ^ (1 - heunEps α β γ δ) else 1)
        * ((if b₁ then (z - 1) ^ (1 - δ) else 1) * ((if b₀ then z ^ (1 - γ) else 1) * w z)) := by
    funext z
    ring
  rw [hfun]
  refine (isHeunSolutionOn_ite_cpow_mul_iff_a b₂ hU hU').trans ?_
  cases b₁ <;> cases b₂ <;>
    exact (isHeunSolutionOn_ite_cpow_mul_iff_one _ hU hU').trans
      (isHeunSolutionOn_ite_cpow_mul_iff_zero b₀ hU hU')

/-- The exponent parameter `α` of the F-homotopic transformation selected by `b` is `α + σ`, where
`σ` is the sum of the exponents `1 - γ`, `1 - δ`, `1 - ε` selected by `b`. -/
theorem heunFHomotopicComp_snd_fst (b : Bool × Bool × Bool) :
    (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1 = α + ((if b.1 then 1 - γ else 0)
      + (if b.2.1 then 1 - δ else 0) + (if b.2.2 then 1 - heunEps α β γ δ else 0)) := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := b <;> simp [heunFHomotopicComp_def, heunEps] <;> ring

/-- The exponent parameter `β` of the F-homotopic transformation selected by `b` is `β + σ`, where
`σ` is the sum of the exponents `1 - γ`, `1 - δ`, `1 - ε` selected by `b`. -/
theorem heunFHomotopicComp_snd_snd_fst (b : Bool × Bool × Bool) :
    (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1 = β + ((if b.1 then 1 - γ else 0)
      + (if b.2.1 then 1 - δ else 0) + (if b.2.2 then 1 - heunEps α β γ δ else 0)) := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := b <;> simp [heunFHomotopicComp_def, heunEps] <;> ring

end TauCeti
