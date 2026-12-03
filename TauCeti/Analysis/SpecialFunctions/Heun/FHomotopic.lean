/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The F-homotopic transformations of Heun's equation

If `w` solves Heun's equation with suitably changed parameters, then `z^{1-γ} w(z)`,
`(z - 1)^{1-δ} w(z)` and `(z - a)^{1-ε} w(z)` solve Heun's equation with the parameters
`(a, q; α, β, γ, δ)` (DLMF §31.2(v); Ronveaux, Part A, (2.2.1)–(2.2.5)). Each multiplies the
solutions by a power of the distance to one finite singular point, replacing the exponent `0`
there by `1 - γ`, `1 - δ` or `1 - ε`, and so exchanges the two exponents at that point.

## Main results

* `TauCeti.heun_fHomotopic_zero`: `z^{1-γ} w(z)` solves Heun's equation with
  `(a, q; α, β, γ, δ)` if `w` solves it with
  `(a, q + (aδ + ε)(1 - γ); α + 1 - γ, β + 1 - γ, 2 - γ, δ)`.
* `TauCeti.heun_fHomotopic_one`: the same for `(z - 1)^{1-δ} w(z)` and
  `(a, q + aγ(1 - δ); α + 1 - δ, β + 1 - δ, γ, 2 - δ)`.
* `TauCeti.heun_fHomotopic_a`: the same for `(z - a)^{1-ε} w(z)` and
  `(a, q + γ(1 - ε); α + 1 - ε, β + 1 - ε, γ, δ)`, whose fifth exponent parameter is `2 - ε`.
* `TauCeti.heunEps_fHomotopic_zero`, `TauCeti.heunEps_fHomotopic_one`,
  `TauCeti.heunEps_fHomotopic_a`: the fifth exponent parameter of the changed parameters is `ε`,
  `ε` and `2 - ε`.
* `TauCeti.heunFHomotopicZero`, `TauCeti.heunFHomotopicOne`, `TauCeti.heunFHomotopicA`: the
  three parameter changes, acting on `(q, α, β, γ, δ)` (for fixed `a`). They are involutions
  (`TauCeti.heunFHomotopicZero_involutive`, …), commute pairwise
  (`TauCeti.heunFHomotopicZero_comp_heunFHomotopicOne`, …), and their eight composites are
  pairwise distinct (`TauCeti.injective_heunFHomotopicComp`), so they generate an elementary
  abelian group of order `8` acting on the parameters.

The transformation theorems are stated on open sets `U` that avoid `0`, `1`, `a` and on which the
base of the power lies in the slit plane, so that the principal power is holomorphic on `U`; on
an open set a complex differentiable solution is holomorphic, so its derivative is differentiable.

The proofs are adapted from `DLMF.Heun.heun_fHomotopic_zero`, `DLMF.Heun.heun_fHomotopic_one`,
`DLMF.Heun.heun_fHomotopic_a` and the gauge transformation `DLMF.Heun.isLinearODE2On_gauge_mul`
in B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Heun/Basic/Equation.lean`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §2.2, (2.2.1)–(2.2.5), pp. 16–18.
* *NIST Digital Library of Mathematical Functions*, §31.2(v).
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti

/-- The fifth exponent parameter is unchanged by the F-homotopic parameter change at `0`. -/
theorem heunEps_fHomotopic_zero (α β γ δ : ℂ) :
    heunEps (α + 1 - γ) (β + 1 - γ) (2 - γ) δ = heunEps α β γ δ := by
  simp only [heunEps]
  ring

/-- The fifth exponent parameter is unchanged by the F-homotopic parameter change at `1`. -/
theorem heunEps_fHomotopic_one (α β γ δ : ℂ) :
    heunEps (α + 1 - δ) (β + 1 - δ) γ (2 - δ) = heunEps α β γ δ := by
  simp only [heunEps]
  ring

/-- The F-homotopic parameter change at `a` replaces the fifth exponent parameter `ε` by
`2 - ε`. -/
theorem heunEps_fHomotopic_a (α β γ δ : ℂ) :
    heunEps (α + 1 - heunEps α β γ δ) (β + 1 - heunEps α β γ δ) γ δ = 2 - heunEps α β γ δ := by
  simp only [heunEps]
  ring

/-- The gauge transformation of a second-order equation at one point: if `g' = L g` near `z`,
`L'(z) = L'`, and `w` solves `w'' + p₁ w' + r₁ w = 0` at `z`, where `p₁ = p + 2L(z)` and
`r₁ = r + pL(z) + L(z)² + L'`, then `g w` solves `u'' + p u' + r u = 0` at `z`. -/
private lemma deriv_deriv_mul_add_eq_zero {g L w : ℂ → ℂ} {U : Set ℂ} {z L' p r p₁ r₁ : ℂ}
    (hU : IsOpen U) (hw : DifferentiableOn ℂ w U) (hg : ∀ y ∈ U, HasDerivAt g (L y * g y) y)
    (hL : HasDerivAt L L' z) (hz : z ∈ U) (hp : p + 2 * L z = p₁)
    (hr : r + p * L z + L z ^ 2 + L' = r₁)
    (h : deriv (deriv w) z + p₁ * deriv w z + r₁ * w z = 0) :
    deriv (deriv fun y ↦ g y * w y) z + p * deriv (fun y ↦ g y * w y) z + r * (g z * w z) =
      0 := by
  have hwd : ∀ y ∈ U, HasDerivAt w (deriv w y) y := fun y hy ↦
    (hw.differentiableAt (hU.mem_nhds hy)).hasDerivAt
  have hd : ∀ y ∈ U, HasDerivAt (fun y ↦ g y * w y) (g y * (L y * w y + deriv w y)) y :=
    fun y hy ↦ by convert (hg y hy).mul (hwd y hy) using 1; ring
  have hev : deriv (fun y ↦ g y * w y) =ᶠ[𝓝 z] fun y ↦ g y * (L y * w y + deriv w y) :=
    eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ (hd y hy).deriv
  have h2 : HasDerivAt (fun y ↦ g y * (L y * w y + deriv w y))
      (L z * g z * (L z * w z + deriv w z) +
        g z * (L' * w z + L z * deriv w z + deriv (deriv w) z)) z :=
    (hg z hz).mul ((hL.mul (hwd z hz)).add
      ((hw.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt)
  rw [hev.deriv_eq, h2.deriv, (hd z hz).deriv]
  rw [← hp, ← hr] at h
  linear_combination g z * h

/-- The logarithmic derivative of a principal power: `((z - c)^s)' = s/(z - c) · (z - c)^s` when
`z - c` lies in the slit plane. -/
private lemma hasDerivAt_sub_cpow {c s z : ℂ} (hz : z - c ∈ slitPlane) :
    HasDerivAt (fun y ↦ (y - c) ^ s) (s / (z - c) * (z - c) ^ s) z := by
  convert ((hasDerivAt_id' z).sub_const c).cpow_const (c := s) hz using 1
  rw [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  field_simp

/-- The derivative of `s/(z - c)` is `-s/(z - c)²`. -/
private lemma hasDerivAt_div_sub {c s z : ℂ} (hz : z - c ≠ 0) :
    HasDerivAt (fun y ↦ s / (y - c)) (-s / (z - c) ^ 2) z := by
  convert (((hasDerivAt_id z).sub_const c).inv hz).const_mul s using 1
  · ext y
    simp [div_eq_mul_inv]
  · simp only [id]
    ring

/-- The common step of the three transformations: if `g' = (s/(z - c)) g` on the open set `U`,
`c ∈ {0, 1, a}` and `U` avoids `0`, `1`, `a`, and `w` solves Heun's equation with parameters
whose coefficients are those of `(a, q; α, β, γ, δ)` changed by the gauge identities, then `g w`
solves Heun's equation with `(a, q; α, β, γ, δ)`. -/
private lemma isHeunSolutionOn_mul {a q α β γ δ q₁ α₁ β₁ γ₁ δ₁ c s : ℂ} {g w : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a)
    (hg : ∀ z ∈ U, HasDerivAt g (s / (z - c) * g z) z)
    (hp : ∀ z, z ≠ 0 → z ≠ 1 → z ≠ a →
      γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a) + 2 * (s / (z - c)) =
        γ₁ / z + δ₁ / (z - 1) + heunEps α₁ β₁ γ₁ δ₁ / (z - a))
    (hr : ∀ z, z ≠ 0 → z ≠ 1 → z ≠ a →
      (α * β * z - q) / (z * (z - 1) * (z - a)) +
          (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) * (s / (z - c)) +
          (s / (z - c)) ^ 2 + -s / (z - c) ^ 2 =
        (α₁ * β₁ * z - q₁) / (z * (z - 1) * (z - a)))
    (hc : ∀ z ∈ U, z - c ≠ 0) (hw : IsHeunSolutionOn a q₁ α₁ β₁ γ₁ δ₁ w U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ g z * w z) U := by
  refine ⟨fun z hz ↦ ((hg z hz).differentiableAt.mul
    (hw.differentiableOn.differentiableAt (hU.mem_nhds hz))).differentiableWithinAt,
    fun z hz ↦ ?_⟩
  obtain ⟨h0, h1, ha⟩ := hUs z hz
  exact deriv_deriv_mul_add_eq_zero hU hw.differentiableOn hg (hasDerivAt_div_sub (hc z hz)) hz
    (hp z h0 h1 ha) (hr z h0 h1 ha) (hw.eq hz)

/-- **The F-homotopic transformation at `0`** (DLMF §31.2(v); Ronveaux, Part A, (2.2.5)): if `w`
solves Heun's equation with `(a, q + (aδ + ε)(1 - γ); α + 1 - γ, β + 1 - γ, 2 - γ, δ)` on an open
set `U` avoiding `1`, `a` and contained in the slit plane, then `z^{1-γ} w(z)` solves it with
`(a, q; α, β, γ, δ)` on `U`. The fifth exponent parameter `ε` is the same for both. -/
theorem heun_fHomotopic_zero {a q α β γ δ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ≠ 1 ∧ z ≠ a) (hU' : ∀ z ∈ U, z ∈ slitPlane) {w : ℂ → ℂ}
    (hw : IsHeunSolutionOn a (q + (a * δ + heunEps α β γ δ) * (1 - γ)) (α + 1 - γ) (β + 1 - γ)
      (2 - γ) δ w U) :
    IsHeunSolutionOn a q α β γ δ (fun z => z ^ (1 - γ) * w z) U := by
  refine isHeunSolutionOn_mul (c := 0) (s := 1 - γ) hU
    (fun z hz ↦ ⟨slitPlane_ne_zero (hU' z hz), hUs z hz⟩) (fun z hz ↦ ?_)
    (fun z h0 h1 ha ↦ ?_) (fun z h0 h1 ha ↦ ?_)
    (fun z hz ↦ by simpa using slitPlane_ne_zero (hU' z hz)) hw
  · simpa using hasDerivAt_sub_cpow (c := 0) (s := 1 - γ) (by simpa using hU' z hz)
  all_goals
    have h1' : z - 1 ≠ 0 := sub_ne_zero.2 h1
    have ha' : z - a ≠ 0 := sub_ne_zero.2 ha
    simp only [heunEps, sub_zero]
    field_simp
    ring

/-- **The F-homotopic transformation at `1`** (DLMF §31.2(v); Ronveaux, Part A, (2.2.5)): if `w`
solves Heun's equation with `(a, q + aγ(1 - δ); α + 1 - δ, β + 1 - δ, γ, 2 - δ)` on an open set `U`
avoiding `0`, `a` on which `z - 1` lies in the slit plane, then `(z - 1)^{1-δ} w(z)` solves it
with `(a, q; α, β, γ, δ)` on `U`. -/
theorem heun_fHomotopic_one {a q α β γ δ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ a) (hU' : ∀ z ∈ U, z - 1 ∈ slitPlane) {w : ℂ → ℂ}
    (hw : IsHeunSolutionOn a (q + a * γ * (1 - δ)) (α + 1 - δ) (β + 1 - δ) γ (2 - δ) w U) :
    IsHeunSolutionOn a q α β γ δ (fun z => (z - 1) ^ (1 - δ) * w z) U := by
  refine isHeunSolutionOn_mul (c := 1) (s := 1 - δ) hU
    (fun z hz ↦ ⟨(hUs z hz).1, sub_ne_zero.1 (slitPlane_ne_zero (hU' z hz)), (hUs z hz).2⟩)
    (fun z hz ↦ hasDerivAt_sub_cpow (hU' z hz)) (fun z h0 h1 ha ↦ ?_) (fun z h0 h1 ha ↦ ?_)
    (fun z hz ↦ slitPlane_ne_zero (hU' z hz)) hw
  all_goals
    have h1' : z - 1 ≠ 0 := sub_ne_zero.2 h1
    have ha' : z - a ≠ 0 := sub_ne_zero.2 ha
    simp only [heunEps]
    field_simp
    ring

/-- **The F-homotopic transformation at `a`** (DLMF §31.2(v); Ronveaux, Part A, (2.2.5)): if `w`
solves Heun's equation with `(a, q + γ(1 - ε); α + 1 - ε, β + 1 - ε, γ, δ)`, whose fifth exponent
parameter is `2 - ε`, on an open set `U` avoiding `0`, `1` on which `z - a` lies in the slit
plane, then `(z - a)^{1-ε} w(z)` solves it with `(a, q; α, β, γ, δ)` on `U`. -/
theorem heun_fHomotopic_a {a q α β γ δ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1) (hU' : ∀ z ∈ U, z - a ∈ slitPlane) {w : ℂ → ℂ}
    (hw : IsHeunSolutionOn a (q + γ * (1 - heunEps α β γ δ)) (α + 1 - heunEps α β γ δ)
      (β + 1 - heunEps α β γ δ) γ δ w U) :
    IsHeunSolutionOn a q α β γ δ (fun z => (z - a) ^ (1 - heunEps α β γ δ) * w z) U := by
  refine isHeunSolutionOn_mul (c := a) (s := 1 - heunEps α β γ δ) hU
    (fun z hz ↦ ⟨(hUs z hz).1, (hUs z hz).2, sub_ne_zero.1 (slitPlane_ne_zero (hU' z hz))⟩)
    (fun z hz ↦ hasDerivAt_sub_cpow (hU' z hz)) (fun z h0 h1 ha ↦ ?_) (fun z h0 h1 ha ↦ ?_)
    (fun z hz ↦ slitPlane_ne_zero (hU' z hz)) hw
  all_goals
    have h1' : z - 1 ≠ 0 := sub_ne_zero.2 h1
    have ha' : z - a ≠ 0 := sub_ne_zero.2 ha
    simp only [heunEps]
    field_simp
    ring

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

/-- The eight composites of the F-homotopic parameter changes are pairwise distinct: since the
three changes are commuting involutions, they generate an elementary abelian group of order `8`
acting on the parameters `(q, α, β, γ, δ)`. -/
theorem injective_heunFHomotopicComp (a : ℂ) : Function.Injective (heunFHomotopicComp a) := by
  rintro ⟨b₀, b₁, b₂⟩ ⟨c₀, c₁, c₂⟩ h
  have h' := congrFun h (0, -1, 0, 0, 0)
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases c₀ <;> cases c₁ <;> cases c₂ <;>
    first | rfl | norm_num [heunFHomotopicComp_def, heunEps] at h'

end TauCeti
