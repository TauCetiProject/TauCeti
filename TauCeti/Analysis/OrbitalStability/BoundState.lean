/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Coercive
import TauCeti.LinearAlgebra.BilinearForm.ConstrainedPositivity

/-!
# Bound states of abstract Hamiltonian equations: the action and the second variation

This file treats the variational half of the abstract orbital stability theorem of Grillakis,
Shatah and Strauss, in the setting of Ohta. A real normed space `X` (the energy space) maps
continuously into a real inner product space `H` by `ι`, the charge is `𝓠 u = ‖ι u‖ ^ 2 / 2`, and
for an energy `𝓔 : X → ℝ` the action at frequency `ω` is `𝓢_ω = 𝓔 - ω 𝓠`. A bound state at
frequency `ω` is a critical point `φ ω` of `𝓢_ω`; for the equation `u' = J 𝓔'(u)` it gives the
solution `e^{ω t J} (φ ω)`. Along a differentiable branch `ω ↦ φ ω` of bound states, the function
`𝔞 ω = 𝓢_ω (φ ω)` decides stability through the sign of `𝔞''`.

* `TauCeti.hasDerivAt_sub_mul_comp_of_hasFDerivAt_eq_zero`: along a branch of critical points of
  `𝓔 - ω 𝓠`, for any `𝓠` continuous along the branch, the derivative of `𝔞` is `-𝓠 (φ ω)`.
* `TauCeti.hasDerivAt_deriv_sub_mul_comp_of_hasFDerivAt_eq_zero`: along a branch of critical
  points, for any charge `𝓠`, the second derivative of `𝔞` is `-(𝓠 ∘ φ)'`.
* `TauCeti.hasDerivAt_deriv_sub_mul_half_norm_sq`: for the charge `‖ι u‖ ^ 2 / 2`, the second
  derivative of `𝔞` is `-⟪ι (φ ω), ι φ'⟫`, where `φ'` is the derivative of the branch.
* `TauCeti.apply_eq_inner_add_mul_inner_of_hasFDerivAt`: differentiating the critical point
  equation along the branch gives `𝓢_ω''(φ ω) φ' = ⟪ι (φ ω), ι ·⟫`.
* `LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero`: if the second variation `S` has a
  direction `χ` with `S χ = μ ⟪ι χ, ι ·⟫`, `μ ≠ 0`, is positive on the nonzero vectors orthogonal
  in `H` to `χ` and to a vector `ψ` (for `ψ = J (φ ω)` the generator of the phase symmetry), and if
  `S φ' = ⟪ι (φ ω), ι ·⟫` with `⟪ι (φ ω), ι φ'⟫ < 0`, then `S` is positive on the nonzero vectors
  orthogonal in `H` to `φ ω` and `ψ`. This is the constrained positivity lemma
  `LinearMap.BilinForm.apply_self_eq_zero_iff_mem_ker_of_apply_self_neg` applied on the
  orthogonal complement of `ψ`, with `e = χ` and `h = φ'`.
* `TauCeti.exists_pos_mul_norm_sq_le_apply_self_of_inner_eq_zero`: if moreover `X` is reflexive
  and `S` satisfies Ohta's semicontinuity assumption (B3), then `S` is coercive on those vectors.

The condition `⟪ι (φ ω), ι φ'⟫ < 0` is `𝔞''(ω) > 0`, the Grillakis–Shatah–Strauss condition for
stability. The coercivity is the estimate from which the stability theorem follows by a Taylor
expansion of `𝓢_ω` around the orbit of `φ ω`.

## References

* M. Ohta, *Instability of bound states for abstract nonlinear Schrödinger equations*,
  J. Funct. Anal. 261 (2011), 90–110, §2 and (7.2).
* M. Grillakis, J. Shatah, W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. 74 (1987), 160–197, Theorems 3.3–3.5.
-/

public section

open Filter Function NormedSpace Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-! ### The action along a branch of bound states -/

/-- **The derivative of the action along a branch of critical points.** If `φ ω` is a critical
point of `𝓔 - ω 𝓠`, `φ` is differentiable at `ω` and `ν ↦ 𝓠 (φ ν)` is continuous at `ω`, then
`ν ↦ 𝓔 (φ ν) - ν 𝓠 (φ ν)` has derivative `-𝓠 (φ ω)` at `ω`. -/
theorem hasDerivAt_sub_mul_comp_of_hasFDerivAt_eq_zero {𝓔 𝓠 : X → ℝ} {φ : ℝ → X} {φ' : X}
    {ω : ℝ} (hcrit : HasFDerivAt (fun u ↦ 𝓔 u - ω * 𝓠 u) (0 : X →L[ℝ] ℝ) (φ ω))
    (hφ : HasDerivAt φ φ' ω) (h𝓠 : ContinuousAt (fun ν ↦ 𝓠 (φ ν)) ω) :
    HasDerivAt (fun ν ↦ 𝓔 (φ ν) - ν * 𝓠 (φ ν)) (-𝓠 (φ ω)) ω := by
  -- Split `𝓔 (φ ν) - ν 𝓠 (φ ν)` as `(𝓔 - ω 𝓠) (φ ν) - (ν - ω) 𝓠 (φ ν)`. The first term is
  -- stationary at `ω`, and the second is a product whose factor `ν - ω` vanishes at `ω`, so it
  -- needs only continuity of `𝓠 ∘ φ`.
  have h₁ := hcrit.comp_hasDerivAt ω hφ
  have h₂ : HasDerivAt (fun ν ↦ (ν - ω) * 𝓠 (φ ν)) (𝓠 (φ ω)) ω := by
    simpa using ((hasDerivAt_id ω).sub_const ω).smul_of_eq_zero h𝓠 (sub_self ω)
  convert HasDerivAt.sub h₁ h₂ using 1
  · ext ν
    simp only [Pi.sub_apply, comp_apply]
    ring
  · simp

/-- **The second derivative of the action along a branch of bound states.** Let `φ ν` be a
critical point of `𝓔 - ν 𝓠`, `φ` be differentiable at `ν` and `ν ↦ 𝓠 (φ ν)` be continuous at `ν`,
for every `ν` near `ω`, and let `ν ↦ 𝓠 (φ ν)` have derivative `q'` at `ω`. Then the derivative of
`𝔞 ν = 𝓔 (φ ν) - ν 𝓠 (φ ν)` has derivative `-q'` at `ω`. -/
theorem hasDerivAt_deriv_sub_mul_comp_of_hasFDerivAt_eq_zero {𝓔 𝓠 : X → ℝ} {φ : ℝ → X}
    {q' ω : ℝ} (hcrit : ∀ᶠ ν in 𝓝 ω, HasFDerivAt (fun u ↦ 𝓔 u - ν * 𝓠 u) (0 : X →L[ℝ] ℝ) (φ ν) ∧
      DifferentiableAt ℝ φ ν ∧ ContinuousAt (fun ν ↦ 𝓠 (φ ν)) ν)
    (h𝓠 : HasDerivAt (fun ν ↦ 𝓠 (φ ν)) q' ω) :
    HasDerivAt (deriv fun ν ↦ 𝓔 (φ ν) - ν * 𝓠 (φ ν)) (-q') ω := by
  have hderiv : (deriv fun ν ↦ 𝓔 (φ ν) - ν * 𝓠 (φ ν)) =ᶠ[𝓝 ω] fun ν ↦ -𝓠 (φ ν) := by
    filter_upwards [hcrit] with ν ⟨hν, hφν, h𝓠ν⟩
    exact (hasDerivAt_sub_mul_comp_of_hasFDerivAt_eq_zero hν hφν.hasDerivAt h𝓠ν).deriv
  exact h𝓠.neg.congr_of_eventuallyEq hderiv

/-- **The second derivative of the action for the charge `‖ι ·‖ ^ 2 / 2`.** Let `φ ν` be a
critical point of `𝓔 - ν ‖ι ·‖ ^ 2 / 2` and `φ` be differentiable at `ν`, for every `ν` near `ω`,
and let `φ` have derivative `φ'` at `ω`. Then the derivative of
`𝔞 ν = 𝓔 (φ ν) - ν ‖ι (φ ν)‖ ^ 2 / 2` has derivative `-⟪ι (φ ω), ι φ'⟫` at `ω`. -/
theorem hasDerivAt_deriv_sub_mul_half_norm_sq {𝓔 : X → ℝ} {ι : X →L[ℝ] H} {φ : ℝ → X} {φ' : X}
    {ω : ℝ} (hcrit : ∀ᶠ ν in 𝓝 ω, HasFDerivAt (fun u ↦ 𝓔 u - ν * (‖ι u‖ ^ 2 / 2))
      (0 : X →L[ℝ] ℝ) (φ ν) ∧ DifferentiableAt ℝ φ ν)
    (hφ : HasDerivAt φ φ' ω) :
    HasDerivAt (deriv fun ν ↦ 𝓔 (φ ν) - ν * (‖ι (φ ν)‖ ^ 2 / 2)) (-⟪ι (φ ω), ι φ'⟫) ω := by
  have hq : HasDerivAt (fun ν ↦ ‖ι (φ ν)‖ ^ 2 / 2) ⟪ι (φ ω), ι φ'⟫ ω := by
    have h := (HasDerivAt.norm_sq (ι.hasFDerivAt.comp_hasDerivAt ω hφ)).div_const 2
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at h
  refine hasDerivAt_deriv_sub_mul_comp_of_hasFDerivAt_eq_zero (𝓠 := fun u ↦ ‖ι u‖ ^ 2 / 2) ?_ hq
  filter_upwards [hcrit] with ν ⟨hν, hφν⟩
  exact ⟨hν, hφν, ((ι.continuous.continuousAt.comp hφν.continuousAt).norm.pow 2).div_const 2⟩

/-- The charge `‖ι ·‖ ^ 2 / 2` has derivative `⟪ι u, ι ·⟫` at `u`. -/
theorem hasFDerivAt_norm_sq_div_two (ι : X →L[ℝ] H) (u : X) :
    HasFDerivAt (fun v ↦ ‖ι v‖ ^ 2 / 2) ((innerSL ℝ).bilinearComp ι ι u) u := by
  convert (ι.hasFDerivAt (x := u)).norm_sq.mul_const (2⁻¹ : ℝ) using 1
  · ext v
    simp [div_eq_mul_inv]
  · ext v
    simp

/-- **Differentiating the bound-state equation.** Let `𝓔` have derivative `𝓔' u` at every `u`
near `φ ω`, and let `𝓔'` have derivative `𝓔''` at `φ ω`. If `φ ν` is a critical point of
`𝓔 - ν ‖ι ·‖ ^ 2 / 2` for every `ν` near `ω` and `φ` has derivative `φ'` at `ω`, then
`𝓔'' φ' p = ⟪ι (φ ω), ι p⟫ + ω ⟪ι φ', ι p⟫` for every `p`. Equivalently, the second variation
`𝓔'' - ω ⟪ι ·, ι ·⟫` of the action at `φ ω` maps `φ'` to `⟪ι (φ ω), ι ·⟫`. -/
theorem apply_eq_inner_add_mul_inner_of_hasFDerivAt {𝓔 : X → ℝ} {𝓔' : X → X →L[ℝ] ℝ}
    {𝓔'' : X →L[ℝ] X →L[ℝ] ℝ} {ι : X →L[ℝ] H} {φ : ℝ → X} {φ' : X} {ω : ℝ}
    (h𝓔 : ∀ᶠ u in 𝓝 (φ ω), HasFDerivAt 𝓔 (𝓔' u) u) (h𝓔' : HasFDerivAt 𝓔' 𝓔'' (φ ω))
    (hcrit : ∀ᶠ ν in 𝓝 ω, HasFDerivAt (fun u ↦ 𝓔 u - ν * (‖ι u‖ ^ 2 / 2)) (0 : X →L[ℝ] ℝ) (φ ν))
    (hφ : HasDerivAt φ φ' ω) (p : X) :
    𝓔'' φ' p = ⟪ι (φ ω), ι p⟫ + ω * ⟪ι φ', ι p⟫ := by
  set L := (innerSL ℝ).bilinearComp ι ι
  -- Near `ω`, the critical point equation reads `𝓔' (φ ν) = ν • L (φ ν)`.
  have heq : (fun ν ↦ 𝓔' (φ ν)) =ᶠ[𝓝 ω] fun ν ↦ ν • L (φ ν) := by
    filter_upwards [hcrit, hφ.continuousAt.eventually h𝓔] with ν hν hν'
    have h := hν'.sub ((hasFDerivAt_norm_sq_div_two ι (φ ν)).const_mul ν)
    exact sub_eq_zero.mp (h.unique hν)
  have h₁ := (h𝓔'.comp_hasDerivAt ω hφ).congr_of_eventuallyEq heq.symm
  have h₂ := (hasDerivAt_id ω).fun_smul (L.hasFDerivAt.comp_hasDerivAt ω hφ)
  have h := congr($(h₁.unique h₂) p)
  simpa [L, add_comm] using h

/-! ### Positivity and coercivity of the second variation -/

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- **Positivity of the second variation under the charge and phase constraints.** Let `S` be a
symmetric bilinear form on `X`, and let `χ`, `ψ`, `φ`, `φ'` satisfy:

* `S χ = μ ⟪ι χ, ι ·⟫` with `μ ≠ 0`, and `⟪ι χ, ι ψ⟫ = 0`;
* `S q q > 0` for every nonzero `q` orthogonal in `H` to `χ` and `ψ`;
* `S φ' = ⟪ι φ, ι ·⟫`, `⟪ι ψ, ι φ'⟫ = 0` and `⟪ι φ, ι φ'⟫ < 0`.

Then `S p p > 0` for every nonzero `p` orthogonal in `H` to `φ` and `ψ`. For the second variation
`S` of the action at a bound state `φ` on a branch with derivative `φ'`, and `ψ = J φ`, the
hypotheses follow from Ohta's assumptions (B1) and (B2a), from `S (J φ) = 0`, which is the
infinitesimal phase invariance, and from `𝔞'' > 0`; the identity for `S φ'` is
`TauCeti.apply_eq_inner_add_mul_inner_of_hasFDerivAt`. -/
theorem _root_.LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero [AddCommGroup X] [Module ℝ X]
    {S : LinearMap.BilinForm ℝ X}
    (hS : S.IsSymm)
    {ι : X →ₗ[ℝ] H} {χ ψ φ φ' p : X} {μ : ℝ} (hμ : μ ≠ 0) (hχ : ∀ q, S χ q = μ * ⟪ι χ, ι q⟫)
    (hχψ : ⟪ι χ, ι ψ⟫ = 0)
    (hpos : ∀ q, q ≠ 0 → ⟪ι χ, ι q⟫ = 0 → ⟪ι ψ, ι q⟫ = 0 → 0 < S q q)
    (hφ' : ∀ q, S φ' q = ⟪ι φ, ι q⟫) (hψφ' : ⟪ι ψ, ι φ'⟫ = 0) (hneg : ⟪ι φ, ι φ'⟫ < 0)
    (hp : p ≠ 0) (hpφ : ⟪ι φ, ι p⟫ = 0) (hpψ : ⟪ι ψ, ι p⟫ = 0) :
    0 < S p p := by
  -- Apply the constrained positivity lemma to `S` on `W = {q | ⟪ι ψ, ι q⟫ = 0}`, with `e = χ`
  -- and `h = φ'`.
  set W := LinearMap.ker ((innerₛₗ ℝ (ι ψ)).comp ι)
  have hW (q : X) : q ∈ W ↔ ⟪ι ψ, ι q⟫ = 0 := by simp [W]
  have hχ0 (q : X) : S χ q = 0 ↔ ⟪ι χ, ι q⟫ = 0 := by
    rw [hχ, mul_eq_zero, or_iff_right hμ]
  let e : W := ⟨χ, (hW χ).2 (real_inner_comm (ι χ) (ι ψ) ▸ hχψ)⟩
  let h : W := ⟨φ', (hW φ').2 hψφ'⟩
  let f : W := ⟨p, (hW p).2 hpψ⟩
  have hB := hS.restrict W
  have hposW (q : W) (hq : S.restrict W e q = 0) : 0 ≤ S.restrict W q q := by
    rcases eq_or_ne (q : X) 0 with hq0 | hq0
    · simp [hq0]
    · exact (hpos q hq0 ((hχ0 q).1 hq) ((hW q).1 q.property)).le
  have hh : S.restrict W h h < 0 := by simpa [h, hφ'] using hneg
  have hf : S.restrict W h f = 0 := by simpa [h, f, hφ'] using hpφ
  have hnonneg := LinearMap.BilinForm.apply_self_nonneg_of_apply_eq_zero hB hposW hh.le
    (fun hk ↦ hh.ne (by simp [LinearMap.mem_ker.mp hk])) hf
  refine hnonneg.lt_of_ne' fun h0 ↦ ?_
  -- A null vector `f` of `S` on `W` is in the radical, so `S f χ = 0`, and `f` is orthogonal
  -- to `χ`; then `S f f > 0`.
  have hker := (LinearMap.BilinForm.apply_self_eq_zero_iff_mem_ker_of_apply_self_neg hB hposW hh
    hf).1 h0
  have hfe : S p χ = 0 := congr($(LinearMap.mem_ker.mp hker) e)
  rw [hS.eq] at hfe
  exact (hpos p hp ((hχ0 p).1 hfe) hpψ).ne' h0

/-- **Coercivity of the second variation at a stable bound state.** Let `X` be reflexive, and let
`S` be a bounded symmetric bilinear form on `X` satisfying the hypotheses of
`LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero` and Ohta's assumption (B3), needed only along
sequences orthogonal in `H` to `φ` and `ψ`: `p ↦ S p p` is weakly sequentially lower
semicontinuous, and `liminf S (u n) (u n) > 0` for every sequence of unit vectors tending weakly
to `0`. Then there is `c > 0` with `c ‖p‖ ^ 2 ≤ S p p` for every `p` orthogonal in `H` to `φ`
and `ψ`. -/
theorem exists_pos_mul_norm_sq_le_apply_self_of_inner_eq_zero
    (hX : Surjective (inclusionInDoubleDual ℝ X)) {S : X →L[ℝ] X →L[ℝ] ℝ}
    (hS : ∀ p q, S p q = S q p) {ι : X →L[ℝ] H} {χ ψ φ φ' : X} {μ : ℝ} (hμ : μ ≠ 0)
    (hχ : ∀ q, S χ q = μ * ⟪ι χ, ι q⟫) (hχψ : ⟪ι χ, ι ψ⟫ = 0)
    (hpos : ∀ q, q ≠ 0 → ⟪ι χ, ι q⟫ = 0 → ⟪ι ψ, ι q⟫ = 0 → 0 < S q q)
    (hφ' : ∀ q, S φ' q = ⟪ι φ, ι q⟫) (hψφ' : ⟪ι ψ, ι φ'⟫ = 0) (hneg : ⟪ι φ, ι φ'⟫ < 0)
    (hlsc : ∀ (u : ℕ → X) (p : X), (∀ n, ⟪ι φ, ι (u n)⟫ = 0 ∧ ⟪ι ψ, ι (u n)⟫ = 0) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X p)) →
        S p p ≤ liminf (fun n ↦ S (u n) (u n)) atTop)
    (hnull : ∀ u : ℕ → X, (∀ n, ⟪ι φ, ι (u n)⟫ = 0 ∧ ⟪ι ψ, ι (u n)⟫ = 0) → (∀ n, ‖u n‖ = 1) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 0) →
        0 < liminf (fun n ↦ S (u n) (u n)) atTop) :
    ∃ c > 0, ∀ p, ⟪ι φ, ι p⟫ = 0 → ⟪ι ψ, ι p⟫ = 0 → c * ‖p‖ ^ 2 ≤ S p p := by
  set V := ((innerSL ℝ (ι φ)).comp ι).ker ⊓ ((innerSL ℝ (ι ψ)).comp ι).ker
  have hV (p : X) : p ∈ V ↔ ⟪ι φ, ι p⟫ = 0 ∧ ⟪ι ψ, ι p⟫ = 0 := by simp [V]
  have hVc : IsClosed (V : Set X) :=
    (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)
  have hSsymm : LinearMap.BilinForm.IsSymm (ContinuousLinearMap.toLinearMap₁₂ S) :=
    ⟨fun p q ↦ by simpa using hS p q⟩
  obtain ⟨c, hc, hcV⟩ := exists_pos_mul_norm_sq_le_apply_self hX hVc
    (fun p hp hp0 ↦ by
      simpa using LinearMap.BilinForm.apply_self_pos_of_inner_eq_zero
        (S := ContinuousLinearMap.toLinearMap₁₂ S) hSsymm (ι := (ι : X →ₗ[ℝ] H)) hμ
        (by simpa using hχ) hχψ (by simpa using hpos) (by simpa using hφ') hψφ' hneg hp0
        ((hV p).1 hp).1 ((hV p).1 hp).2)
    (fun u p hu ↦ hlsc u p fun n ↦ (hV _).1 (hu n)) (fun u hu ↦ hnull u fun n ↦ (hV _).1 (hu n))
  exact ⟨c, hc, fun p hpφ hpψ ↦ hcV p ((hV p).2 ⟨hpφ, hpψ⟩)⟩

end TauCeti
