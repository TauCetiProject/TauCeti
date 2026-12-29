/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.Phase
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.HermiteBiehler
public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Representation
import TauCeti.Analysis.Meromorphic.Conj

/-!
# The phase derivative of a Hermite–Biehler function as a sum over zeros

Let `E` be a Hermite–Biehler function with reflection `E#(z) = conj (E (conj z))`, and let `(aᵢ)` be
the conjugates of its zeros in the lower half-plane, counted with multiplicity. These are the zeros
in the upper half-plane of the meromorphic inner function `θ = E# / E`
(`TauCeti.IsHermiteBiehler.analyticOrderAt_conj_div`), so `θ = α e^{icz} B` with `|α| = 1`, `c ≥ 0`
and `B` the Blaschke product of the `aᵢ`. At each real `x` with `E(x) ≠ 0`,

`2π K(x, x) / |E(x)|² = |θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²`

with `K` the de Branges kernel of `E`
(`TauCeti.IsHermiteBiehler.exists_representation_conj_div`). If `E = |E| e^{-iψ}` near `x` on the
real line with `ψ` continuous at `x`, the left side is `2ψ'(x)`
(`TauCeti.IsHermiteBiehler.exists_hasSum_two_mul_deriv_phase_sub`).

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {E : ℂ → ℂ}

/-- The modulus of the derivative of `θ = E# / E` on the real line: where `E(x) ≠ 0`,
`|θ'(x)| = 2 |π K(x, x) / |E(x)|²|`. -/
private theorem norm_deriv_conj_div_ofReal (hE : Differentiable ℂ E) {x : ℝ} (hx : E x ≠ 0) :
    ‖deriv (fun z ↦ conj (E (conj z)) / E z) x‖ =
      |2 * (π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2)| := by
  have h := congrArg norm (logDeriv_conj_comp_conj_div_ofReal hE x)
  rw [logDeriv_apply, norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h
  have h1 : ‖conj (E (conj (x : ℂ))) / E x‖ = 1 := by simp [hx]
  rwa [h1, div_one] at h

namespace IsHermiteBiehler

variable {ι : Type*} {a : ι → ℂ}

/-- **The representation of `E# / E`.** Let `E` be Hermite–Biehler, and let the `conj aᵢ` be the
zeros of `E` in the lower half-plane, counted with multiplicity. Then
`E#(z) / E(z) = α e^{icz} B(z)` on the upper half-plane, with `|α| = 1`, `c ≥ 0` and `B` the
Blaschke product of the `aᵢ`; and `2π K(x, x) / |E(x)|² = c + ∑ 2 Im aᵢ / |x - aᵢ|²` at each real
`x` with `E(x) ≠ 0`. -/
theorem exists_representation_conj_div (hE : IsHermiteBiehler E) (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → analyticOrderAt E (conj z) = {i | a i = z}.encard) :
    ∃ (α : ℂ) (c : ℝ), ‖α‖ = 1 ∧ 0 ≤ c ∧
      EqOn (fun z ↦ conj (E (conj z)) / E z)
        (fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z) upperHalfPlaneSet ∧
      ∀ x : ℝ, E x ≠ 0 → HasSum (fun i ↦ 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2)
        (2 * (π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2) - c) := by
  have hθ := hE.isMeromorphicInner
  have hord' (z : ℂ) (hz : 0 < z.im) := (hE.analyticOrderAt_conj_div hz).trans (hord z hz)
  obtain ⟨α, c, hα, hc, hrep⟩ := hθ.exists_eqOn_const_mul_cexp_mul_blaschkeProduct ha hord'
  refine ⟨α, c, hα, hc, hrep, fun x hx ↦ ?_⟩
  have hd := hE.differentiable
  have hd' : Differentiable ℂ fun z ↦ conj (E (conj z)) := fun z ↦
    differentiableAt_conj_conj_iff.2 (hd (conj z))
  have h := hasSum_norm_deriv_ofReal_sub ha
    (hθ.isUpperHalfPlaneInner.summable_im_div ha hord') hα hc hrep
    (hθ.ofReal_notMem_closure_range_conj ha hord' x)
    ((hd'.analyticAt _).div (hd.analyticAt _) hx)
  have hK := hE.re_deBrangesKernel_self_pos hx
  rwa [norm_deriv_conj_div_ofReal hd hx, abs_of_nonneg (by positivity)] at h

/-- **The derivative of the phase as a sum over zeros.** Let `E` be Hermite–Biehler, and let the
`conj aᵢ` be its zeros in the lower half-plane, counted with multiplicity. There is `c ≥ 0` such
that `2ψ'(x) = c + ∑ 2 Im aᵢ / |x - aᵢ|²` for every real `x` with `E(x) ≠ 0` and every `ψ`
continuous at `x` with `E = |E| e^{-iψ}` on the real line near `x`. -/
theorem exists_hasSum_two_mul_deriv_phase_sub (hE : IsHermiteBiehler E) (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → analyticOrderAt E (conj z) = {i | a i = z}.encard) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : ℝ) (ψ : ℝ → ℝ), E x ≠ 0 → ContinuousAt ψ x →
      (∀ᶠ y : ℝ in 𝓝 x, E y = ‖E y‖ * cexp (-(I * ψ y))) →
        HasSum (fun i ↦ 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2) (2 * deriv ψ x - c) := by
  obtain ⟨α, c, -, hc, -, h⟩ := hE.exists_representation_conj_div ha hord
  refine ⟨c, hc, fun x ψ hx hψ hEψ ↦ ?_⟩
  rw [(hasDerivAt_phase hE.differentiable hx hψ hEψ).deriv]
  exact h x hx

end IsHermiteBiehler

end TauCeti
