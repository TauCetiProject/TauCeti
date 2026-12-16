/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Levi.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Levi.Phase

/-!
# Multipliers of Levi elements conjugated by an adapted point

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, for a CM
field `E` with Weil data `W` containing primitive fourth and seventh roots of unity. There is a
point `γ` adapted to `D` at `t = 1` such that the Weil multiplier of every conjugated adelic Levi
element is `Δ(γ⁻¹ m(a, g₀) γ) = r Δ(g₀)` with `r υ(det a) ≥ 0`, where `υ` is the splitting
character of `W`. This fixes the phase of the scalar by which `m(a, g₀)` acts on the zero term.

## Main results

* `TauCeti.IsotropicSplitting.exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul`.

## References

Ported from the private
`New.Space.Splitting.exists_norm_sq_and_phase_of_zeroTerm_omega_levi` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇ in
/-- There is an element `γ` of the adelic unitary group adapted to `D` at `t = 1` such that the Weil
multiplier of every conjugated Levi element is `Δ(γ⁻¹ m(a, g₀) γ) = r Δ(g₀)` for some `r` with
`r υ(det a) ≥ 0`, where `υ` is the splitting character of the Weil data and `det a` the idele
`(det a_∞, det a_f)`. Here `E` contains primitive fourth and seventh roots of unity. -/
theorem exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul :
    ∃ γ : adelicUnitaryGroup E s, D.IsAdapted γ 1 ∧
      ∀ x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀, ∃ r : ℂ,
        W.weilMultiplier (γ⁻¹ * D.adelicLevi x * γ) = r * W.weilMultiplier x.2 ∧
        0 ≤ r * (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ) := by
  -- The adapted point whose frame is `diag(x_H, 1)` for the hyperbolic space `H_p` of the
  -- integral pair `c`, `ε`; the factor `r` is the multiplier of the Levi element of `H_p`.
  obtain ⟨c, ε, hc, hε, hcO, hεO, γ, hγ, e, hs, hγ₁, hγ₂⟩ :=
    D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  rw [adelicFramesAt_one_one] at hγ₁ hγ₂
  exact ⟨γ, hγ, fun x ↦ ⟨_, D.weilMultiplier_inv_mul_adelicLevi_mul_hyperbolic W hc hε
    (FramedHermitianSpace.standard E Empty) hs hγ₁ hγ₂ x,
    weilMultiplier_adelicLevi_hyperbolic_mul_upsilon_nonneg hc hε _ W hcO hεO x.1⟩⟩

end TauCeti.IsotropicSplitting
