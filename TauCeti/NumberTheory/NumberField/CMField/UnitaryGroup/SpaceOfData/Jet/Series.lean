/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Finsupp.Weight

/-!
# The jet series of a datum

Let `W` be Weil data of a CM field `E`, `V` the space of data of signs `s`, and `θ` a bounded
linear form on `𝒮(V)`, typically a theta functional of a lattice. For `a ∈ ℂ` and `f ∈ 𝒮(V)`, the
**jet series** of `f` is the power series in variables `z_{w,i}` indexed by
`(w, i) ∈ InfinitePlace E × n` (the infinite places stand in for the CM type `Φ`),
```
J_a(f) = Σ_μ (a ^ |μ| / μ!) · θ(v_{z^μ} ⊗ f) · z^μ,
```
where `v_{z^μ}` is the Fock vector of the monomial `z^μ` and `v ⊗ f` is the real insertion.

If all signs are `+1` and `pr_∞ f = f`, `J_a(f)` is the Taylor series at `0` of
`z ↦ Θ_f(a z)`, read on lines, where `Θ_f(z) = θ(ϱ(z) f) · exp(|z|² / 2)` is the theta function
of `f`: see `TauCeti.WeilData.taylorSeries_entireTheta_smul` in `SpaceOfData/Jet/Lines.lean`.
In the definition,
`J_a(f)` is the series that represents the functional `P ↦ θ(v_{P(a ·)} ⊗ f)` through the jet
pairing `jet_P(F) = (P(∂) F)(0)` (`MvPolynomial.jetPairingDualEquiv`), where `P(a ·)` is
`MvPolynomial.rescale (fun _ ↦ a) P`. Its coefficients are the values on monomials divided by
the factorials `μ!`.

## Main definitions

* `TauCeti.WeilData.jetSeries θ a`: the jet series `f ↦ J_a(f)`, as a linear map.

## Main results

* `TauCeti.WeilData.coeff_jetSeries`: the coefficients of `J_a(f)`.
* `TauCeti.WeilData.jetPairing_jetSeries`: `jet_P(J_a(f)) = θ(v_{P(a ·)} ⊗ f)`.
* `TauCeti.WeilData.jetPairing_jetSeries_of_isHomogeneous`: for `P` homogeneous of degree `d`,
  `jet_P(J_a(f)) = a ^ d · θ(v_P ⊗ f)`.
* `TauCeti.WeilData.constantCoeff_jetSeries`: the constant term of `J_a(f)` is `θ(pr_∞ f)`.

## Attribution

Adapted from `New.Space.jetSeries`, `New.Space.jet_jetSeries_eq_theta` and
`New.Space.constantCoeff_jetSeries` in `grh/src/Lib/Weil/Construction/ThetaJets.lean` of
[lsernau/grh-lean][grh] at `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026
Anthropic, PBC). There `θ` is the fixed theta functional of the space; here it is a parameter.

[grh]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open NumberField MvPolynomial

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} [DecidableEq (InfinitePlace E)]

/-- The **jet series** `J_a(f) = Σ_μ (a ^ |μ| / μ!) · θ(v_{z^μ} ⊗ f) · z^μ` of `f ∈ 𝒮(V)`, in
variables `z_{w,i}` indexed by `(w, i) ∈ InfinitePlace E × n` (the infinite places stand in for the
CM type `Φ`). It is the series representing, through the jet pairing, the functional
`P ↦ θ(v_{P(a ·)} ⊗ f)` on polynomials. -/
def jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) :
    W.spaceOfData s →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ :=
  (jetPairingDualEquiv fun d ↦ (Finsupp.prod_factorial_ne_zero d).isUnit).symm.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun f P ↦ θ (W.realIntegrated s
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (rescale (fun _ ↦ a) P)) f))
      (by simp) (by simp) (by simp) (by simp)

/-- **Jets of the jet series**: the jet of `J_a(f)` along a polynomial `P` is
`jet_P(J_a(f)) = θ(v_{P(a ·)} ⊗ f)`, where `v_{P(a ·)}` is the Fock vector of `z ↦ P(a z)`. -/
@[simp]
theorem jetPairing_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s)
    (P : MvPolynomial (InfinitePlace E × n) ℂ) :
    jetPairing P (W.jetSeries θ a f) =
      θ (W.realIntegrated s
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (rescale (fun _ ↦ a) P)) f) := by
  rw [jetSeries, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← jetPairingDualEquiv_apply fun d ↦ (Finsupp.prod_factorial_ne_zero d).isUnit,
    LinearEquiv.apply_symm_apply, LinearMap.mk₂_apply]

/-- **Homogeneous jets of the jet series**: if `P` is homogeneous of degree `d`, the jet of `J_a(f)`
along `P` is `a ^ d · θ(v_P ⊗ f)`. -/
theorem jetPairing_jetSeries_of_isHomogeneous {P : MvPolynomial (InfinitePlace E × n) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s) :
    jetPairing P (W.jetSeries θ a f) =
      a ^ d * θ (W.realIntegrated s
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) P) f) := by
  rw [jetPairing_jetSeries, hP.rescale_const]
  simp

/-- The coefficient of `z^μ` in the jet series `J_a(f)` is `a ^ |μ| / μ! · θ(v_{z^μ} ⊗ f)`. -/
@[simp]
theorem coeff_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s)
    (μ : InfinitePlace E × n →₀ ℕ) :
    MvPowerSeries.coeff μ (W.jetSeries θ a f) =
      a ^ μ.degree / (μ.prod fun _ k ↦ (k.factorial : ℂ)) *
        θ (W.realIntegrated s
          (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (monomial μ 1)) f) := by
  rw [jetSeries, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coeff_jetPairingDualEquiv_symm,
    LinearMap.mk₂_apply, rescale_monomial, Finsupp.prod_pow_eq_pow_degree,
    ← smul_eq_mul (a ^ μ.degree) 1, ← smul_monomial]
  simp [div_eq_inv_mul, mul_assoc]

/-- **The constant term of the jet series** is `θ(pr_∞ f)`, the value of `θ` at the real
projection of `f`. -/
@[simp]
theorem constantCoeff_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s) :
    MvPowerSeries.constantCoeff (W.jetSeries θ a f) = θ (W.projReal s f) := by
  rw [← jetPairing_one, jetPairing_jetSeries, map_one, Fock.polyVector_one, projReal_apply]

end TauCeti.WeilData
