/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import TauCeti.Data.Finsupp.Factorial

/-!
# The jet series of a datum

Let `W` be Weil data of a CM field `E`, `V` the space of data of signs `s`, and `θ` a bounded
linear form on `𝒮(V)`, typically a theta functional of a lattice. For `a ∈ ℂ` and `f ∈ 𝒮(V)`, the
**jet series** of `f` is the power series in the real coordinates `z_{w,i}`,
`(w, i) ∈ InfinitePlace E × n`,
```
J_a(f) = Σ_μ (a ^ |μ| / μ!) · θ(v_{z^μ} ⊗ f) · z^μ,
```
where `v_{z^μ}` is the Fock vector of the monomial `z^μ` and `v ⊗ f` is the real insertion.

As motivation: if all signs are `+1` and `f` lies in the finite part, `J_a(f)` is the Taylor
series at `0` of `z ↦ Θ_f(a z)`, where `Θ_f` is the theta function of `f`. The factor `1 / μ!`
cancels the factorials of the jet pairing `jet_P(F) = (P(∂) F)(0)`, so the jet of `J_a(f)` along
a polynomial `P` is `θ(v_{P(a ·)} ⊗ f)`.

## Main definitions

* `TauCeti.WeilData.jetSeries θ a`: the jet series `f ↦ J_a(f)`, as a linear map.

## Main results

* `TauCeti.WeilData.coeff_jetSeries`: the coefficients of `J_a(f)`.
* `TauCeti.WeilData.jetPairing_jetSeries`: `jet_P(J_a(f)) = θ(v_{P(a ·)} ⊗ f)`.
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

/-- Rescaling the variables by `a` multiplies the monomial `r X^d` by `a ^ |d|`. -/
private theorem aeval_smul_X_monomial {σ : Type*} (a r : ℂ) (d : σ →₀ ℕ) :
    aeval (fun i ↦ a • X i) (monomial d r : MvPolynomial σ ℂ) =
      (r * a ^ d.degree) • (monomial d 1 : MvPolynomial σ ℂ) := by
  rw [smul_monomial, smul_eq_mul, mul_one, aeval_monomial, monomial_eq, C_mul, algebraMap_eq]
  simp only [smul_eq_C_mul, mul_pow, Finsupp.prod_mul]
  rw [Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, map_pow]
  ring

/-- The **jet series** `J_a(f) = Σ_μ (a ^ |μ| / μ!) · θ(v_{z^μ} ⊗ f) · z^μ` of `f ∈ 𝒮(V)`, in the
variables `z_{w,i}`, `(w, i) ∈ InfinitePlace E × n`: the coefficient of `z^μ` is `a ^ |μ| / μ!`
times `θ` of the real insertion of the Fock vector of the monomial `z^μ` into `f`. -/
def jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) :
    W.spaceOfData s →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ :=
  LinearMap.pi fun μ ↦
    (a ^ μ.degree / μ.prod fun _ k ↦ (k.factorial : ℂ)) •
      (θ ∘L W.realIntegrated s
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (monomial μ 1))).toLinearMap

/-- The coefficient of `z^μ` in the jet series `J_a(f)` is `a ^ |μ| / μ! · θ(v_{z^μ} ⊗ f)`. -/
theorem coeff_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s)
    (μ : InfinitePlace E × n →₀ ℕ) :
    MvPowerSeries.coeff μ (W.jetSeries θ a f) =
      a ^ μ.degree / (μ.prod fun _ k ↦ (k.factorial : ℂ)) *
        θ (W.realIntegrated s
          (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (monomial μ 1)) f) :=
  (rfl)

/-- **Jets of the jet series**: the jet of `J_a(f)` along a polynomial `P` is
`jet_P(J_a(f)) = θ(v_{P(a ·)} ⊗ f)`, where `v_{P(a ·)}` is the Fock vector of `z ↦ P(a z)`. -/
@[simp]
theorem jetPairing_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s)
    (P : MvPolynomial (InfinitePlace E × n) ℂ) :
    jetPairing P (W.jetSeries θ a f) =
      θ (W.realIntegrated s (Fock.polyVector (Fock.blockSign (InfinitePlace E) s)
        (aeval (fun i ↦ a • X i) P)) f) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [jetPairing_monomial, coeff_jetSeries, aeval_smul_X_monomial, map_smul, map_smul, smul_apply,
      map_smul, smul_eq_mul]
    have hd : (d.prod fun _ k ↦ (k.factorial : ℂ)) ≠ 0 := Finsupp.prod_factorial_ne_zero d
    field_simp
  | add P Q hP hQ => simp [hP, hQ]

/-- **The constant term of the jet series** is `θ(pr_∞ f)`, the value of `θ` at the real
projection of `f`. -/
@[simp]
theorem constantCoeff_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s) :
    MvPowerSeries.constantCoeff (W.jetSeries θ a f) = θ (W.projReal s f) := by
  rw [← jetPairing_one, jetPairing_jetSeries, map_one, Fock.polyVector_one, projReal_apply]

end TauCeti.WeilData
