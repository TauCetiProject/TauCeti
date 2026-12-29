/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Equivariant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Unimodular
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Determinant

/-!
# Equivariant functions times automorphic forms are integrable over the Bessel quotient

Let `Y` be a grading of the hermitian space `V = (J, x)` over a CM field `E`, and
let `R(𝔸) ⊆ G(s)` be the adelic Bessel group. Fix an equivariant function `W` on
`R(𝔸)` (`TauCeti.FramedHermitianSpace.IsBesselEquivariant`) and an automorphic function `y` on the
ambient group `G(s)` (`TauCeti.FramedHermitianSpace.IsAutomorphicFunction`). For every point
`x ∈ G(s)` the function `r ↦ W(r) · conj(y(r x))`, or more simply `r ↦ W(r) · y(r x)`, is integrable
over the quotient `[R] = R(E) \ R(𝔸)` against the cutoff measure of the rational Bessel points.

The function is continuous, because `W` and `y` are, and it is left invariant under `R(E)`: `W` is
invariant there by equivariance and `y` is invariant under the rational points of `G(s)`, which
contain `R(E)`. Since `R(E)` is cocompact in `R(𝔸)`
(`TauCeti.FramedHermitianSpace.exists_isCompact_besselRationalPoints_mul_eq_univ`), a continuous
`R(E)`-invariant function is integrable over `[R]`
(`MeasureTheory.Subgroup.integrable_cutoffMeasure_of_isCompact`).

This is the integrability that makes the Bessel period `∫_{[R]} W(r) conj(y(r x)) dr` well defined,
and in turn lets that period be represented by the Poincaré map.

## Main results

* `TauCeti.FramedHermitianSpace.IsBesselEquivariant.integrable_mul`: `r ↦ W(r) · y(r x)` is
  integrable over `[R]`.
* `TauCeti.FramedHermitianSpace.integrable_besselSourceFn_adelicFunction_mul`: the case `W = 𝒲_φ`,
  for an algebraic modular form `φ` on the definite unitary group `U(X)`.

## Attribution

Adapted from `New.Grading.IsEquivariant.integrable_mul`, the integrability underlying the Bessel
period, in the Bessel period development (`src/Lib/Weil/Periods/BesselIntegral.lean`) of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There the quotient
measure is a cutoff measure of `src/Lib/Adelic/QuotientMeasure/Basic.lean`; here it is
`Subgroup.cutoffMeasure`, and the cocompact-quotient integrability is
`MeasureTheory.Subgroup.integrable_cutoffMeasure_of_isCompact`.
-/

public section
noncomputable section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)
  [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
  {μ : Measure (V.besselGroup Y)} [μ.IsHaarMeasure]

variable {V Y} in
/-- **An equivariant function times an automorphic form is integrable over the Bessel quotient.**
For an equivariant function `W` on `R(𝔸)`, an automorphic function `y` on `G(s)`, and any
`x ∈ G(s)`, the function `r ↦ W(r) · y(r x)` is integrable over `[R] = R(E) \ R(𝔸)` against the
cutoff measure of the rational Bessel points. The same holds with `conj (y (r x))` in place of
`y (r x)`, by applying the lemma to the automorphic function `conj ∘ y`. -/
theorem IsBesselEquivariant.integrable_mul {ψ : AddChar 𝔸[E] ℂ} {W : V.besselGroup Y → ℂ}
    (hW : V.IsBesselEquivariant Y ψ W) {y : adelicUnitaryGroup E s → ℂ}
    (hy : V.IsAutomorphicFunction y) (x : adelicUnitaryGroup E s) :
    Integrable (fun r : V.besselGroup Y ↦ W r * y ((r : adelicUnitaryGroup E s) * x))
      (((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_besselRationalPoints_mul_eq_univ Y
  refine Subgroup.integrable_cutoffMeasure_of_isCompact _ hC hΓC
    (hW.continuous.mul (hy.continuous.comp (by fun_prop))) fun γ hγ r ↦ ?_
  have hγ' : (γ : adelicUnitaryGroup E s) ∈ V.besselRationalPoints Y := Subgroup.mem_subgroupOf.1 hγ
  simp only [hW.rational_mul γ r hγ', Subgroup.coe_mul, mul_assoc,
    hy.rationalPoint_mul (V.besselRationalPoints_le_rationalPoints Y hγ')]

/-- The integrand `r ↦ 𝒲_φ(r) y(r x)` of the Bessel period, for an algebraic modular form `φ` on
`U(X)`, an automorphic function `y` on `G(s)` and `x ∈ G(s)`, is integrable over `[R]`. Here `𝒲_φ`
is formed with the additive character `ψ` and the linear form `t` on the values of `φ`. -/
theorem integrable_besselSourceFn_adelicFunction_mul (hm : Odd m) {ψ : AddChar 𝔸[E] ℂ}
    (hψc : Continuous ψ) (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1) {M : Type*} [AddCommMonoid M]
    [Module ℂ M] {ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : X → ℤˣ)) M}
    {t : M →ₗ[ℂ] ℂ} (ht : ∀ v, Continuous fun z ↦ t (ρ z v))
    (φ : ((standard E X).algebraicModularForms ρ).toSubmodule) {y : adelicUnitaryGroup E s → ℂ}
    (hy : V.IsAutomorphicFunction y) (x : adelicUnitaryGroup E s) :
    Integrable (fun r : V.besselGroup Y ↦
        V.besselSourceFn Y ψ (Representation.adelicFunction ρ t φ.val.val) r * y (r * x))
      (((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ) := by
  -- as `J` is invertible, the middle vector of a string of odd length has norm `-N ≠ 0`
  have hN : N ≠ 0 :=
    ((Y.isUnit_gram_iff.1 V.isUnit_gram).resolve_left (Nat.not_even_iff_odd.2 hm)).ne_zero
  exact (V.isBesselEquivariant_besselSourceFn_adelicFunction Y ρ t ht φ.val.property
    ((standard E X).isLocallyConstant_val_of_mem_algebraicModularForms ρ φ.property)
    hm hN ψ hψc hψ).integrable_mul hy x

end TauCeti.FramedHermitianSpace
