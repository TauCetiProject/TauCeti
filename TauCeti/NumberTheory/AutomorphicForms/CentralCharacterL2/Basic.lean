/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.MeasureTheory.Function.EquivariantL2.GeneralLinearGroup
public import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.GeneralLinearGroup
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.Twist
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Center

/-!
# Square integrable functions on `GLₙ(𝔸)` with a central character

Let `K` be a number field with adele ring `𝔸`, and let `ω` be a unitary character of the idele group
`𝔸ˣ` that is trivial on `Kˣ`. Then `z γ ↦ ω z` is a well-defined unitary character of the group
`Z(𝔸) GLₙ(K)` of products of an invertible scalar matrix over `𝔸` and an invertible matrix over `K`.
This file constructs the Hilbert space `L²(Z(𝔸) GLₙ(K) \ GLₙ(𝔸), ω)` of measurable functions `f` on
`GLₙ(𝔸)` with `f (z γ g) = ω z * f g` and `|f|²` integrable over `Z(𝔸) GLₙ(K) \ GLₙ(𝔸)`, on which
`GLₙ(𝔸)` acts by right translation. The representations in its discrete spectrum are the discrete
automorphic representations with central character `ω`.

The integral is taken for a measure on `Z(𝔸) GLₙ(K) \ GLₙ(𝔸)` that is invariant under right
translation and finite on compact sets. Such a measure exists because `Z(𝔸) GLₙ(K)` is closed and
its modular character and that of `GLₙ(𝔸)` are trivial on it; it is unique up to a constant by
`Subgroup.exists_eq_smul_of_smulInvariantMeasure`. The space is an instance of
`TauCeti.EquivariantL2`, so it is complete, right translation is unitary
(`TauCeti.EquivariantL2.isUnitary_rightTranslation`), and rescaling the measure rescales the squared
norm (`TauCeti.EquivariantL2.norm_sq_toEquivariantL2_smul_measure`). The functions that represent
its elements are described by `TauCeti.isEquivariantL2_centerMulRangeCharacter_iff`, and scalar
matrices act through `ω` by `TauCeti.EquivariantL2.rightTranslation_scalar`. Continuity of `ω` is
not needed for any of this.

Multiplication by `χ ∘ det`, for a continuous unitary character `χ` of `𝔸ˣ` that is trivial on `Kˣ`,
takes the space for `ω` to the space for `ω χⁿ`, and the representation to its twist.

The group `Z(𝔸) GLₙ(K)` is `Matrix.GeneralLinearGroup.centerMulRange ι K 𝔸[K]`, and its character
`z γ ↦ ω z` is `Matrix.GeneralLinearGroup.centerMulRangeCharacter ω hω`.

## Main definitions

* `TauCeti.CentralCharacterL2 hω ρ`: the Hilbert space.

## Main results

* `TauCeti.isClosed_centerMulRange_adeleRing`: `Z(𝔸) GLₙ(K)` is closed in `GLₙ(𝔸)`.
* `TauCeti.exists_smulInvariantMeasure_centerMulRange_adeleRing`: the invariant measure.
* `TauCeti.continuous_rightTranslation_apply_centralCharacterL2`: right translation is strongly
  continuous.
* `TauCeti.unitarilyEquivalent_charTwist_det_centralCharacterL2`: the twist by `χ ∘ det` of the
  space for `ω` is the space for `ω χⁿ`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §10.
-/

public noncomputable section

open Matrix MeasureTheory Measure MulAction NumberField Matrix.GeneralLinearGroup
open scoped NNReal NumberField.AdeleRing

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `Z(𝔸) GLₙ(K)` is closed in `GLₙ(𝔸)`. -/
instance isClosed_centerMulRange_adeleRing :
    IsClosed (centerMulRange ι K 𝔸[K] : Set (GL ι 𝔸[K])) :=
  isClosed_centerMulRange (GlobalNumberFields.isClosed_principalSubgroup K)

/-- `Z(𝔸) GLₙ(K)` is locally compact. -/
instance locallyCompactSpace_centerMulRange_adeleRing :
    LocallyCompactSpace (centerMulRange ι K 𝔸[K]) :=
  IsClosed.locallyCompactSpace (s := (centerMulRange ι K 𝔸[K] : Set (GL ι 𝔸[K]))) inferInstance

/-- **The invariant measure on `Z(𝔸) GLₙ(K) \ GLₙ(𝔸)`**: there is a nonzero measure that is
invariant under right translation by `GLₙ(𝔸)` and finite on compact sets. -/
theorem exists_smulInvariantMeasure_centerMulRange_adeleRing :
    ∃ ρ : Measure (orbitRel.Quotient (centerMulRange ι K 𝔸[K]) (GL ι 𝔸[K])),
      ρ ≠ 0 ∧ IsFiniteMeasureOnCompacts ρ ∧
        SMulInvariantMeasure (GL ι 𝔸[K])ᵐᵒᵖ
          (orbitRel.Quotient (centerMulRange ι K 𝔸[K]) (GL ι 𝔸[K])) ρ :=
  Subgroup.exists_smulInvariantMeasure _ modularCharacter_coe_centerMulRange

variable {K ι} [Nonempty ι] {ω : 𝔸[K]ˣ →* unitary ℂ}
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K 𝔸[K]) x) = 1)
  (ρ : Measure (orbitRel.Quotient (centerMulRange ι K 𝔸[K]) (GL ι 𝔸[K])))

/-- **The `L²` space with central character `ω`.** Let `ω` be a unitary character of the idele group
of `K` that is trivial on `Kˣ`, and let `ρ` be a measure on `Z(𝔸) GLₙ(K) \ GLₙ(𝔸)`. This is the
Hilbert space of measurable functions `f` on `GLₙ(𝔸)` with `f (z γ g) = ω z * f g`, for scalar
matrices `z` over `𝔸` and `γ` in `GLₙ(K)`, such that `∫ |f|² dρ` is finite, modulo functions
that vanish on almost every orbit. -/
abbrev CentralCharacterL2 : Type _ := EquivariantL2 (centerMulRangeCharacter (n := ι) ω hω) ρ ℂ

variable {ρ}

variable [SMulInvariantMeasure (GL ι 𝔸[K])ᵐᵒᵖ
  (orbitRel.Quotient (centerMulRange ι K 𝔸[K]) (GL ι 𝔸[K])) ρ]

/-- **Right translation by `GLₙ(𝔸)` on the `L²` space with central character `ω` is strongly
continuous.** By `TauCeti.EquivariantL2.isUnitary_rightTranslation` it is unitary. -/
theorem continuous_rightTranslation_apply_centralCharacterL2 [IsFiniteMeasureOnCompacts ρ]
    (v : CentralCharacterL2 hω ρ) : Continuous fun g ↦
      EquivariantL2.rightTranslation (GL ι 𝔸[K]) ℂ (centerMulRangeCharacter ω hω) ρ g v :=
  EquivariantL2.continuous_rightTranslation_apply_of_isClosed v

omit [Nonempty ι] in
/-- For a continuous unitary character `χ` of the idele group, the function `χ ∘ det` on `GLₙ(𝔸)` is
measurable. -/
theorem measurable_coe_comp_det {χ : 𝔸[K]ˣ →* unitary ℂ} (hχ : Continuous χ) :
    Measurable fun g : GL ι 𝔸[K] ↦ ((χ.comp det) g : ℂ) :=
  (continuous_subtypeVal.comp (hχ.comp GeneralLinearGroup.continuous_det)).measurable

variable {hω} in
/-- **Twisting the spectrum of `GLₙ`**: for idele class characters `ω` and `χ`, the twist by
`χ ∘ det` of the representation of `GLₙ(𝔸)` on `L²(Z(𝔸) GLₙ(K) \ GLₙ(𝔸), ω)` is unitarily
equivalent to the representation on `L²(Z(𝔸) GLₙ(K) \ GLₙ(𝔸), ω χⁿ)`. -/
theorem unitarilyEquivalent_charTwist_det_centralCharacterL2 {χ : 𝔸[K]ˣ →* unitary ℂ}
    (hχ : Continuous χ) (hχK : ∀ x : Kˣ, χ (Units.map (algebraMap K 𝔸[K]) x) = 1)
    {hωχ : ∀ x : Kˣ, (ω * χ ^ Fintype.card ι) (Units.map (algebraMap K 𝔸[K]) x) = 1} :
    (ContRepresentation.charTwist (Unitary.toUnits.comp (χ.comp det))
      (EquivariantL2.rightTranslation (GL ι 𝔸[K]) ℂ
        (centerMulRangeCharacter ω hω) ρ)).UnitarilyEquivalent
      (EquivariantL2.rightTranslation (GL ι 𝔸[K]) ℂ
        (centerMulRangeCharacter (ω * χ ^ Fintype.card ι) hωχ) ρ) :=
  EquivariantL2.unitarilyEquivalent_charTwist_rightTranslation (measurable_coe_comp_det hχ)
    fun k ↦ centerMulRangeCharacter_mul_pow_card hω hχK k

end TauCeti
