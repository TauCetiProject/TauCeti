/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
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
norm (`TauCeti.EquivariantL2.norm_sq_toEquivariantL2_smul_measure`). Continuity of `ω` is not needed
for any of this.

The group `Z(𝔸) GLₙ(K)` is `Matrix.GeneralLinearGroup.centerMulRange ι K 𝔸[K]`, and its character
`z γ ↦ ω z` is `Matrix.GeneralLinearGroup.centralCharacter ω hω`.

## Main definitions

* `TauCeti.CentralCharacterL2 hω ρ`: the Hilbert space.

## Main results

* `TauCeti.isClosed_centerMulRange_adeleRing`: `Z(𝔸) GLₙ(K)` is closed in `GLₙ(𝔸)`.
* `TauCeti.exists_smulInvariantMeasure_centerMulRange`: the invariant measure.
* `TauCeti.isEquivariantL2_centralCharacter_iff`: the functions that represent the elements of the
  space.
* `TauCeti.rightTranslation_scalar_centralCharacterL2`: scalar matrices act through `ω`.
* `TauCeti.continuous_rightTranslation_centralCharacterL2`: right translation is strongly
  continuous.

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
theorem exists_smulInvariantMeasure_centerMulRange :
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
matrices `z` over `𝔸` and `γ` in `GLₙ(K)`, such that `∫ |f|² dρ` is finite, modulo functions with
integral zero. -/
abbrev CentralCharacterL2 : Type _ := EquivariantL2 (centralCharacter (n := ι) ω hω) ρ ℂ

variable {ρ} {f : GL ι 𝔸[K] → ℂ}

/-- The functions that represent the elements of the `L²` space with central character `ω`. -/
theorem isEquivariantL2_centralCharacter_iff :
    IsEquivariantL2 (centralCharacter (n := ι) ω hω) ρ f ↔
      Measurable f ∧ (∀ u g, f (GeneralLinearGroup.scalar ι u * g) = ω u * f g) ∧
        (∀ (γ : GL ι K) g, f (map (algebraMap K 𝔸[K]) γ * g) = f g) ∧
        MemLp (fun q ↦ ‖f q.out‖) 2 ρ := by
  have hz (u : 𝔸[K]ˣ) : GeneralLinearGroup.scalar ι u ∈ centerMulRange ι K 𝔸[K] :=
    le_sup_left (a := Subgroup.center (GL ι 𝔸[K])) (center_eq_range_scalar.ge ⟨u, rfl⟩)
  have hγ (γ : GL ι K) : map (algebraMap K 𝔸[K]) γ ∈ centerMulRange ι K 𝔸[K] :=
    le_sup_right (a := Subgroup.center (GL ι 𝔸[K])) ⟨γ, rfl⟩
  constructor
  · refine fun hf ↦ ⟨hf.stronglyMeasurable.measurable, fun u g ↦ ?_, fun γ g ↦ ?_, hf.memLp_norm⟩
    · simpa only [centralCharacter_scalar, Subgroup.smul_def, smul_eq_mul] using
        hf.map_smul ⟨_, hz u⟩ g
    · simpa only [centralCharacter_map, Subgroup.smul_def, smul_eq_mul, OneMemClass.coe_one,
        one_mul] using hf.map_smul ⟨_, hγ γ⟩ g
  · rintro ⟨hf, hfz, hfγ, hf2⟩
    refine ⟨hf.stronglyMeasurable, fun ⟨h, hh⟩ g ↦ ?_, hf2⟩
    obtain ⟨z, hz, _, ⟨γ, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hh
    obtain ⟨u, rfl⟩ := center_eq_range_scalar.le hz
    rw [centralCharacter_scalar_mul_map, Subgroup.smul_def, smul_eq_mul, mul_assoc, hfz, hfγ,
      smul_eq_mul]

variable [SMulInvariantMeasure (GL ι 𝔸[K])ᵐᵒᵖ
  (orbitRel.Quotient (centerMulRange ι K 𝔸[K]) (GL ι 𝔸[K])) ρ]

/-- **The central character**: a scalar matrix `u` over the adele ring acts on the `L²` space with
central character `ω` by the scalar `ω u`. -/
theorem rightTranslation_scalar_centralCharacterL2 (u : 𝔸[K]ˣ) (v : CentralCharacterL2 hω ρ) :
    EquivariantL2.rightTranslation (GL ι 𝔸[K]) ℂ (centralCharacter ω hω) ρ
      (GeneralLinearGroup.scalar ι u) v = (ω u : ℂ) • v := by
  have hz : GeneralLinearGroup.scalar ι u ∈ Subgroup.center (GL ι 𝔸[K]) :=
    center_eq_range_scalar.ge ⟨u, rfl⟩
  simpa only [centralCharacter_scalar] using
    EquivariantL2.rightTranslation_apply_of_mem_center (ω := centralCharacter (n := ι) ω hω)
      ⟨_, le_sup_left (a := Subgroup.center (GL ι 𝔸[K])) hz⟩ hz v

/-- **Right translation by `GLₙ(𝔸)` on the `L²` space with central character `ω` is strongly
continuous.** By `TauCeti.EquivariantL2.isUnitary_rightTranslation` it is unitary. -/
theorem continuous_rightTranslation_centralCharacterL2 [IsFiniteMeasureOnCompacts ρ]
    (v : CentralCharacterL2 hω ρ) : Continuous fun g ↦
      EquivariantL2.rightTranslation (GL ι 𝔸[K]) ℂ (centralCharacter ω hω) ρ g v :=
  EquivariantL2.continuous_rightTranslation_apply_of_isClosed v

end TauCeti
