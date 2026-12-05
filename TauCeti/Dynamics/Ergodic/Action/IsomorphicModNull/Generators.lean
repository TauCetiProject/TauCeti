/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.Action.Factor.Generators
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull

/-!
# Isomorphism mod 0 of `ℕ`- and `ℤ`-actions

For additive actions of `ℕ` or `ℤ` whose generator `1 +ᵥ ·` (and, for `ℤ`, also `-1 +ᵥ ·`) is
quasi-measure-preserving, an isomorphism mod 0 of the actions is an isomorphism mod 0 of the
single systems given by the generator `1 +ᵥ ·`: a map through its iterates, and an invertible map
through its integer powers. For the almost-everywhere inverse maps this is
`TauCeti.isIsomorphismModNullVAdd_nat_iff` and `TauCeti.isIsomorphismModNullVAdd_int_iff`, from
the corresponding statements for factor maps (`TauCeti.isFactorMapVAdd_nat_iff`,
`TauCeti.isFactorMapVAdd_int_iff`). For measurable generators, isomorphism mod 0 of the actions
is the conull-set notion `TauCeti.IsIsomorphicModNull` of the generators
(`TauCeti.isIsomorphicModNullVAdd_nat_iff`, `TauCeti.isIsomorphicModNullVAdd_int_iff`).
-/

public section

open MeasureTheory Filter Function

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {f : X → Y} {g : Y → X}

section Nat

variable [AddAction ℕ X] [AddAction ℕ Y]

/-- **Isomorphisms mod 0 of `ℕ`-actions.** For additive actions of `ℕ` whose generators
`1 +ᵥ ·` are quasi-measure-preserving, two maps are an isomorphism mod 0 of the actions exactly
when they are almost-everywhere inverse factor maps of the single systems `1 +ᵥ ·`. -/
theorem isIsomorphismModNullVAdd_nat_iff
    (hX : QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : X → X) μ μ)
    (hY : QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphismModNullVAdd ℕ f g μ ν ↔
      IsFactorMap f ((1 : ℕ) +ᵥ ·) ((1 : ℕ) +ᵥ ·) μ ν ∧
        IsFactorMap g ((1 : ℕ) +ᵥ ·) ((1 : ℕ) +ᵥ ·) ν μ ∧ g ∘ f =ᵐ[μ] id ∧ f ∘ g =ᵐ[ν] id :=
  ⟨fun h ↦ ⟨(isFactorMapVAdd_nat_iff hX).1 h.isFactorMapVAdd,
      (isFactorMapVAdd_nat_iff hY).1 h.isFactorMapVAdd_symm, h.left_inv, h.right_inv⟩,
    fun ⟨hf, hg, hl, hr⟩ ↦
      ⟨(isFactorMapVAdd_nat_iff hX).2 hf, (isFactorMapVAdd_nat_iff hY).2 hg, hl, hr⟩⟩

/-- **`ℕ`-actions are isomorphic mod 0 exactly when their generators are.** For additive actions
of `ℕ` whose generators `1 +ᵥ ·` are measurable and quasi-measure-preserving, the actions are
isomorphic mod 0 exactly when the single systems `1 +ᵥ ·` are isomorphic mod 0 through conull
invariant sets. -/
theorem isIsomorphicModNullVAdd_nat_iff (hXm : Measurable ((1 : ℕ) +ᵥ · : X → X))
    (hX : QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : X → X) μ μ)
    (hYm : Measurable ((1 : ℕ) +ᵥ · : Y → Y))
    (hY : QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphicModNullVAdd ℕ μ ν ↔
      IsIsomorphicModNull ((1 : ℕ) +ᵥ · : X → X) μ ((1 : ℕ) +ᵥ · : Y → Y) ν := by
  rw [isIsomorphicModNullVAdd_iff]
  constructor
  · rintro ⟨f, g, h⟩
    refine (isIsomorphicModNull_iff_exists_ae hXm hX hYm hY).2 ⟨h.toMod0MeasureIso, ?_⟩
    simpa only [IsIsomorphismModNullVAdd.toMod0MeasureIso_toFun] using
      ((isFactorMapVAdd_nat_iff hX).1 h.isFactorMapVAdd).comp_ae_eq
  · intro h
    obtain ⟨e⟩ := isIsomorphicModNull_iff_nonempty.1 h
    exact ⟨e.toFun, e.invFun, (isIsomorphismModNullVAdd_nat_iff hX hY).2
      ⟨e.isFactorMap, e.isFactorMap_invFun, e.invFun_comp_toFun_ae_eq,
        e.toFun_comp_invFun_ae_eq⟩⟩

end Nat

section Int

variable [AddAction ℤ X] [AddAction ℤ Y]

/-- **Isomorphisms mod 0 of `ℤ`-actions.** For additive actions of `ℤ` whose parameters
`1 +ᵥ ·` and `-1 +ᵥ ·` are quasi-measure-preserving, two maps are an isomorphism mod 0 of the
actions exactly when they are almost-everywhere inverse factor maps of the single systems
`1 +ᵥ ·`. -/
theorem isIsomorphismModNullVAdd_int_iff
    (hX : QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : X → X) μ μ)
    (hX' : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : X → X) μ μ)
    (hY : QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : Y → Y) ν ν)
    (hY' : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphismModNullVAdd ℤ f g μ ν ↔
      IsFactorMap f ((1 : ℤ) +ᵥ ·) ((1 : ℤ) +ᵥ ·) μ ν ∧
        IsFactorMap g ((1 : ℤ) +ᵥ ·) ((1 : ℤ) +ᵥ ·) ν μ ∧ g ∘ f =ᵐ[μ] id ∧ f ∘ g =ᵐ[ν] id :=
  ⟨fun h ↦ ⟨(isFactorMapVAdd_int_iff hX hX').1 h.isFactorMapVAdd,
      (isFactorMapVAdd_int_iff hY hY').1 h.isFactorMapVAdd_symm, h.left_inv, h.right_inv⟩,
    fun ⟨hf, hg, hl, hr⟩ ↦
      ⟨(isFactorMapVAdd_int_iff hX hX').2 hf, (isFactorMapVAdd_int_iff hY hY').2 hg, hl, hr⟩⟩

/-- **Invertible systems are isomorphic mod 0 exactly when their `ℤ`-actions are.** For additive
actions of `ℤ` whose parameters `1 +ᵥ ·` and `-1 +ᵥ ·` are quasi-measure-preserving and whose
generators `1 +ᵥ ·` are measurable, the actions are isomorphic mod 0 exactly when the single
systems `1 +ᵥ ·` are isomorphic mod 0 through conull invariant sets. -/
theorem isIsomorphicModNullVAdd_int_iff (hXm : Measurable ((1 : ℤ) +ᵥ · : X → X))
    (hX : QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : X → X) μ μ)
    (hX' : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : X → X) μ μ)
    (hYm : Measurable ((1 : ℤ) +ᵥ · : Y → Y))
    (hY : QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : Y → Y) ν ν)
    (hY' : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphicModNullVAdd ℤ μ ν ↔
      IsIsomorphicModNull ((1 : ℤ) +ᵥ · : X → X) μ ((1 : ℤ) +ᵥ · : Y → Y) ν := by
  rw [isIsomorphicModNullVAdd_iff]
  constructor
  · rintro ⟨f, g, h⟩
    refine (isIsomorphicModNull_iff_exists_ae hXm hX hYm hY).2 ⟨h.toMod0MeasureIso, ?_⟩
    simpa only [IsIsomorphismModNullVAdd.toMod0MeasureIso_toFun] using
      ((isFactorMapVAdd_int_iff hX hX').1 h.isFactorMapVAdd).comp_ae_eq
  · intro h
    obtain ⟨e⟩ := isIsomorphicModNull_iff_nonempty.1 h
    exact ⟨e.toFun, e.invFun, (isIsomorphismModNullVAdd_int_iff hX hX' hY hY').2
      ⟨e.isFactorMap, e.isFactorMap_invFun, e.invFun_comp_toFun_ae_eq,
        e.toFun_comp_invFun_ae_eq⟩⟩

end Int

end TauCeti
