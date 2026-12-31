/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Smooth characters of the additive group of a local field

The additive group of a nonarchimedean local field `F` is the union of the closed balls around `0`,
which are compact open subgroups. A smooth character of `F`, that is, one with open kernel, has a
kernel of finite index in every ball. So its values have finite order, and a smooth character with
values in `ℂˣ` is a continuous character with values in the unit circle.

## Main results

* `ValuativeRel.iSup_toSubgroup_leAddSubgroup_eq_top`: a ring with a valuative relation is the
  union of its closed balls.
* `TauCeti.IsSmoothCharacter.exists_pow_eq_one_of_localField`: the values of a smooth character of
  `F` have finite order.
* `TauCeti.IsSmoothCharacter.exists_continuous_compAddChar_eq`: a smooth character of `F` with
  values in `ℂˣ` comes from a continuous character with values in the unit circle.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer (2006), §1.6.
-/

public section

open TauCeti ValuativeRel

/-- A ring with a valuative relation is the union of the closed balls around `0`. -/
theorem ValuativeRel.iSup_toSubgroup_leAddSubgroup_eq_top (R : Type*) [CommRing R]
    [ValuativeRel R] : ⨆ γ, AddSubgroup.toSubgroup ((valuation R).leAddSubgroup γ) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun x ↦
    Subgroup.mem_iSup_of_mem (valuation R x.toAdd) (show valuation R x.toAdd ≤ _ from le_rfl)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace TauCeti

/-- The values of a smooth character of the additive group of a nonarchimedean local field have
finite order. -/
theorem IsSmoothCharacter.exists_pow_eq_one_of_localField {A : Type*} [Monoid A]
    {χ : Multiplicative F →* Aˣ} (hχ : IsSmoothCharacter χ) (x : Multiplicative F) :
    ∃ j ≠ 0, χ x ^ j = 1 := by
  obtain ⟨j, hj, -, h⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact (isSmoothCharacter_iff.1 hχ)
      (isCompact_leAddSubgroup F (valuation F x.toAdd)))
    (show x ∈ AddSubgroup.toSubgroup ((valuation F).leAddSubgroup (valuation F x.toAdd)) from
      (le_rfl : valuation F x.toAdd ≤ _))
  exact ⟨j, hj.ne', by simpa using h.1⟩

/-- **A smooth character of the additive group of a nonarchimedean local field with values in `ℂˣ`
is unitary and continuous**: it comes from a continuous character with values in the unit circle. -/
theorem IsSmoothCharacter.exists_continuous_compAddChar_eq {χ : Multiplicative F →* ℂˣ}
    (hχ : IsSmoothCharacter χ) :
    ∃ ψ : AddChar F Circle, Continuous ψ ∧ (Circle.toUnits.compAddChar ψ).toMonoidHom = χ := by
  have hlift (x : Multiplicative F) : ∃ z : Circle, (z : ℂ) = χ x := by
    obtain ⟨j, hj, h⟩ := hχ.exists_pow_eq_one_of_localField x
    exact ⟨⟨χ x, mem_sphere_zero_iff_norm.2 <|
      Complex.norm_eq_one_of_pow_eq_one (by simpa using congrArg Units.val h) hj⟩, rfl⟩
  choose f hf using hlift
  let φ : Multiplicative F →* Circle :=
    { toFun := f
      map_one' := Circle.ext (by simp [hf])
      map_mul' x y := Circle.ext (by simp [hf]) }
  refine ⟨AddChar.toMonoidHomEquiv.symm φ, ?_, by ext; simp [φ, hf]⟩
  have h := ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).comp Units.val).continuous
  exact continuous_induced_rng.2 (h.congr fun x ↦ (hf x).symm)

end TauCeti
