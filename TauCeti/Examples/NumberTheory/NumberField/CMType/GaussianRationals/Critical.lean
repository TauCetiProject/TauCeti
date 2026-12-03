/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Critical

/-!
# Critical infinity types of `ℚ(i)`

This file checks the API of critical algebraic infinity types
(`TauCeti.GlobalNumberFields.AlgebraicInfinityType.IsCriticalFor`) on `ℚ(i)`, with its embeddings
`φ : i ↦ I` and `star φ : i ↦ -I` and the CM type `Φ = {φ}` of
`TauCeti.GaussianRationalsCMType`.

* The type `μ` with `μ(φ) = -2` and `μ(star φ) = 1` is critical for `Φ`, with derivative index
  `a = 1` and dual index `β = 1` (`criticalTwo_isCriticalFor`, `derivIndex_criticalTwo`,
  `dualIndex_criticalTwo`).
* A type vanishing at `φ` is not critical for `Φ`: criticality for `Φ` asks for `a ≥ 0`, that is
  `μ(φ) ≤ -1` (`not_isCriticalFor_of_apply_φ_eq_zero`).
* The constant type `-1`, of weight `-2`, is not critical: its negative support contains both
  embeddings (`not_isCritical_const_neg_one`).
* For a Hecke character with `χ((λ)) = λ ^ (-4)`, the ideal exponent is `-4` at `φ` and `0` at
  `star φ`; it is critical with CM type `Φ`, value index `α = 4` and dual index `β = 0`
  (`criticalCMType_idealFour`, `valueIndex_idealFour`, `dualIndex_idealFour`). Its negative, the
  idelic exponent `4` at `φ`, has empty negative support and is not critical
  (`not_isCritical_neg_idealFour`).

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, §1.1, Definition 1.2.
-/

public section

open TauCeti.GlobalNumberFields AlgebraicInfinityType

namespace TauCeti.GaussianRationalsCMType

theorem mem_Φ_iff {ψ : K →+* ℂ} : ψ ∈ Φ ↔ ψ = φ := by
  rw [← SetLike.mem_coe, coe_Φ, Set.mem_singleton_iff]

open Classical in
/-- The algebraic infinity type of `ℚ(i)` with exponent `-2` at `φ : i ↦ I` and `1` at
`star φ : i ↦ -I`. -/
noncomputable def criticalTwo : AlgebraicInfinityType K :=
  fun σ ↦ if σ = φ then -2 else 1

@[simp]
theorem criticalTwo_φ : criticalTwo φ = -2 := by
  simp [criticalTwo]

@[simp]
theorem criticalTwo_star_φ : criticalTwo (star φ) = 1 := by
  simp [criticalTwo, star_φ_ne_self]

/-- **The Check `μ = (-2, 1)` is critical for `{i ↦ I}`.** -/
theorem criticalTwo_isCriticalFor : criticalTwo.IsCriticalFor Φ := by
  refine isCriticalFor_def.2 fun σ ↦ ?_
  rcases eq_or_eq_star σ with rfl | rfl <;> simp [mem_Φ_iff]

/-- **The Check `a = 1`** for `μ = (-2, 1)`. -/
theorem derivIndex_criticalTwo : criticalTwo.derivIndex Φ = fun _ ↦ 1 := by
  funext σ
  rw [derivIndex_def, valueIndex_def, mem_Φ_iff.1 σ.property, criticalTwo_φ]
  rfl

/-- **The Check `β = 1`** for `μ = (-2, 1)`. -/
theorem dualIndex_criticalTwo : criticalTwo.dualIndex Φ = fun _ ↦ 1 := by
  funext σ
  have hσ : (σ : K →+* ℂ) = star φ :=
    (eq_or_eq_star σ).resolve_left fun h ↦ CMType.mem_star.1 σ.property (h ▸ mem_Φ_iff.2 rfl)
  rw [dualIndex_def, hσ, criticalTwo_star_φ]
  rfl

/-- A type vanishing at `φ` is not critical for `{i ↦ I}`: criticality needs `μ(φ) ≤ -1`. -/
theorem not_isCriticalFor_of_apply_φ_eq_zero {μ : AlgebraicInfinityType K} (h : μ φ = 0) :
    ¬μ.IsCriticalFor Φ := fun hμ ↦ by
  have := hμ.apply_neg (mem_Φ_iff.2 rfl)
  omega

/-- **The constant type `-1` is not critical**, although it is negative on `{i ↦ I}`: its
negative support is both embeddings, not a CM type. -/
theorem not_isCritical_const_neg_one : ¬IsCritical (fun _ ↦ -1 : AlgebraicInfinityType K) :=
  not_isCritical_of_apply_star_eq (μ := fun _ ↦ -1) φ rfl

open Classical in
/-- The ideal exponent of a Hecke character of `ℚ(i)` with `χ((λ)) = λ ^ (-4)`: `-4` at `φ` and
`0` at `star φ`. -/
noncomputable def idealFour : AlgebraicInfinityType K :=
  fun σ ↦ if σ = φ then -4 else 0

@[simp]
theorem idealFour_φ : idealFour φ = -4 := by
  simp [idealFour]

@[simp]
theorem idealFour_star_φ : idealFour (star φ) = 0 := by
  simp [idealFour, star_φ_ne_self]

theorem idealFour_isCriticalFor : idealFour.IsCriticalFor Φ := by
  refine isCriticalFor_def.2 fun σ ↦ ?_
  rcases eq_or_eq_star σ with rfl | rfl <;> simp [mem_Φ_iff]

/-- The CM type of the ideal exponent `(-4, 0)` is `{i ↦ I}`. -/
theorem criticalCMType_idealFour :
    idealFour.criticalCMType idealFour_isCriticalFor.isCritical = Φ :=
  ((isCriticalFor_iff_eq_criticalCMType _).1 idealFour_isCriticalFor).symm

/-- The value index of the ideal exponent `(-4, 0)` is `α = 4`. -/
theorem valueIndex_idealFour : idealFour.valueIndex Φ = fun _ ↦ 4 := by
  funext σ
  rw [valueIndex_def, mem_Φ_iff.1 σ.property, idealFour_φ]
  rfl

/-- The dual index of the ideal exponent `(-4, 0)` is `β = 0`. -/
theorem dualIndex_idealFour : idealFour.dualIndex Φ = fun _ ↦ 0 := by
  funext σ
  have hσ : (σ : K →+* ℂ) = star φ :=
    (eq_or_eq_star σ).resolve_left fun h ↦ CMType.mem_star.1 σ.property (h ▸ mem_Φ_iff.2 rfl)
  rw [dualIndex_def, hσ, idealFour_star_φ]
  rfl

/-- **The idelic exponent `(4, 0)` is not critical**: reading the idelic exponent as the ideal
exponent would make the negative support empty and reject the critical character. -/
theorem not_isCritical_neg_idealFour : ¬(-idealFour).IsCritical := fun h ↦ by
  have := isCritical_iff.1 h φ
  simp only [Pi.neg_apply, idealFour_φ, idealFour_star_φ] at this
  omega

end TauCeti.GaussianRationalsCMType
