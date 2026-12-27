/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.NumberField
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.NormalizedHeight
import TauCeti.FieldTheory.IntermediateField.Algebraic

/-!
# Normalized heights under a finite extension of the base field

Let `K` be a generalized global field, `K' / K` a finite extension, made a generalized global field
by extending the places of `K` (`Height.GeneralizedGlobalField.extend`), and `Ω` an algebraic
extension of `K'`. Then the normalized heights over `K'` and over `K` of a tuple `x` of elements of
`Ω` are related by

`h_{K'} (x) = [K' : K] h_K (x)`

(`Height.GeneralizedGlobalField.normalizedHeight_extend`), and likewise for points of projective
space over `Ω` (`Projectivization.normalizedHeight_extend`). Both sides are computed in a finite
extension `F` of `K'` containing the coordinates: extending the places of `K` to `K'` and then to
`F` gives the places of `F` extended from `K` (`Height.GeneralizedGlobalField.extend_trans`), and
`[F : K] = [F : K'] [K' : K]`.

For number fields the extended family is the number-field family
(`Height.GeneralizedGlobalField.extend_numberField`), so the formula holds for the number-field
families of `K` and `K'` themselves
(`Height.GeneralizedGlobalField.normalizedHeight_eq_finrank_mul_of_numberField`). Taking `K = ℚ`,
the absolute height `h_K / [K : ℚ]` of a point does not depend on the number field `K` over which it
is computed.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9, Remark 9.2.
-/

public section

open Module

namespace Height.GeneralizedGlobalField

variable {Ω : Type*} [Field Ω] {ι : Type*} [Finite ι]

section GeneralizedGlobalField

variable (K : Type*) [Field K] [GeneralizedGlobalField K] (K' : Type*) [Field K'] [Algebra K K']
  [FiniteDimensional K K'] [Algebra K Ω] [Algebra K' Ω] [IsScalarTower K K' Ω]
  [Algebra.IsAlgebraic K Ω]

/-- **Base change of the normalized height.** For a finite extension `K'` of a generalized global
field `K`, with the places extended from `K`, the normalized height over `K'` of a tuple of elements
of an algebraic extension `Ω` of `K'` is `[K' : K]` times its normalized height over `K`. -/
theorem normalizedHeight_extend (x : ι → Ω) :
    (letI := extend K K'
     haveI := Algebra.IsAlgebraic.tower_top (K := K) (A := Ω) K'
     normalizedHeight K' x) = finrank K K' * normalizedHeight K x := by
  let := extend K K'
  have := Algebra.IsAlgebraic.tower_top (K := K) (A := Ω) K'
  -- Descend `x` to a finite extension `F` of `K'` inside `Ω`.
  obtain ⟨F, _, y, rfl⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := K') x
    fun _ ↦ Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional K F := .trans K K' F
  -- Over `K`, compute in `F` through the `K`-embedding `F → Ω`.
  have hK := normalizedHeight_algHom_comp K F (F.val.restrictScalars K) y
  rw [AlgHom.coe_restrictScalars'] at hK
  -- The places of `F` extended from `K'` are those extended from `K`.
  have hF : extendAbsValues K' F = extendAbsValues K F := by
    simpa using congrArg (·.toAdmissibleAbsValues) (extend_trans (K := K) K' F)
  have h0 : (finrank K K' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [normalizedHeight_algHom_comp K' F F.val y, hK, hF, ← finrank_mul_finrank K K' F,
    Nat.cast_mul, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end GeneralizedGlobalField

section NumberField

variable (K : Type*) [Field K] [NumberField K] (K' : Type*) [Field K'] [NumberField K']
  [Algebra K K'] [Algebra K Ω] [Algebra K' Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K Ω]

/-- **Base change of the normalized height for number fields.** For a finite extension `K'` of a
number field `K`, each with its number-field family of places, the normalized height over `K'` of a
tuple of elements of an algebraic extension `Ω` of `K'` is `[K' : K]` times its normalized height
over `K`. For `K = ℚ` this says that the absolute height `h_{K'} / [K' : ℚ]` is the normalized
height over `ℚ`. -/
theorem normalizedHeight_eq_finrank_mul_of_numberField (x : ι → Ω) :
    (haveI := Algebra.IsAlgebraic.tower_top (K := K) (A := Ω) K'
     normalizedHeight K' x) = finrank K K' * normalizedHeight K x := by
  have := normalizedHeight_extend K K' x
  rwa [extend_numberField] at this

end NumberField

end Height.GeneralizedGlobalField

namespace Projectivization

open Height.GeneralizedGlobalField

variable (K : Type*) [Field K] [Height.GeneralizedGlobalField K] (K' : Type*) [Field K']
  [Algebra K K'] [FiniteDimensional K K'] {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra K' Ω]
  [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K Ω] {ι : Type*} [Finite ι]

/-- **Base change of the normalized height of projective points.** For a finite extension `K'` of a
generalized global field `K`, with the places extended from `K`, the normalized height over `K'` of
a point of projective space over an algebraic extension `Ω` of `K'` is `[K' : K]` times its
normalized height over `K`. -/
theorem normalizedHeight_extend (x : Projectivization Ω (ι → Ω)) :
    (letI := extend K K'
     haveI := Algebra.IsAlgebraic.tower_top (K := K) (A := Ω) K'
     normalizedHeight K' x) = finrank K K' * normalizedHeight K x := by
  rw [← x.mk_rep, normalizedHeight_mk, normalizedHeight_mk]
  exact Height.GeneralizedGlobalField.normalizedHeight_extend K K' _

end Projectivization

/-! ### Examples -/

section Examples

open Height.GeneralizedGlobalField

/-- Over every number field `K`, the point `[2 : 1]` has normalized height `log 2` over `ℚ` and
`[K : ℚ] log 2` over `K`. For `K = ℚ(i)` both sides of the base change formula are `2 log 2`. -/
example (K : Type*) [Field K] [NumberField K] :
    normalizedHeight ℚ ![(2 : K), 1] = Real.log 2 ∧
      normalizedHeight K ![(2 : K), 1] = finrank ℚ K * Real.log 2 := by
  have h : ![(2 : K), 1] = algebraMap ℚ K ∘ ((↑) : ℤ → ℚ) ∘ ![2, 1] := by
    ext i
    fin_cases i <;> simp
  have hsup : (⨆ i : Fin 2, |(![2, 1] : Fin 2 → ℤ) i|) = 2 :=
    le_antisymm (ciSup_le (by decide)) (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by decide))
  have hℚ : normalizedHeight ℚ ![(2 : K), 1] = Real.log 2 := by
    rw [h, normalizedHeight_algebraMap_comp, Rat.logHeight_eq_max_abs_of_gcd_eq_one (by decide),
      hsup]
    norm_num
  have hK := normalizedHeight_eq_finrank_mul_of_numberField ℚ K ![(2 : K), 1]
  exact ⟨hℚ, by rw [hK, hℚ]⟩

end Examples
