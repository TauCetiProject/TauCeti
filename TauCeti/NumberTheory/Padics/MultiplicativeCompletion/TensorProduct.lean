/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Finite

/-!
# The algebraic tensor map to the multiplicative p-adic completion

The canonical map from `Lˣ` to `A(L) = lim_m Lˣ/(Lˣ)^(p^m)` extends uniquely by
`ℤ_p`-linearity to `ℤ_p ⊗[ℤ] Additive Lˣ`. On a pure tensor `a ⊗ u` its coordinate
at level `m` is the power class of `u ^ a.appr m`.

If the subgroup of `p`-th powers has finite index in `Lˣ`, the extended map is
surjective: the classes of units span the completion over `ℤ_p`. In particular this
applies to every nonarchimedean local field in which `p` is nonzero, including when
the residue characteristic differs from `p`.

Surjectivity concerns this algebraic tensor map; it does not identify its source
with the completion or assert injectivity. The distinction matters when expressing
local Kummer cohomology in terms of multiplicative groups.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5, (10.8).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (L : Type*)

section CommMonoid

variable [CommMonoid L]

/-- The canonical `ℤ_p`-linear map from the algebraic tensor product of `Lˣ` with
`ℤ_p` to its multiplicative `p`-adic completion. -/
def padicCompletionUnitsOfTensorProduct :
    ℤ_[p] ⊗[ℤ] Additive Lˣ →ₗ[ℤ_[p]] Additive ↑(padicCompletionUnits p L) :=
  ((padicCompletionUnitsOf p L).toAdditive.toIntLinearMap).liftBaseChange ℤ_[p]

/-- A pure tensor maps to the corresponding scalar multiple of the class of its unit. -/
@[simp]
theorem padicCompletionUnitsOfTensorProduct_tmul (a : ℤ_[p]) (u : Additive Lˣ) :
    padicCompletionUnitsOfTensorProduct p L (a ⊗ₜ u) =
      a • Additive.ofMul (padicCompletionUnitsOf p L u.toMul) :=
  (rfl)

/-- The tensor comparison is computed by truncated exponentiation at every level. -/
theorem padicCompletionUnitsOfTensorProduct_tmul_apply
    (a : ℤ_[p]) (u : Additive Lˣ) (m : ℕ) :
    (padicCompletionUnitsOfTensorProduct p L (a ⊗ₜ u)).toMul.val m =
      QuotientGroup.mk' (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range (u.toMul ^ a.appr m) := by
  simp [padicCompletionUnits_smul_apply]

end CommMonoid

section Field

variable [Field L]

/-- If `p`-th powers have finite index, the algebraic tensor map onto the
multiplicative `p`-adic completion is surjective. -/
theorem padicCompletionUnitsOfTensorProduct_surjective_of_finiteIndex
    [(powMonoidHom p : Lˣ →* Lˣ).range.FiniteIndex] :
    Function.Surjective (padicCompletionUnitsOfTensorProduct p L) := by
  rw [← LinearMap.range_eq_top, padicCompletionUnitsOfTensorProduct,
    LinearMap.range_liftBaseChange, LinearMap.coe_range,
    AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive,
    ← Function.comp_assoc, Additive.toMul.surjective.range_comp]
  simpa only [Function.comp_def] using
    span_range_padicCompletionUnitsOf_eq_top p L

/-- For a nonarchimedean local field in which `p` is nonzero, the canonical
algebraic tensor map to the multiplicative `p`-adic completion is surjective. -/
theorem padicCompletionUnitsOfTensorProduct_surjective
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hpL : (p : L) ≠ 0) :
    Function.Surjective (padicCompletionUnitsOfTensorProduct p L) := by
  have := finiteIndex_range_powMonoidHom hpL
  exact padicCompletionUnitsOfTensorProduct_surjective_of_finiteIndex p L

end Field

end TauCeti
