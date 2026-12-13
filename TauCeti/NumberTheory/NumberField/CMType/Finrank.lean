/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# Complex dimension of a space modelled on the coordinates of a CM type

Let `Ψ` be a CM type on a number field `K`, `n` an index type and `V` a complex vector space whose
real scalar action is the restriction of its complex one. A real-linear isomorphism
`Q : (Ψ → n → ℂ) ≃ₗ[ℝ] V`, for instance a period map, forces
`2 * Module.finrank ℂ V = Nat.card n * Module.finrank ℚ K`. Since `2 * Nat.card Ψ = [K : ℚ]`,
this is the count `dim_ℂ V = |n|·|Ψ|` for finite `n`; for infinite `n` both sides are `0` by the
conventions of `Module.finrank` and `Nat.card`.

## Main results

* `TauCeti.CMType.two_mul_finrank_complex_eq`: `2 * Module.finrank ℂ V = Nat.card n * [K : ℚ]`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Shimura/Uniformisation/AdelicFrames`
  (`New.Variety.IsPeriodMap.finrank_eq_abelianDim`).
-/

public section

namespace TauCeti.CMType

/-- For a CM type `Ψ` on a number field `K` and a complex vector space `V` whose real scalar
action is the restriction of its complex one, a real-linear isomorphism
`Q : (Ψ → n → ℂ) ≃ₗ[ℝ] V` (for instance a period map) gives
`2 * Module.finrank ℂ V = Nat.card n * Module.finrank ℚ K`, that is `2 · dim_ℂ V = |n|·[K : ℚ]`;
for infinite `n` both sides are `0`. -/
theorem two_mul_finrank_complex_eq {K : Type*} [Field K] [NumberField K] (Ψ : CMType K)
    {n V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    (Q : (Ψ → n → ℂ) ≃ₗ[ℝ] V) :
    2 * Module.finrank ℂ V = Nat.card n * Module.finrank ℚ K := by
  rw [← ((LinearEquiv.curry ℝ ℂ Ψ n).trans Q).finrank_complex_eq]
  simp only [Module.finrank_fun_eq_nat_card, ← Ψ.two_mul_card_eq_finrank, Nat.card_prod]
  ring

end TauCeti.CMType
