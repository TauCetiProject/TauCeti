/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.AdicCompletion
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

/-- A family of integer-valued homomorphisms with finite support on each unit still has
finite support on the image of each algebraic tensor in the completion. -/
theorem finite_setOf_padicCompletionUnitsLiftInt_padicCompletionUnitsOfTensorProduct_ne_zero
    {ι : Type*} (v : ι → Additive Lˣ →+ ℤ) (hv : ∀ u, {i | v i u ≠ 0}.Finite)
    (z : ℤ_[p] ⊗[ℤ] Additive Lˣ) :
    {i | padicCompletionUnitsLiftInt p (v i)
      (padicCompletionUnitsOfTensorProduct p L z) ≠ 0}.Finite := by
  induction z with
  | tmul a u =>
    refine (hv u).subset fun q hq ↦ ?_
    intro hzero
    exact hq (by simp [hzero])
  | add x y hx hy =>
    refine (hx.union hy).subset fun q hq ↦ ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hq ⊢
    contrapose! hq
    simp [hq.1, hq.2]

end CommMonoid

section Field

variable [Field L]

/-- If `p`-th powers have finite index, the algebraic tensor map onto the
multiplicative `p`-adic completion is surjective. -/
theorem padicCompletionUnitsOfTensorProduct_surjective_of_finiteIndex
    [(powMonoidHom p : Lˣ →* Lˣ).range.FiniteIndex] :
    Function.Surjective (padicCompletionUnitsOfTensorProduct p L) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← span_range_padicCompletionUnitsOf_eq_top p L, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  exact ⟨1 ⊗ₜ Additive.ofMul u, by simp⟩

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

namespace AddMonoidHom

open TauCeti

variable {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L]

/-- When `p` is invertible in the source ring, its entire algebraic tensor
image is killed by multiplicative p-adic completion. -/
@[simp]
theorem padicCompletionUnitsOfTensorProduct_lTensor_eq_zero_of_isUnit
    {R : Type*} [Ring R] (f : R →+ Additive Lˣ) (hp : IsUnit (p : R))
    (z : ℤ_[p] ⊗[ℤ] R) :
    padicCompletionUnitsOfTensorProduct p L (f.toIntLinearMap.lTensor ℤ_[p] z) = 0 := by
  induction z with
  | tmul a b => simp [f.padicCompletionUnitsOf_eq_zero_of_isUnit hp]
  | add x y hx hy => simp [hx, hy]

end AddMonoidHom
