/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Vector functionals on the GNS Hilbert space

Let `τ` be a positive functional on a possibly nonunital C⋆-algebra `A`, and let
`Ω = τ.gnsNonUnitalVector` be the canonical cyclic vector of its GNS representation `π`. Every
bounded operator `T` on the GNS Hilbert space `τ.GNS` defines a continuous linear functional
`PositiveContinuousLinearMap.gnsVectorFunctional τ T`, sending `a` to `⟪Ω, T (π(a) Ω)⟫`. On a unital
algebra `Ω` is the class of the unit, by
`PositiveContinuousLinearMap.gnsNonUnitalVector_eq_gnsVector`.

When `T` lies in the commutant of `π(A)`, the star pairing of `τ.gnsVectorFunctional T` is the
matrix coefficient `⟪[a], T [b]⟫` (`PositiveContinuousLinearMap.gnsVectorFunctional_star_mul`). If
in addition `T` is positive, this functional is positive and bundles as
`PositiveContinuousLinearMap.gnsVectorPositiveFunctional`, dominated by `‖T‖ • τ`
(`PositiveContinuousLinearMap.gnsVectorFunctional_le_opNorm_mul`). Moreover, `gnsVectorFunctional`
is injective on the GNS commutant (`PositiveContinuousLinearMap.injOn_gnsVectorFunctional`).

## Main definitions

* `PositiveContinuousLinearMap.gnsVectorFunctional`: the continuous linear functional
  `a ↦ ⟪Ω, T (π(a) Ω)⟫` associated to an operator `T` on `τ.GNS`.
* `PositiveContinuousLinearMap.gnsVectorPositiveFunctional`: the bundled positive continuous linear
  functional `A →P[ℂ] ℂ` for a positive operator `T` in the GNS commutant.

## Main statements

* `PositiveContinuousLinearMap.gnsVectorFunctional_nonneg`: positive commutant operators induce
  positive functionals.
* `PositiveContinuousLinearMap.opNorm_gnsVectorPositiveFunctional`: operator norm of
  `gnsVectorPositiveFunctional`.
* `PositiveContinuousLinearMap.gnsVectorFunctional_le` and
  `PositiveContinuousLinearMap.gnsVectorFunctional_le_opNorm_mul`: domination bounds for commutant
  operators.
* `PositiveContinuousLinearMap.eq_of_gnsVectorFunctional_eq` and
  `PositiveContinuousLinearMap.injOn_gnsVectorFunctional`: `gnsVectorFunctional` is injective on the
  GNS commutant.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The continuous linear functional `a ↦ ⟪Ω, T (π(a) Ω)⟫` associated to a bounded operator `T` on
the GNS space `τ.GNS`, where `Ω` is the canonical cyclic vector. -/
def gnsVectorFunctional (τ : A →P[ℂ] ℂ) (T : τ.GNS →L[ℂ] τ.GNS) : A →L[ℂ] ℂ :=
  ((innerSL ℂ τ.gnsNonUnitalVector).comp T).comp τ.toGNS

/-- The vector functional of `T` evaluates as `⟪Ω, T (π(a) Ω)⟫`. -/
@[simp]
theorem gnsVectorFunctional_apply (τ : A →P[ℂ] ℂ) (T : τ.GNS →L[ℂ] τ.GNS) (a : A) :
    τ.gnsVectorFunctional T a =
      ⟪τ.gnsNonUnitalVector, T (τ.gnsNonUnitalStarAlgHom a τ.gnsNonUnitalVector)⟫_ℂ := by
  simp [gnsVectorFunctional]

/-- The vector functional of the identity operator is `τ`. -/
-- Not a simp lemma: `gnsVectorFunctional_apply` already simplifies `τ.gnsVectorFunctional 1 a`.
theorem gnsVectorFunctional_one (τ : A →P[ℂ] ℂ) (a : A) :
    τ.gnsVectorFunctional 1 a = τ a := by simp

/-- The vector functional of the zero operator is `0`. -/
@[simp] theorem gnsVectorFunctional_zero (τ : A →P[ℂ] ℂ) :
    τ.gnsVectorFunctional 0 = 0 := by ext a; simp

/-- The vector functional is additive in the operator. -/
@[simp] theorem gnsVectorFunctional_add (τ : A →P[ℂ] ℂ) (S T : τ.GNS →L[ℂ] τ.GNS) :
    τ.gnsVectorFunctional (S + T) = τ.gnsVectorFunctional S + τ.gnsVectorFunctional T := by
  ext a; simp [inner_add_right]

/-- The vector functional negates with the operator. -/
@[simp] theorem gnsVectorFunctional_neg (τ : A →P[ℂ] ℂ) (T : τ.GNS →L[ℂ] τ.GNS) :
    τ.gnsVectorFunctional (-T) = -τ.gnsVectorFunctional T := by ext a; simp [inner_neg_right]

/-- The vector functional is subtractive in the operator. -/
@[simp] theorem gnsVectorFunctional_sub (τ : A →P[ℂ] ℂ) (S T : τ.GNS →L[ℂ] τ.GNS) :
    τ.gnsVectorFunctional (S - T) = τ.gnsVectorFunctional S - τ.gnsVectorFunctional T := by
  ext a; simp [inner_sub_right]

/-- The vector functional is linear in scalar multiples of the operator. -/
@[simp] theorem gnsVectorFunctional_smul (τ : A →P[ℂ] ℂ) (c : ℂ) (T : τ.GNS →L[ℂ] τ.GNS) :
    τ.gnsVectorFunctional (c • T) = c • τ.gnsVectorFunctional T := by ext a; simp [inner_smul_right]

/-- For an operator `T` in the GNS commutant, the star pairing of `τ.gnsVectorFunctional T` is
the matrix coefficient `⟪[a], T [b]⟫`. -/
theorem gnsVectorFunctional_star_mul (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (a b : A) :
    τ.gnsVectorFunctional T (star a * b) = ⟪τ.toGNS a, T (τ.toGNS b)⟫_ℂ := by
  have hcomm := hT _ ⟨star a, rfl⟩
  calc τ.gnsVectorFunctional T (star a * b)
      = ⟪τ.gnsNonUnitalVector, (T * τ.gnsNonUnitalStarAlgHom (star a))
          (τ.gnsNonUnitalStarAlgHom b τ.gnsNonUnitalVector)⟫_ℂ := by
        simp [mul_apply_eq_comp]
    _ = ⟪τ.gnsNonUnitalVector, τ.gnsNonUnitalStarAlgHom (star a)
          (T (τ.gnsNonUnitalStarAlgHom b τ.gnsNonUnitalVector))⟫_ℂ := by
        rw [← hcomm, mul_apply_eq_comp]
    _ = ⟪τ.toGNS a, T (τ.toGNS b)⟫_ℂ := by
        rw [map_star, star_eq_adjoint, adjoint_inner_right]; simp

/-- A positive operator in the GNS commutant defines a nonnegative functional on nonnegative
elements of `A`. -/
theorem gnsVectorFunctional_nonneg (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive)
    {a : A} (ha : 0 ≤ a) : 0 ≤ τ.gnsVectorFunctional T a := by
  obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha
  rw [τ.gnsVectorFunctional_star_mul hT]
  exact hTpos.inner_nonneg_right (τ.toGNS x)

/-- The positive continuous linear functional `a ↦ ⟪Ω, T (π(a) Ω)⟫` associated to a positive
operator `T` in the GNS commutant of `τ`. -/
def gnsVectorPositiveFunctional (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    A →P[ℂ] ℂ :=
  .mk₀ (τ.gnsVectorFunctional T) fun _ ha => τ.gnsVectorFunctional_nonneg hT hTpos ha

/-- The continuous linear map underlying `τ.gnsVectorPositiveFunctional hT hTpos` is
`τ.gnsVectorFunctional T`. -/
@[simp]
theorem toContinuousLinearMap_gnsVectorPositiveFunctional (τ : A →P[ℂ] ℂ)
    {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    ((τ.gnsVectorPositiveFunctional hT hTpos : A →P[ℂ] ℂ) : A →L[ℂ] ℂ) =
      τ.gnsVectorFunctional T :=
  (rfl)

/-- The functional `τ.gnsVectorPositiveFunctional hT hTpos` has the same values as
`τ.gnsVectorFunctional T`. -/
@[simp]
theorem gnsVectorPositiveFunctional_apply (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive)
    (a : A) :
    τ.gnsVectorPositiveFunctional hT hTpos a = τ.gnsVectorFunctional T a :=
  (rfl)

/-- The operator norm of `τ.gnsVectorPositiveFunctional hT hTpos` is `(⟪Ω, T Ω⟫).re`. -/
theorem opNorm_gnsVectorPositiveFunctional (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    ‖(τ.gnsVectorPositiveFunctional hT hTpos : A →L[ℂ] ℂ)‖ =
      (⟪τ.gnsNonUnitalVector, T τ.gnsNonUnitalVector⟫_ℂ).re := by
  -- Both sides are the limit of the values of the functional along an approximate unit.
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hlim := (((innerSL ℂ τ.gnsNonUnitalVector).comp T).continuous.tendsto _).comp
    (τ.tendsto_toGNS_gnsNonUnitalVector hl.eventually_norm hl.tendsto_mul_right)
  exact congrArg Complex.re
    (tendsto_nhds_unique ((τ.gnsVectorPositiveFunctional hT hTpos).tendsto_nhds_opNorm hl) hlim)

/-- If `T` lies in the GNS commutant and `C • 1 - T` is positive, then the vector functional of `T`
is dominated by `C • τ`. -/
theorem gnsVectorFunctional_le (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) {C : ℝ}
    (hTC : ((C : ℂ) • (1 : τ.GNS →L[ℂ] τ.GNS) - T).IsPositive) {a : A} (ha : 0 ≤ a) :
    τ.gnsVectorFunctional T a ≤ (C : ℂ) * τ a := by
  have hmem : (C : ℂ) • (1 : τ.GNS →L[ℂ] τ.GNS) - T ∈
      Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom) := by
    rw [sub_eq_add_neg]
    exact Set.add_mem_centralizer (Set.smul_mem_centralizer _ Set.one_mem_centralizer)
      (Set.neg_mem_centralizer hT)
  have h := τ.gnsVectorFunctional_nonneg hmem hTC ha
  simp only [gnsVectorFunctional_sub, gnsVectorFunctional_smul, sub_apply, smul_apply,
    gnsVectorFunctional_one, smul_eq_mul, sub_nonneg] at h
  exact h

/-- For a self-adjoint operator `T` in the GNS commutant, its vector functional is dominated by
`‖T‖ • τ`. -/
theorem gnsVectorFunctional_le_opNorm_mul (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hTsa : IsSelfAdjoint T)
    {a : A} (ha : 0 ≤ a) : τ.gnsVectorFunctional T a ≤ (‖T‖ : ℂ) * τ a := by
  refine τ.gnsVectorFunctional_le hT ?_ ha
  rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← ContinuousLinearMap.le_def]
  exact IsSelfAdjoint.le_algebraMap_norm_self T hTsa

/-- **Injectivity of `gnsVectorFunctional` on the GNS commutant:** two operators in the GNS
commutant with the same vector functional are equal. -/
theorem eq_of_gnsVectorFunctional_eq (τ : A →P[ℂ] ℂ) {S T : τ.GNS →L[ℂ] τ.GNS}
    (hS : S ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom))
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom))
    (hST : τ.gnsVectorFunctional S = τ.gnsVectorFunctional T) : S = T :=
  τ.eq_of_inner_toGNS_eq fun a b => by
    rw [← τ.gnsVectorFunctional_star_mul hS, ← τ.gnsVectorFunctional_star_mul hT, hST]

/-- `gnsVectorFunctional` is injective on the GNS commutant. -/
theorem injOn_gnsVectorFunctional (τ : A →P[ℂ] ℂ) :
    Set.InjOn τ.gnsVectorFunctional (Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) :=
  fun _ hS _ hT hST => τ.eq_of_gnsVectorFunctional_eq hS hT hST

/-- An operator in the GNS commutant whose vector functional vanishes is zero. -/
theorem eq_zero_of_gnsVectorFunctional_eq_zero (τ : A →P[ℂ] ℂ) {T : τ.GNS →L[ℂ] τ.GNS}
    (hT : T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom))
    (hvan : τ.gnsVectorFunctional T = 0) : T = 0 :=
  τ.eq_of_gnsVectorFunctional_eq hT Set.zero_mem_centralizer (by simpa using hvan)

end PositiveContinuousLinearMap
