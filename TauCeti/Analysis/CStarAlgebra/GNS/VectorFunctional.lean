/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Vector functionals on the GNS Hilbert space

For a positive linear functional `f` on a unital C⋆-algebra `B`, every bounded operator `T` on the
GNS Hilbert space `f.GNS` defines a continuous linear functional
`PositiveLinearMap.gnsVectorFunctional f T`, sending `a` to `⟪Ω_f, T (π_f(a) Ω_f)⟫`.

When `T` lies in the commutant of `π_f(B)`, the star pairing of `f.gnsVectorFunctional T` is the
matrix coefficient `⟪[a]_f, T [b]_f⟫` (`PositiveLinearMap.gnsVectorFunctional_star_mul`). If in
addition `T` is positive, this functional is positive and bundles as
`PositiveLinearMap.gnsVectorPositiveFunctional`, dominated by `‖T‖ • f`
(`PositiveLinearMap.gnsVectorFunctional_le_opNorm_mul`). Moreover, `gnsVectorFunctional` is
injective on the GNS commutant (`PositiveLinearMap.injOn_gnsVectorFunctional`).

## Main definitions

* `PositiveLinearMap.gnsVectorFunctional`: the continuous linear functional
  `a ↦ ⟪Ω_f, T (π_f(a) Ω_f)⟫` associated to an operator `T` on `f.GNS`.
* `PositiveLinearMap.gnsVectorPositiveFunctional`: the bundled positive continuous linear
  functional `B →P[ℂ] ℂ` for a positive operator `T` in the GNS commutant.

## Main statements

* `PositiveLinearMap.gnsVectorFunctional_nonneg`: positive commutant operators induce positive
  functionals.
* `PositiveLinearMap.opNorm_gnsVectorPositiveFunctional`: operator norm of
  `gnsVectorPositiveFunctional`.
* `PositiveLinearMap.gnsVectorFunctional_le` and
  `PositiveLinearMap.gnsVectorFunctional_le_opNorm_mul`: domination bounds for commutant operators.
* `PositiveLinearMap.eq_of_gnsVectorFunctional_eq` and
  `PositiveLinearMap.injOn_gnsVectorFunctional`: `gnsVectorFunctional` is injective on the GNS
  commutant.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace PositiveLinearMap

section Unital

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The continuous linear functional `a ↦ ⟪Ω_f, T (π_f(a) Ω_f)⟫` on a unital C⋆-algebra associated
to a bounded operator `T` on the GNS space `f.GNS`. -/
def gnsVectorFunctional (f : B →ₚ[ℂ] ℂ) (T : f.GNS →L[ℂ] f.GNS) : B →L[ℂ] ℂ :=
  ((innerSL ℂ f.gnsVector).comp T).comp f.toGNS

/-- The vector functional of `T` evaluates as `⟪Ω_f, T (π_f(a) Ω_f)⟫`. -/
@[simp]
theorem gnsVectorFunctional_apply (f : B →ₚ[ℂ] ℂ) (T : f.GNS →L[ℂ] f.GNS) (a : B) :
    f.gnsVectorFunctional T a = ⟪f.gnsVector, T (f.gnsStarAlgHom a f.gnsVector)⟫_ℂ := by
  simp [gnsVectorFunctional, toGNS_apply]

/-- The vector functional of the identity operator is `f`. -/
-- Not a simp lemma: `gnsVectorFunctional_apply` already simplifies `f.gnsVectorFunctional 1 a`.
theorem gnsVectorFunctional_one (f : B →ₚ[ℂ] ℂ) (a : B) :
    f.gnsVectorFunctional 1 a = f a := by simp

/-- The vector functional of the zero operator is `0`. -/
@[simp] theorem gnsVectorFunctional_zero (f : B →ₚ[ℂ] ℂ) :
    f.gnsVectorFunctional 0 = 0 := by ext a; simp

/-- The vector functional is additive in the operator. -/
@[simp] theorem gnsVectorFunctional_add (f : B →ₚ[ℂ] ℂ) (S T : f.GNS →L[ℂ] f.GNS) :
    f.gnsVectorFunctional (S + T) = f.gnsVectorFunctional S + f.gnsVectorFunctional T := by
  ext a; simp [inner_add_right]

/-- The vector functional negates with the operator. -/
@[simp] theorem gnsVectorFunctional_neg (f : B →ₚ[ℂ] ℂ) (T : f.GNS →L[ℂ] f.GNS) :
    f.gnsVectorFunctional (-T) = -f.gnsVectorFunctional T := by ext a; simp [inner_neg_right]

/-- The vector functional is subtractive in the operator. -/
@[simp] theorem gnsVectorFunctional_sub (f : B →ₚ[ℂ] ℂ) (S T : f.GNS →L[ℂ] f.GNS) :
    f.gnsVectorFunctional (S - T) = f.gnsVectorFunctional S - f.gnsVectorFunctional T := by
  ext a; simp [inner_sub_right]

/-- The vector functional is linear in scalar multiples of the operator. -/
@[simp] theorem gnsVectorFunctional_smul (f : B →ₚ[ℂ] ℂ) (c : ℂ) (T : f.GNS →L[ℂ] f.GNS) :
    f.gnsVectorFunctional (c • T) = c • f.gnsVectorFunctional T := by ext a; simp [inner_smul_right]

/-- For an operator `T` in the GNS commutant, the star pairing of `f.gnsVectorFunctional T` is
the matrix coefficient `⟪[a]_f, T [b]_f⟫`. -/
theorem gnsVectorFunctional_star_mul (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (a b : B) :
    f.gnsVectorFunctional T (star a * b) = ⟪f.toGNS a, T (f.toGNS b)⟫_ℂ := by
  have hcomm := hT _ ⟨star a, rfl⟩
  calc f.gnsVectorFunctional T (star a * b)
      = ⟪f.gnsVector, (T * f.gnsNonUnitalStarAlgHom (star a))
          (f.gnsNonUnitalStarAlgHom b f.gnsVector)⟫_ℂ := by
        simp [map_mul, mul_apply_eq_comp]
    _ = ⟪f.gnsVector, f.gnsNonUnitalStarAlgHom (star a)
          (T (f.gnsNonUnitalStarAlgHom b f.gnsVector))⟫_ℂ := by
        rw [← hcomm, mul_apply_eq_comp]
    _ = ⟪f.toGNS a, T (f.toGNS b)⟫_ℂ := by
        rw [map_star, star_eq_adjoint, adjoint_inner_right]; simp [toGNS_apply]

/-- A positive operator in the GNS commutant defines a nonnegative functional on nonnegative
elements of `B`. -/
theorem gnsVectorFunctional_nonneg (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive)
    {a : B} (ha : 0 ≤ a) : 0 ≤ f.gnsVectorFunctional T a := by
  rw [StarOrderedRing.nonneg_iff] at ha
  refine AddSubmonoid.closure_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact add_nonneg hx hy) ha
  rintro _ ⟨x, rfl⟩; rw [gnsVectorFunctional_star_mul f hT x x]
  exact hTpos.inner_nonneg_right (f.toGNS x)

/-- The positive continuous linear functional `a ↦ ⟪Ω_f, T (π_f(a) Ω_f)⟫` on a unital
C⋆-algebra associated to a positive operator `T` in the GNS commutant of `f`. -/
def gnsVectorPositiveFunctional (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    B →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀ (f.gnsVectorFunctional T) fun _ ha =>
    gnsVectorFunctional_nonneg f hT hTpos ha

/-- The continuous linear map underlying `f.gnsVectorPositiveFunctional hT hTpos` is
`f.gnsVectorFunctional T`. -/
@[simp]
theorem toContinuousLinearMap_gnsVectorPositiveFunctional (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    ((f.gnsVectorPositiveFunctional hT hTpos : B →P[ℂ] ℂ) : B →L[ℂ] ℂ) =
      f.gnsVectorFunctional T :=
  (rfl)

/-- Evaluating `f.gnsVectorPositiveFunctional hT hTpos` at `a` gives
`⟪Ω_f, T (π_f(a) Ω_f)⟫`. -/
@[simp]
theorem gnsVectorPositiveFunctional_apply (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive)
    (a : B) :
    f.gnsVectorPositiveFunctional hT hTpos a = f.gnsVectorFunctional T a :=
  (rfl)

/-- The operator norm of `f.gnsVectorPositiveFunctional hT hTpos` is
`(⟪Ω_f, T Ω_f⟫).re`. -/
theorem opNorm_gnsVectorPositiveFunctional (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hTpos : T.IsPositive) :
    ‖(f.gnsVectorPositiveFunctional hT hTpos : B →L[ℂ] ℂ)‖ =
      (⟪f.gnsVector, T f.gnsVector⟫_ℂ).re := by
  have h1 := (f.gnsVectorPositiveFunctional hT hTpos).ofReal_opNorm_eq_map_one
  simp only [gnsVectorPositiveFunctional_apply, gnsVectorFunctional_apply, map_one,
    one_apply_eq_self] at h1
  simpa using congrArg Complex.re h1

/-- If `T` lies in the GNS commutant and `C • 1 - T` is positive, then the vector functional of `T`
is dominated by `C • f`. -/
theorem gnsVectorFunctional_le (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) {C : ℝ}
    (hTC : ((C : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) - T).IsPositive) {a : B} (ha : 0 ≤ a) :
    f.gnsVectorFunctional T a ≤ (C : ℂ) * f a := by
  have hmem : (C : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) - T ∈
      Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) := fun S hS => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hT S hS]
  have h := gnsVectorFunctional_nonneg f hmem hTC ha
  simp only [gnsVectorFunctional_sub, gnsVectorFunctional_smul, sub_apply, smul_apply,
    gnsVectorFunctional_one, smul_eq_mul, sub_nonneg] at h
  exact h

/-- For a self-adjoint operator `T` in the GNS commutant, its vector functional is dominated by
`‖T‖ • f`. -/
theorem gnsVectorFunctional_le_opNorm_mul (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hTsa : IsSelfAdjoint T)
    {a : B} (ha : 0 ≤ a) : f.gnsVectorFunctional T a ≤ (‖T‖ : ℂ) * f a := by
  refine gnsVectorFunctional_le f hT ?_ ha
  rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← ContinuousLinearMap.le_def]
  exact IsSelfAdjoint.le_algebraMap_norm_self T hTsa

/-- An operator in the GNS commutant whose vector functional vanishes kills the cyclic vector. -/
theorem apply_gnsVector_eq_zero_of_gnsVectorFunctional_eq_zero (f : B →ₚ[ℂ] ℂ)
    {T : f.GNS →L[ℂ] f.GNS} (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hvan : f.gnsVectorFunctional T = 0) : T f.gnsVector = 0 := by
  refine f.denseRange_toGNS.eq_zero_of_inner_right ℂ fun a => ?_
  calc ⟪f.toGNS a, T f.gnsVector⟫_ℂ
      = ⟪f.toGNS a, T (f.toGNS 1)⟫_ℂ := by rw [gnsVector_eq_toGNS_one]
    _ = f.gnsVectorFunctional T (star a * 1) := (gnsVectorFunctional_star_mul f hT a 1).symm
    _ = 0 := by simp [hvan]

/-- An operator in the GNS commutant whose vector functional vanishes is zero. -/
theorem eq_zero_of_gnsVectorFunctional_eq_zero (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hvan : f.gnsVectorFunctional T = 0) : T = 0 :=
  f.eq_zero_of_apply_gnsVector_eq_zero hT
    (f.apply_gnsVector_eq_zero_of_gnsVectorFunctional_eq_zero hT hvan)

/-- **Injectivity of `gnsVectorFunctional` on the GNS commutant:** two operators in the GNS
commutant with the same vector functional are equal. -/
theorem eq_of_gnsVectorFunctional_eq (f : B →ₚ[ℂ] ℂ) {S T : f.GNS →L[ℂ] f.GNS}
    (hS : S ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hST : f.gnsVectorFunctional S = f.gnsVectorFunctional T) : S = T := by
  have hsub : S - T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) := fun x hx => by
    rw [mul_sub, sub_mul, hS x hx, hT x hx]
  exact sub_eq_zero.mp (f.eq_zero_of_gnsVectorFunctional_eq_zero hsub (by simp [hST]))

/-- `gnsVectorFunctional` is injective on the GNS commutant. -/
theorem injOn_gnsVectorFunctional (f : B →ₚ[ℂ] ℂ) :
    Set.InjOn f.gnsVectorFunctional (Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) :=
  fun _ hS _ hT hST => f.eq_of_gnsVectorFunctional_eq hS hT hST

end Unital

end PositiveLinearMap
