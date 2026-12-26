/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.RealForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SquareRoot.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification.AdjointComp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Shift

/-!
# The square root of a self-adjoint operator on a real Hilbert space

Let `A` be a self-adjoint operator on a real Hilbert space. The square root of its positive part is
the real spectral restriction of `A` by `t ↦ √(max t 0)`, and its complexification is the square
root `LinearPMap.sqrtPosPart` of the complexification of `A`. For nonnegative `A` it is the unique
nonnegative self-adjoint operator `B` with `B†B = A`.

## Main definitions

* `LinearPMap.realSqrtPosPart`: the square root of the positive part of `A`.

## Main results

* `IsSelfAdjoint.complexifyL2_realSqrtPosPart`: the complexification of the real square root is the
  square root of the complexification.
* `IsSelfAdjoint.adjointComp_realSqrtPosPart` and
  `IsSelfAdjoint.realSqrtPosPart_eq_of_adjointComp_eq`: the real square root squares to `A` for
  nonnegative `A`, and is the only nonnegative self-adjoint operator that does.
* `IsSelfAdjoint.realSqrtPosPart_subScalar`: the square root of the positive part of `A - γ` as a
  real spectral restriction of `A`.
-/

public section

noncomputable section

open TauCeti
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H →ₗ.[ℝ] H}

/-- The square root `√(max t 0)(A)` of the positive part of a self-adjoint operator `A` on a real
Hilbert space, as a real spectral restriction. It is the real counterpart of
`LinearPMap.sqrtPosPart`. -/
def realSqrtPosPart (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) : H →ₗ.[ℝ] H :=
  A.realSpectralIntegral hA (fun t ↦ √(max t 0)) (by fun_prop)

/-- Unfolding `LinearPMap.realSqrtPosPart`. -/
theorem _root_.IsSelfAdjoint.realSqrtPosPart_def (hA : IsSelfAdjoint A) :
    A.realSqrtPosPart hA = A.realSpectralIntegral hA (fun t ↦ √(max t 0)) (by fun_prop) :=
  (rfl)

/-- **The complexification of the real square root** is the square root of the complexification. -/
@[simp]
theorem _root_.IsSelfAdjoint.complexifyL2_realSqrtPosPart (hA : IsSelfAdjoint A) :
    (A.realSqrtPosPart hA).complexifyL2 =
      A.complexifyL2.sqrtPosPart hA.complexifyL2_linearPMap := by
  rw [hA.realSqrtPosPart_def, hA.complexifyL2_realSpectralIntegral,
    IsSelfAdjoint.sqrtPosPart_eq_spectralIntegral_ofReal]

/-- The real square root of the positive part is self-adjoint. -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_realSqrtPosPart (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.realSqrtPosPart hA) :=
  hA.isSelfAdjoint_realSpectralIntegral _

/-- The real square root of the positive part is nonnegative. -/
theorem _root_.IsSelfAdjoint.inner_realSqrtPosPart_apply_self_nonneg (hA : IsSelfAdjoint A)
    (x : (A.realSqrtPosPart hA).domain) : 0 ≤ ⟪A.realSqrtPosPart hA x, (x : H)⟫_ℝ :=
  hA.inner_realSpectralIntegral_apply_self_nonneg _ (fun _ ↦ Real.sqrt_nonneg _) x

/-- **The real square root squares to `A`** when `A` is nonnegative, with equal domains. -/
@[simp]
theorem _root_.IsSelfAdjoint.adjointComp_realSqrtPosPart (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ ⟪A x, (x : H)⟫_ℝ) : (A.realSqrtPosPart hA).adjointComp = A := by
  apply complexifyL2_injective
  rw [complexifyL2_adjointComp, hA.complexifyL2_realSqrtPosPart]
  refine hA.complexifyL2_linearPMap.adjointComp_sqrtPosPart fun z ↦ ?_
  rw [re_inner_complexifyL2_self]
  simpa using add_nonneg
    (hpos (A.domain.complexifyL2Re ⟨z, A.complexifyL2_domain.le z.property⟩))
    (hpos (A.domain.complexifyL2Im ⟨z, A.complexifyL2_domain.le z.property⟩))

/-- **Uniqueness of the real square root**: a nonnegative self-adjoint operator `B` with `B†B = A`
is the real square root of `A`. -/
theorem _root_.IsSelfAdjoint.realSqrtPosPart_eq_of_adjointComp_eq {B : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hpos : ∀ x : B.domain, 0 ≤ ⟪B x, (x : H)⟫_ℝ)
    (h : B.adjointComp = A) : A.realSqrtPosPart hA = B := by
  apply complexifyL2_injective
  rw [hA.complexifyL2_realSqrtPosPart]
  refine hA.complexifyL2_linearPMap.sqrtPosPart_eq_of_adjointComp_eq hB.complexifyL2_linearPMap
    (fun z ↦ ?_) (by rw [← complexifyL2_adjointComp, h])
  rw [re_inner_complexifyL2_self]
  simpa using add_nonneg
    (hpos (B.domain.complexifyL2Re ⟨z, B.complexifyL2_domain.le z.property⟩))
    (hpos (B.domain.complexifyL2Im ⟨z, B.complexifyL2_domain.le z.property⟩))

/-- The square root of the positive part of `A - γ` is the real spectral restriction of `A` by
`t ↦ √(max (t - γ) 0)`. -/
theorem _root_.IsSelfAdjoint.realSqrtPosPart_subScalar (hA : IsSelfAdjoint A) (γ : ℝ) :
    (A.subScalar γ).realSqrtPosPart (hA.subScalar_ofReal γ) =
      A.realSpectralIntegral hA (fun t ↦ √(max (t - γ) 0)) (by fun_prop) := by
  rw [hA.eq_realSpectralIntegral_iff, IsSelfAdjoint.complexifyL2_realSqrtPosPart,
    IsSelfAdjoint.sqrtPosPart_eq_spectralIntegral_ofReal]
  have h := hA.complexifyL2_linearPMap.spectralIntegral_spectralPVM_subScalar γ
    (f := fun t ↦ (√(max t 0) : ℂ)) (by fun_prop)
  rw [← h, spectralPVM_congr _ (hA.complexifyL2_linearPMap.subScalar_ofReal γ)
    (A.complexifyL2_subScalar γ)]
  rfl

end LinearPMap
