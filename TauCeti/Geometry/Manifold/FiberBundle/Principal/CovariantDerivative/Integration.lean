/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative

/-!
# Integration by parts for the covariant exterior derivative on a principal bundle

Let `P → B` be a smooth principal `G`-bundle over a closed oriented manifold of dimension
`k + l + 1`, let `κ` be a bilinear form on the Lie algebra invariant under the adjoint action, and
let `A` be a connection form. For a tensorial `k`-form `η` and a tensorial `l`-form `η'`, that is,
forms on `B` with values in the adjoint bundle `ad P`,

`∫_B κ(d_A η ∧ η') = (-1) ^ (k + 1) ∫_B κ(η ∧ d_A η')`

(`TauCeti.PrincipalBundle.integralTopFormₗ_cast_adPairing_adCovariantExtDeriv`). This is Stokes'
theorem for the form `κ(η ∧ η')_B`, whose exterior derivative is given by the paired Leibniz rule
`TauCeti.PrincipalBundle.mextDerivₗ_adPairing`. For a section `η` and an `(n - 1)`-form `η'` it
reads `∫_B κ(d_A η ∧ η') = -∫_B κ(η ∧ d_A η')`. The form `κ` need be neither symmetric nor
nondegenerate, and no curvature condition is imposed on `A`.

The case of the trivial bundle, for forms with values in a fixed Lie algebra, is
`TauCeti.integralTopFormₗ_wedgeWith_gaugeCovariantExtDeriv`. The case of a one-form and a section
over a surface, written with the Atiyah–Bott form, is
`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv`.

## Main results

* `TauCeti.PrincipalBundle.integralTopFormₗ_cast_adPairing_adCovariantExtDeriv`: integration by
  parts for `d_A` on tensorial forms, in all degrees.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer
  (1993), §§11.5 and 11.13.
* D. S. Freed, *Classical Chern–Simons theory, part 1*, Adv. Math. 113 (1995), §1.
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG]

/-- **Integration by parts for the covariant exterior derivative on a principal bundle.** Over a
closed oriented base of dimension `k + l + 1`, for a bilinear form `κ` on the Lie algebra invariant
under the adjoint action, a connection form `A`, a tensorial `k`-form `η` and a tensorial `l`-form
`η'`, `∫_B κ(d_A η ∧ η') = (-1) ^ (k + 1) ∫_B κ(η ∧ d_A η')`, both integrands transported to degree
`k + l + 1`. -/
theorem integralTopFormₗ_cast_adPairing_adCovariantExtDeriv {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    {k l : ℕ} (o : Manifold.Orientation IB B (Fin (k + l + 1)))
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (η : adTensorialForms G P IB IG k) (η' : adTensorialForms G P IB IG l) :
    SmoothForm.integralTopFormₗ o
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q)
          (show k + 1 + l = k + l + 1 by omega)
          (adPairing κ hκ (adCovariantExtDeriv hβ hA η) η')) =
      (-1 : ℝ) ^ (k + 1) * SmoothForm.integralTopFormₗ o
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q)
          (show k + (l + 1) = k + l + 1 by omega)
          (adPairing κ hκ η (adCovariantExtDeriv hβ hA η'))) := by
  -- Stokes' theorem for `κ(η ∧ η')_B`, expanded by the paired Leibniz rule.
  have h := SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o (adPairing κ hκ η η')
  rw [mextDerivₗ_adPairing hβ hκ hA, map_add, map_smul, smul_eq_mul] at h
  rw [pow_succ]
  linear_combination h

end TauCeti.PrincipalBundle
