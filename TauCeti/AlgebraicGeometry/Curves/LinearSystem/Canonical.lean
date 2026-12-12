/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.Curves.LinearSystem

/-!
# The canonical linear system

The projective sections of the canonical bundle of a smooth proper curve of positive genus
classify the effective Cartier divisors in its class of degree `2g - 2`.
-/

public section

open AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

/-- The projective sections of the sheaf of differentials on a curve of positive genus
classify the effective divisors in the canonical class of degree `2g - 2`. -/
noncomputable def canonicalLinearSystemEquivEffectiveCartier (hgenus : 0 < X.genus k) :
    ℙ k Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤) ≃
      {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf =
          (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))⁻¹) ∧
          I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) (2 * X.genus k - 2)} := by
  letI := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  apply
    (InvertibleSheaf.relativeDifferentials k X).projectiveSectionsEquivEffectiveCartierOfDegree k
  have hle : 2 ≤ 2 * X.genus k := by omega
  simp only [eulerDegree_relativeDifferentials_of_smooth, Nat.cast_sub hle, Nat.cast_mul,
    Nat.cast_ofNat]

/-- The canonical divisor associated to a nonzero differential is its zero ideal. -/
@[simp]
theorem canonicalLinearSystemEquivEffectiveCartier_mk (hgenus : 0 < X.genus k)
    (s : Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤)) (hs : s ≠ 0) :
    (canonicalLinearSystemEquivEffectiveCartier k hgenus (Projectivization.mk k s hs)).val =
      (InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf s := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  unfold canonicalLinearSystemEquivEffectiveCartier
  apply InvertibleSheaf.projectiveSectionsEquivEffectiveCartierOfDegree_mk

end TauCeti.AlgebraicGeometry
