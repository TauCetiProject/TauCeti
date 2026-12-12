/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.Curves.LinearSystem

/-!
# The canonical linear system in genus two

The projective sections of the canonical bundle classify the degree-two
effective Cartier divisors of its class.
-/

public section

open AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

/-- The canonical pencil of a genus-two curve, as projective sections of the sheaf of
differentials, classifies the degree-two effective divisors in the canonical class. -/
noncomputable def canonicalPencilEquivEffectiveCartier (hgenus : X.genus k = 2) :
    ℙ k Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤) ≃
      {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf =
          (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))⁻¹) ∧
          I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) 2} := by
  letI := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  apply
    (InvertibleSheaf.relativeDifferentials k X).projectiveSectionsEquivEffectiveCartierOfDegree k
  rw [eulerDegree_relativeDifferentials_of_smooth (k := k) (X := X), hgenus]
  norm_num

/-- The canonical divisor associated to a nonzero differential is its zero ideal. -/
@[simp]
theorem canonicalPencilEquivEffectiveCartier_mk (hgenus : X.genus k = 2)
    (s : Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤)) (hs : s ≠ 0) :
    (canonicalPencilEquivEffectiveCartier k hgenus (Projectivization.mk k s hs)).val =
      (InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf s := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  unfold canonicalPencilEquivEffectiveCartier
  apply InvertibleSheaf.projectiveSectionsEquivEffectiveCartierOfDegree_mk

end TauCeti.AlgebraicGeometry
