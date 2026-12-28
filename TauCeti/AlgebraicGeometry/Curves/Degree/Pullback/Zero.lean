/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Finite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Pullback of degree-zero line bundles on proper curves

For a morphism of proper integral schemes of dimension at most one over a field,
`eulerDegree_pullback_eq_zero_iff` says that the pullback of a line bundle has degree zero
exactly when the original bundle has degree zero or the map is constant.
In particular, pullback preserves degree zero (`eulerDegree_pullback_eq_zero`).

The proof uses finiteness and dominance of nonconstant maps of curves to apply the
degree formula for finite morphisms. A constant map pulls every line bundle back to
the trivial bundle.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
    [RelativeDimensionLE 1 (Y ↘ Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

/-- A pullback has degree zero exactly when the original class has degree zero or
the morphism over `k` has singleton image. Both schemes are proper integral curves
over `k`, allowing singularities and dimension zero. -/
theorem eulerDegree_pullback_eq_zero_iff (a : LineBundleClass Y) :
    eulerDegree k (pullback f a) = 0 ↔ eulerDegree k a = 0 ∨ (Set.range f).Subsingleton := by
  have hX := (relativeDimensionLE_iff_of_field (d := 1) (X ↘ Spec (.of k))).mp inferInstance
  have hY := (relativeDimensionLE_iff_of_field (d := 1) (Y ↘ Spec (.of k))).mp inferInstance
  by_cases hr : (Set.range f).Nontrivial
  · have : Nontrivial Y := Set.nontrivial_of_nontrivial hr
    have := f.isDominant_of_nontrivial_range (by simpa using hY) hr
    have := f.isProper_of_isOver (Spec (.of k))
    have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    have : IsFinite f := f.isFinite_of_isDominant (by simpa using hX)
    have hn := (f.residueDegree_ne_zero_iff (genericPoint X)).mpr (f.finite_residueField _)
    rw [eulerDegree_pullback_of_isDominant k f,
      f.finrank_fieldRange_functionFieldMap_eq_residueDegree,
      mul_eq_zero_iff_left (Int.natCast_ne_zero.mpr hn), or_iff_left hr.not_subsingleton]
  · have h := Set.not_nontrivial_iff.mp hr
    rw [pullback_eq_one_of_constant f (f (genericPoint X))
      (fun x ↦ h (Set.mem_range_self x) (Set.mem_range_self _)), eulerDegree_one]
    exact iff_of_true rfl (.inr h)

/-- Pullback along any morphism over `k` of proper integral curves over `k`, constant or not,
preserves degree zero. -/
theorem eulerDegree_pullback_eq_zero (a : LineBundleClass Y) (ha : eulerDegree k a = 0) :
    eulerDegree k (pullback f a) = 0 :=
  (eulerDegree_pullback_eq_zero_iff k f a).mpr (.inl ha)

end TauCeti.AlgebraicGeometry.LineBundleClass
