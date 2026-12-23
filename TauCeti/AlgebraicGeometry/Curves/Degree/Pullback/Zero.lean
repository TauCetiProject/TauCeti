/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Curves.Finite
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Pullback of degree-zero line bundles on proper curves

A nonconstant map of proper integral curves is finite and dominant, even when the target
is singular. Pullback multiplies degree by the degree of the function field extension.
A constant map pulls every line bundle back to the trivial bundle. This covers finite
normalizations and also permits zero-dimensional components.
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
the morphism has singleton image. This includes singular curves. -/
theorem eulerDegree_pullback_eq_zero_iff (a : LineBundleClass Y) :
    eulerDegree k (pullback f a) = 0 ↔ eulerDegree k a = 0 ∨ (Set.range f).Subsingleton := by
  have hX := (relativeDimensionLE_iff_of_field (d := 1) (X ↘ Spec (.of k))).mp inferInstance
  have hY := (relativeDimensionLE_iff_of_field (d := 1) (Y ↘ Spec (.of k))).mp inferInstance
  by_cases hr : (Set.range f).Nontrivial
  · have : Nontrivial Y := by
      obtain ⟨x, _, y, _, hxy⟩ := hr
      exact ⟨x, y, hxy⟩
    have := f.isDominant_of_nontrivial_range (by simpa using hY) hr
    have : IsProper (f ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
    have : IsProper f := .of_comp f (Y ↘ Spec (.of k))
    have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    have : IsFinite f := f.isFinite_of_isDominant (by simpa using hX)
    have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hX
    have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hY
    have hn := (f.residueDegree_ne_zero_iff (genericPoint X)).mpr (f.finite_residueField _)
    rw [eulerDegree_pullback_of_isDominant k f,
      f.finrank_fieldRange_functionFieldMap_eq_residueDegree,
      mul_eq_zero, or_iff_right (Int.natCast_ne_zero.mpr hn), or_iff_left (by
        exact fun h ↦ h.not_nontrivial hr)]
  · have h := Set.not_nontrivial_iff.mp hr
    rw [pullback_eq_one_of_constant f (f (genericPoint X))
      (fun x ↦ h (Set.mem_range_self x) (Set.mem_range_self _)), eulerDegree_one]
    exact iff_of_true rfl (.inr h)

/-- Degree zero is preserved by arbitrary morphisms of proper integral curves. -/
theorem eulerDegree_pullback_eq_zero (a : LineBundleClass Y) (ha : eulerDegree k a = 0) :
    eulerDegree k (pullback f a) = 0 :=
  (eulerDegree_pullback_eq_zero_iff k f a).mpr (.inl ha)

end TauCeti.AlgebraicGeometry.LineBundleClass
