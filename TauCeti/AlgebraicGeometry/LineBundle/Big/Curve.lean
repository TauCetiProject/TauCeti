/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Big.ExceptionalLocus
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.Components
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Big line-bundle classes on curves

On an integral proper curve over a field, possibly singular, a line-bundle class is big exactly when
its degree is positive (`LineBundleClass.isBig_iff_eulerDegree_pos`). So an integral closed curve on
which a class has nonpositive degree lies in the exceptional locus of the class
(`LineBundleClass.range_subset_exceptionalLocus_of_intersectionNumber_nonpos`).

## Main results

All are in the namespace `TauCeti.AlgebraicGeometry`.

* `LineBundleClass.isBig_iff_eulerDegree_pos`: bigness on curves.
* `LineBundleClass.range_subset_exceptionalLocus_of_intersectionNumber_nonpos`: curves of
  nonpositive degree lie in the exceptional locus.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}} {a : LineBundleClass X}

section Curve

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))] [Nontrivial X]

/-- A big class on an integral proper curve has positive degree. -/
theorem IsBig.eulerDegree_pos (ha : a.IsBig) : 0 < eulerDegree k a := by
  have := isProjectiveOver_of_topologicalKrullDim_le_one (k := k) (X := X)
    ((relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance)
  obtain ⟨A, hA⟩ := IsProjectiveOver.exists_isAmple k X
  obtain ⟨n, -, M, hM, s, hs⟩ := hA.isBig_iff.mp ha
  have h := congrArg (eulerDegree k) hM
  rw [eulerDegree_pow_of_isIntegral, eulerDegree_mul_of_isIntegral, eulerDegree_mk k M] at h
  have hM₀ := M.eulerDegree_nonneg_of_ne_zero k s
    (by rintro rfl; simpa [Modules.nonvanishingLocus_zero] using hs.nonempty)
  have hA₀ := hA.eulerDegree_pos k
  exact pos_of_mul_pos_right (h ▸ by omega : 0 < (n : ℤ) * eulerDegree k a) (Int.natCast_nonneg n)

/-- **Bigness on curves.** On an integral proper curve over a field, possibly singular, a class is
big exactly when its degree is positive. -/
theorem isBig_iff_eulerDegree_pos : a.IsBig ↔ 0 < eulerDegree k a := by
  have hX : topologicalKrullDim X ≤ 1 :=
    (relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance
  refine ⟨fun h ↦ h.eulerDegree_pos k, fun h ↦ IsAmple.isBig ?_⟩
  refine (isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one (k := k) a hX).mpr
    fun C _ _ i _ hi hC ↦ ?_
  rwa [intersectionNumber_eq_eulerDegree_of_isClosedImmersion k i hX hi hC]

end Curve

/-- An integral closed curve on which a class has nonpositive degree lies in the exceptional locus
of the class. -/
theorem range_subset_exceptionalLocus_of_intersectionNumber_nonpos (k : Type u) [Field k]
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (i : C ⟶ X) [IsClosedImmersion i] (hC : topologicalKrullDim C = 1)
    (h : intersectionNumber k i a ≤ 0) : Set.range i ⊆ a.exceptionalLocus := by
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have : Nontrivial C := TauCeti.nontrivial_of_topologicalKrullDim_pos (by rw [hC]; decide)
  rw [intersectionNumber_def] at h
  exact range_subset_exceptionalLocus i fun hi ↦ h.not_gt (hi.eulerDegree_pos k)

end TauCeti.AlgebraicGeometry.LineBundleClass
