/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus
import TauCeti.AlgebraicTopology.Singular.Torus.Homotopy

/-!
# Homotopy of maps between normalized complex tori

The ordered period classes form a basis of integral first singular homology. Comparing two
induced maps on that basis determines the free homotopy class of a map of complex tori.

## Main declarations

* `ContinuousMap.homotopic_iff_singularHomologyMap_torusPeriodClass_eq`: classification by
  the images of the ordered period classes.
-/

public section

namespace ContinuousMap

open UpperHalfPlane

/-- Two continuous maps between normalized complex tori are freely homotopic exactly when their
induced maps on integral first singular homology agree on both ordered standard period classes. -/
theorem homotopic_iff_singularHomologyMap_torusPeriodClass_eq {τ σ : ℍ}
    (f g : C(τ.ComplexTorus, σ.ComplexTorus)) :
    f.Homotopic g ↔ ∀ i, ContinuousMap.singularHomologyMap ℤ 1 f (τ.torusPeriodClass i) =
      ContinuousMap.singularHomologyMap ℤ 1 g (τ.torusPeriodClass i) := by
  rw [σ.periodPair.lattice.toAddSubgroup.orbitRelQuotient_homotopic_iff_singularHomologyMap_eq
    f g]
  refine ⟨fun h i ↦ LinearMap.congr_fun h _, fun h ↦ ?_⟩
  apply (τ.torusPeriod.map
    τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm).ext
  intro i
  have hperiod :
      τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm
        (τ.torusPeriod i) = τ.torusPeriodClass i := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    simp only [orbitRelQuotientFirstHomologyEquiv_torusPeriodClass, coe_torusPeriod]
  simpa only [Module.Basis.map_apply, hperiod] using h i

end ContinuousMap
