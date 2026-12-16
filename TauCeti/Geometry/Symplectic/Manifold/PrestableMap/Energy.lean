/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Energy.ClassArea
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Class

/-!
# Energy of a pseudoholomorphic map on a nodal curve

Applying `TauCeti.energy_eq_classArea_mapFundamentalClass` on each normalization component
of a smooth pseudoholomorphic map shows that the sum of the energies depends only on the
integral class `normalizationClass u` for a fixed closed two-form. For a prestable
map it equals the area of the class pushed forward by the descended map from the nodal
quotient. This uses integration only on the smooth components; in particular each component
is counted even when their images coincide.

## Main results

* `TauCeti.sum_energy_eq_classArea_normalizationClass`: additivity in arbitrary genera.
* `TauCeti.IsPrestableMap.sum_energy_eq_classArea_lift`: the nodal quotient formula.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Lemma 2.2.1 (energy identity) and §5.1 (stable maps).
-/

public section

open AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open NodalGluing SmoothAlmostComplexStructure closedForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X] {J : SmoothAlmostComplexStructure I X}

variable {ι : Type} [Fintype ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]
  [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]

/-- The sum of the component energies is determined by the class on the normalization.
No matching condition at the nodes is needed for this formula. -/
theorem sum_energy_eq_classArea_normalizationClass (σ : closedForms I X 2)
    {u : C((Σ i, C i), X)} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩)
    (hhol : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (C i)) J fun z : C i ↦ u ⟨i, z⟩) :
    (∑ i, SmoothTwoForm.energy σ.val J (ofComplexManifold ℂ (C i))
        ((complexManifoldOrientation ℂ (C i)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        fun z ↦ u ⟨i, z⟩) = classArea σ (normalizationClass u) := by
  rw [normalizationClass_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ energy_eq_classArea_mapFundamentalClass σ (hu i) (hhol i)

/-- For a prestable map, the sum of the component energies is the area of the pushforward
by the descended map of the normalization class on the nodal quotient. -/
theorem IsPrestableMap.sum_energy_eq_classArea_lift {Flag : Type*} {d : FlagPairData ι Flag C}
    {u : (Σ i, C i) → X} (hu : IsPrestableMap J d u) (σ : closedForms I X 2) :
    (∑ i, SmoothTwoForm.energy σ.val J (ofComplexManifold ℂ (C i))
        ((complexManifoldOrientation ℂ (C i)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        fun z ↦ u ⟨i, z⟩) = classArea σ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨GluedCurve.lift d u hu.apply_fstPoint, hu.continuous_lift⟩)).hom
        (normalizationClass ⟨Quotient.mk (gluedRelSetoid d), continuous_quotient_mk'⟩)) := by
  refine (sum_energy_eq_classArea_normalizationClass (u := ⟨u, hu.continuous⟩) σ
    hu.contMDiff hu.isPseudoholomorphic).trans ?_
  exact congrArg (classArea σ)
    (GluedCurve.singularHomologyFunctor_map_lift_normalizationClass d u hu.continuous
      hu.apply_fstPoint).symm

end TauCeti
