/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Acyclic spaces

A topological space is **acyclic** if it is path-connected and its integral singular homology
vanishes in every positive degree (`TauCeti.IsAcyclicSpace`): it has the integral homology of a
point. Equivalently, it is nonempty and its reduced integral singular homology vanishes in every
degree (`TauCeti.isAcyclicSpace_iff_isZero_reducedSingularHomology`). Nonemptiness cannot be
dropped from this description: the reduced homology of the empty space vanishes in every degree
(`TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty`), but the empty space is not acyclic.
Equivalently again, the map from the space to a point induces an isomorphism on integral homology
in every degree (`TauCeti.isAcyclicSpace_iff_isIso_singularHomologyMap`).

Contractible spaces are acyclic (`TauCeti.IsAcyclicSpace.of_contractibleSpace`), and acyclicity is
invariant under homotopy equivalence (`TauCeti.IsAcyclicSpace.of_homotopyEquiv`).

Integral homology is taken with coefficients in the ring `ULift ℤ` of the universe of the space,
so that the homology of a space in `Type u` is an object of `ModuleCat.{u}`.

## Main definitions

* `TauCeti.IsAcyclicSpace`: path-connected, with vanishing integral homology in positive degrees.

## Main results

* `TauCeti.isAcyclicSpace_iff_isZero_reducedSingularHomology`: a space is acyclic exactly when it
  is nonempty and its reduced integral homology vanishes in every degree.
* `TauCeti.isAcyclicSpace_iff_isIso_singularHomologyMap`: a space is acyclic exactly when its map
  to a point induces an isomorphism on integral homology in every degree.
* `TauCeti.IsAcyclicSpace.of_contractibleSpace`: contractible spaces are acyclic.
* `TauCeti.IsAcyclicSpace.of_homotopyEquiv`, `TauCeti.isAcyclicSpace_iff_of_homotopyEquiv`:
  acyclicity is invariant under homotopy equivalence.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.3.
-/

public section

namespace TauCeti

open CategoryTheory Limits AlgebraicTopology

universe u

/-- A topological space is **acyclic** if it is path-connected and its integral singular homology
vanishes in every positive degree, so that it has the integral homology of a point. The
coefficients are the ring `ULift ℤ` of the universe of the space. -/
class IsAcyclicSpace (X : Type u) [TopologicalSpace X] : Prop extends PathConnectedSpace X where
  /-- The integral singular homology vanishes in every positive degree. -/
  isZero_singularHomology (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) (n + 1)).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X))

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Acyclic spaces in terms of reduced homology.** A space is acyclic exactly when it is
nonempty and its reduced integral singular homology vanishes in every degree. -/
theorem isAcyclicSpace_iff_isZero_reducedSingularHomology :
    IsAcyclicSpace X ↔ Nonempty X ∧ ∀ n, IsZero ((reducedSingularHomologyFunctor
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).obj (TopCat.of X)) := by
  refine ⟨fun h ↦ ⟨inferInstance, fun n ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rcases n with _ | n
    · exact isZero_reducedSingularHomologyFunctor_zero _ _
    · exact (h.isZero_singularHomology n).of_iso ((reducedSingularHomologySuccIso _ n).app _)
  · have := pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (h 0)
    exact { isZero_singularHomology n :=
      (h (n + 1)).of_iso ((reducedSingularHomologySuccIso _ n).app _).symm }

/-- **Acyclic spaces are the spaces with the integral homology of a point**: a space is acyclic
exactly when its map to a point induces an isomorphism on integral singular homology in every
degree. -/
theorem isAcyclicSpace_iff_isIso_singularHomologyMap :
    IsAcyclicSpace X ↔ ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map
        (TopCat.isTerminalPUnit.from (TopCat.of X))) := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rcases n with _ | n
    · exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε _ _)
    · exact (h.isZero_singularHomology n).isIso
        (isZero_singularHomologyFunctor_of_contractibleSpace _ _ n.succ_ne_zero) _
  -- the augmentation of `X` is its map to a point followed by the augmentation of the point
  have : IsIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))) := by
    rw [← singularHomologyMap_singularHomology₀ε _ (TopCat.isTerminalPUnit.from _)]
    infer_instance
  have : Nonempty X := by
    by_contra hX
    have := not_nonempty_iff.mp hX
    exact not_subsingleton (ULift.{u} ℤ) <| ModuleCat.subsingleton_of_isZero <|
      (isZero_singularHomology_of_isEmpty (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (TopCat.of X)
        0).of_iso (asIso ((TopCat.of X).singularHomology₀ε _)).symm
  have := pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (K := ULift.{u} ℤ)
    (X := TopCat.of X) (by
      rw [reducedSingularHomologyFunctor_zero_obj]
      exact isZero_kernel_of_mono _)
  -- in positive degrees, `h` identifies the homology of `X` with that of a point
  exact { isZero_singularHomology n := (isZero_singularHomologyFunctor_of_contractibleSpace _ _
    n.succ_ne_zero).of_iso (@asIso _ _ _ _ _ (h (n + 1))) }

/-- **Contractible spaces are acyclic.** -/
instance (priority := 100) IsAcyclicSpace.of_contractibleSpace [ContractibleSpace X] :
    IsAcyclicSpace X where
  isZero_singularHomology n :=
    isZero_singularHomologyFunctor_of_contractibleSpace _ (TopCat.of X) n.succ_ne_zero

/-- **Acyclicity is invariant under homotopy equivalence.** -/
theorem IsAcyclicSpace.of_homotopyEquiv [h : IsAcyclicSpace X]
    (e : ContinuousMap.HomotopyEquiv X Y) : IsAcyclicSpace Y := by
  rw [isAcyclicSpace_iff_isZero_reducedSingularHomology] at h ⊢
  obtain ⟨⟨x⟩, h⟩ := h
  exact ⟨⟨e.toFun x⟩, fun n ↦ (h n).of_iso (e.reducedSingularHomologyIso _ n).symm⟩

/-- Homotopy equivalent spaces are acyclic together. -/
theorem isAcyclicSpace_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    IsAcyclicSpace X ↔ IsAcyclicSpace Y :=
  ⟨fun _ ↦ .of_homotopyEquiv e, fun _ ↦ .of_homotopyEquiv e.symm⟩

end TauCeti
