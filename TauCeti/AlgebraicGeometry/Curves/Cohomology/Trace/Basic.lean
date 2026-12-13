/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Connected
public import TauCeti.AlgebraicGeometry.Cohomology.ConnectedComponents.Differentials
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic

/-!
# The ground-field residue trace of a smooth proper curve

Differential cohomology of a smooth proper curve decomposes over its finitely many connected
components. The residue trace takes the trace of the whole curve when it is connected. In
the other cases it sums the traces of the restrictions to the connected components.
`relativeDifferentialsResidueTraceOverGroundFieldOfConnected` normalizes the connected trace
by the residue formula over the field of constants.

## References

* J. Tate, *Residues of differentials on curves*, §§3–4.
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2), for the duality trace.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

private theorem isNoetherian_groundFieldTrace (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] : IsNoetherian X :=
  isNoetherian_of_finiteType (X ↘ Spec (.of k))

private abbrev fintypeGroundFieldTraceComponents [IsNoetherian X] :
    Fintype (ConnectedComponents X) :=
  Fintype.ofFinite _

private def componentResidueTraces [IsNoetherian X] :
    ∀ C : ConnectedComponents X,
      Module.Dual k (Cohomology ((Scheme.Opens.toScheme C.opens).relativeDifferentials k) 1) :=
  fun C ↦ relativeDifferentialsResidueTraceOverGroundFieldOfConnected
    (X := Scheme.Opens.toScheme C.opens)

/-- The residue trace of a smooth proper curve over its ground field. -/
def relativeDifferentialsResidueTraceOverGroundField :
    Module.Dual k (Cohomology (X.relativeDifferentials k) 1) :=
  letI := Classical.propDecidable (ConnectedSpace X)
  if h : ConnectedSpace X then
    haveI := h
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected
  else
    haveI := isNoetherian_groundFieldTrace k X
    letI := fintypeGroundFieldTraceComponents (X := X)
    letI := Classical.decEq (ConnectedComponents X)
    (LinearMap.lsum k _ k (componentResidueTraces (k := k) (X := X))).comp
      (cohomologyDifferentialsConnectedComponentsLinearEquiv k 1).toLinearMap

/-- On a connected curve the ground-field residue trace is the trace of the whole curve. -/
@[simp]
theorem relativeDifferentialsResidueTraceOverGroundField_eq_of_connected [ConnectedSpace X] :
    relativeDifferentialsResidueTraceOverGroundField (k := k) (X := X) =
      relativeDifferentialsResidueTraceOverGroundFieldOfConnected :=
  by
    simp only [relativeDifferentialsResidueTraceOverGroundField,
      dite_eq_left (inferInstance : ConnectedSpace X)]

/-- On a curve that is disconnected or empty, the ground-field trace sums the traces of
the restrictions of the cohomology class to the connected components. -/
theorem relativeDifferentialsResidueTraceOverGroundField_apply_of_not_connected
    (h : ¬ ConnectedSpace X) (x : Cohomology (X.relativeDifferentials k) 1) :
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    letI := Fintype.ofFinite (ConnectedComponents X)
    relativeDifferentialsResidueTraceOverGroundField x =
      ∑ C : ConnectedComponents X,
        relativeDifferentialsResidueTraceOverGroundFieldOfConnected
          (cohomologyDifferentialsConnectedComponentsLinearEquiv k 1 x C) := by
  classical
  simp only [relativeDifferentialsResidueTraceOverGroundField, dite_eq_right h,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lsum_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, componentResidueTraces]

/-- The residue trace of the empty curve is zero. -/
@[simp]
theorem relativeDifferentialsResidueTraceOverGroundField_of_isEmpty [IsEmpty X] :
    relativeDifferentialsResidueTraceOverGroundField (k := k) (X := X) = 0 := by
  have h : ¬ ConnectedSpace X := fun h ↦ isEmptyElim (Classical.choice h.toNonempty)
  have : IsEmpty (ConnectedComponents X) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  ext x
  rw [relativeDifferentialsResidueTraceOverGroundField_apply_of_not_connected h,
    LinearMap.zero_apply]
  exact Finset.sum_of_isEmpty _

/-- The residue trace of a nonempty smooth proper curve surjects onto its ground field. -/
theorem relativeDifferentialsResidueTraceOverGroundField_surjective [Nonempty X] :
    Function.Surjective (relativeDifferentialsResidueTraceOverGroundField (k := k) (X := X)) := by
  classical
  by_cases h : ConnectedSpace X
  · rw [relativeDifferentialsResidueTraceOverGroundField_eq_of_connected]
    exact relativeDifferentialsResidueTraceOverGroundFieldOfConnected_surjective
  have := isNoetherian_groundFieldTrace k X
  let _ := fintypeGroundFieldTraceComponents (X := X)
  let C : ConnectedComponents X := ConnectedComponents.mk (Classical.choice inferInstance)
  intro c
  obtain ⟨a, ha⟩ := relativeDifferentialsResidueTraceOverGroundFieldOfConnected_surjective
    (k := k) (X := Scheme.Opens.toScheme C.opens) c
  refine ⟨(cohomologyDifferentialsConnectedComponentsLinearEquiv k 1).symm (Pi.single C a), ?_⟩
  rw [relativeDifferentialsResidueTraceOverGroundField_apply_of_not_connected h,
    LinearEquiv.apply_symm_apply,
    Fintype.sum_eq_single C (fun D hD ↦ by rw [Pi.single_eq_of_ne hD, map_zero]),
    Pi.single_eq_same]
  exact ha

end

end TauCeti.AlgebraicGeometry
