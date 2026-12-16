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

section Generic

variable {R M ι : Type*} {N : ι → Type*} [CommRing R] [Fintype ι] [AddCommGroup M] [Module R M]
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- The sum of linear forms on the factors of a finite product decomposition. -/
private def sumComponentForms (e : M ≃ₗ[R] ∀ i, N i) (f : ∀ i, Module.Dual R (N i)) :
    Module.Dual R M :=
  ∑ i, (f i).comp ((LinearMap.proj i).comp e.toLinearMap)

/-- The sum of linear forms on the factors evaluates componentwise. -/
private theorem sumComponentForms_apply (e : M ≃ₗ[R] ∀ i, N i) (f : ∀ i, Module.Dual R (N i))
    (x : M) : sumComponentForms e f x = ∑ i, f i (e x i) := by
  simp only [sumComponentForms, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap]

/-- The sum of linear forms on the factors is surjective as soon as one of the forms is. -/
private theorem sumComponentForms_surjective (e : M ≃ₗ[R] ∀ i, N i)
    (f : ∀ i, Module.Dual R (N i)) (i : ι) (hf : Function.Surjective (f i)) :
    Function.Surjective (sumComponentForms e f) := by
  classical
  intro c
  obtain ⟨a, rfl⟩ := hf c
  refine ⟨e.symm (Pi.single i a), ?_⟩
  rw [sumComponentForms_apply, LinearEquiv.apply_symm_apply,
    Fintype.sum_eq_single i (fun j hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero]),
    Pi.single_eq_same]

end Generic

/-- On a curve with finitely many open connected components, the sum of the residue traces of the
components, applied to the component restrictions. -/
private def disconnectedResidueTrace [LocallyConnectedSpace X] [Finite (ConnectedComponents X)]
    [Fintype (ConnectedComponents X)] :
    Module.Dual k (Cohomology (X.relativeDifferentials k) 1) :=
  sumComponentForms (cohomologyDifferentialsConnectedComponentsLinearEquiv k 1)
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
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    letI := Fintype.ofFinite (ConnectedComponents X)
    disconnectedResidueTrace

/-- On a connected curve the ground-field residue trace is the trace of the whole curve. -/
@[simp]
theorem relativeDifferentialsResidueTraceOverGroundField_eq_of_connected [ConnectedSpace X] :
    relativeDifferentialsResidueTraceOverGroundField (k := k) (X := X) =
      relativeDifferentialsResidueTraceOverGroundFieldOfConnected :=
  dite_eq_left ‹_›

/-- The sum of the component residue traces evaluates componentwise. -/
private theorem disconnectedResidueTrace_apply [LocallyConnectedSpace X]
    [Finite (ConnectedComponents X)] [Fintype (ConnectedComponents X)]
    (x : Cohomology (X.relativeDifferentials k) 1) :
    disconnectedResidueTrace x = ∑ C : ConnectedComponents X,
        relativeDifferentialsResidueTraceOverGroundFieldOfConnected
          (cohomologyDifferentialsConnectedComponentsLinearEquiv k 1 x C) :=
  sumComponentForms_apply _ _ x

/-- On a curve that is disconnected or empty, the ground-field trace is the sum of the component
residue traces. -/
private theorem relativeDifferentialsResidueTraceOverGroundField_eq_of_not_connected
    (h : ¬ ConnectedSpace X) :
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    letI := Fintype.ofFinite (ConnectedComponents X)
    relativeDifferentialsResidueTraceOverGroundField (k := k) (X := X) =
      disconnectedResidueTrace :=
  dite_eq_right h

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
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let := Fintype.ofFinite (ConnectedComponents X)
  rw [relativeDifferentialsResidueTraceOverGroundField_eq_of_not_connected h]
  exact disconnectedResidueTrace_apply x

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
  by_cases h : ConnectedSpace X
  · rw [relativeDifferentialsResidueTraceOverGroundField_eq_of_connected]
    exact relativeDifferentialsResidueTraceOverGroundFieldOfConnected_surjective
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let := Fintype.ofFinite (ConnectedComponents X)
  rw [relativeDifferentialsResidueTraceOverGroundField_eq_of_not_connected h]
  exact sumComponentForms_surjective _ _ (ConnectedComponents.mk (Classical.choice inferInstance))
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected_surjective

end

end TauCeti.AlgebraicGeometry
