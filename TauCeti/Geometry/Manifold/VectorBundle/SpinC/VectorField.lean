/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev

import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Orientation
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Spinor

/-!
# The `H²` action on the `Spinᶜ` structures of vector fields on a three-manifold

Let `E` be an oriented rank-three bundle with fibre inner products over a compact manifold `X` of
dimension at most three, such as the tangent bundle of a closed oriented Riemannian three-manifold.
Turaev's construction sends a nowhere vanishing section `V` of `E` to the `Spinᶜ` structure of the
oriented plane field `V^⊥`, and it depends only on the class of `V` under homotopy through nowhere
vanishing sections off a ball (`TauCeti.VectorFieldClass.toSpinCIsoClass`). Every `Spinᶜ` structure
of `E` inducing the given orientation arises in this way, up to isomorphism
(`TauCeti.VectorFieldClass.range_toSpinCIsoClass`). In particular `E` has a nowhere vanishing
section as soon as it has a `Spinᶜ` structure inducing its orientation.

Since the `Spinᶜ` structures with a fixed orientation form a torsor under `H²(X; ℤ)`
(`TauCeti.SpinCStructure.isoClassAddTorsor`), it follows that the twist by any class `a` of
`H²(X; ℤ)` of the `Spinᶜ` structure of a vector field is again that of a vector field.

## Main results

* `TauCeti.VectorFieldClass.nonempty_iff`: there is a nowhere vanishing vector field exactly when
  there is a `Spinᶜ` structure inducing the orientation.
* `TauCeti.VectorFieldClass.exists_toSpinCIsoClass_eq_vadd`: the classes coming from vector fields
  are preserved by the action of `H²(X; ℤ)`.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4 (1997), 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255.
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open scoped ContDiff Manifold

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section Existence

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E' H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] [T2Space X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))

include I in
/-- An oriented rank-three bundle over a compact manifold of dimension at most three has a nowhere
vanishing section exactly when it has a `Spinᶜ` structure inducing its orientation. -/
theorem VectorFieldClass.nonempty_iff (hE' : finrank ℝ E' ≤ 3) (hF : finrank ℝ F = 3) :
    Nonempty (VectorFieldClass F E) ↔ ∃ t : SpinCStructure F E 3,
      ∀ x, t.fiberOrientation o x = s x := by
  refine ⟨fun ⟨c⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · induction c using VectorFieldClass.ind with
    | mk V hV hV₀ =>
      exact ⟨_, OrthonormalFrameBundle.fiberOrientation_vectorFieldSpinCStructure s o hV hV₀ hF⟩
  · obtain ⟨V, hV, hV₀, -⟩ := t.exists_vectorFieldSpinCStructure_equiv I s o hE' hF ht
    exact ⟨mk hV hV₀⟩

end Existence

section Action

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [CompactSpace M]
  [T2Space M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))

/-- **The `Spinᶜ` structures of vector fields are preserved by `H²(M; ℤ)`.** On an oriented
rank-three bundle over a closed manifold of dimension at most three, acting on the `Spinᶜ`
structure of a class `c` of nowhere vanishing sections by a class `a` of `H²(M; ℤ)`, that is,
twisting it by the circle bundle of `a`, gives the `Spinᶜ` structure of a class of nowhere vanishing
sections. -/
theorem VectorFieldClass.exists_toSpinCIsoClass_eq_vadd (hEM : finrank ℝ EM ≤ 3)
    (hF : finrank ℝ F = 3) (c : VectorFieldClass F E)
    (a : (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
      (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of M) 2)) :
    letI := SpinCStructure.isoClassAddAction IM (F := F) (V := E) (n := 3)
    ∃ d : VectorFieldClass F E, toSpinCIsoClass s o hF d = a +ᵥ toSpinCIsoClass s o hF c := by
  let _ := SpinCStructure.isoClassAddAction IM (F := F) (V := E) (n := 3)
  refine (range_toSpinCIsoClass IM s o hEM hF).ge fun x ↦ ?_
  exact (congrFun (SpinCStructure.fiberOrientation_vadd IM a _ o) x).trans
    (fiberOrientation_toSpinCIsoClass s o hF c x)

end Action

end TauCeti
