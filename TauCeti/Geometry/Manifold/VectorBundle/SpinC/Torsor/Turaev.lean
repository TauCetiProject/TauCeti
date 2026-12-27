/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev

/-!
# First Chern classes of the `Spinᶜ` structures of vector fields

Let `V` be an oriented rank-three vector bundle with fibre metrics over a compact manifold `M`, such
as the tangent bundle of a closed oriented Riemannian three-manifold. The `Spinᶜ` structures of its
nowhere vanishing sections (`TauCeti.VectorFieldClass.toSpinCIsoClass`) all induce the given
orientation. So the first Chern class determines the `Spinᶜ` structure of a vector field when
`H²(M; ℤ)` has no element of order two, by
`TauCeti.SpinCStructure.IsoClass.injOn_firstChernClass_iff`.

## Main results

* `TauCeti.VectorFieldClass.toSpinCIsoClass_eq_iff_firstChernClass_eq`: when `H²(M; ℤ)` has no
  element of order two, two classes of vector fields have the same `Spinᶜ` structure exactly when
  the first Chern classes agree.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
-/

public section

open Bundle CategoryTheory Module
open scoped ContDiff Manifold

namespace TauCeti.VectorFieldClass

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContinuousFiberNorm F V]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [CompactSpace M]

include IM in
/-- **The first Chern class determines the `Spinᶜ` structure of a vector field**, when `H²(M; ℤ)`
has no element of order two: two classes of nowhere vanishing sections of an oriented rank-three
bundle over a compact manifold have the same `Spinᶜ` structure exactly when their first Chern
classes agree. -/
theorem toSpinCIsoClass_eq_iff_firstChernClass_eq (s : VectorBundleOrientation F V (Fin 3))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (hF : finrank ℝ F = 3)
    (hM : ∀ a : (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
      (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of M) 2),
      2 • a = 0 → a = 0) (c d : VectorFieldClass F V) :
    toSpinCIsoClass s o hF c = toSpinCIsoClass s o hF d ↔
      (toSpinCIsoClass s o hF c).firstChernClass = (toSpinCIsoClass s o hF d).firstChernClass :=
  ⟨congrArg _, fun h ↦ (SpinCStructure.IsoClass.injOn_firstChernClass_iff IM o rfl).2 hM rfl
    (funext fun x ↦ by simp) h⟩

end TauCeti.VectorFieldClass
