/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.VectorField.Class

/-!
# The `H²(M; ℤ)` torsor of classes of vector fields

Let `V` be an oriented rank-three vector bundle with fibre metrics over a closed three-manifold `M`,
such as the tangent bundle of a closed oriented Riemannian three-manifold. Turaev's classes of
nowhere vanishing sections of `V` correspond bijectively to the isomorphism classes of `Spinᶜ`
structures inducing the given orientation (`TauCeti.VectorFieldClass.equivSpinCIsoClass`), which
form a torsor under `H²(M; ℤ)` (`TauCeti.SpinCStructure.isoClassAddTorsor`). So the classes of
vector fields form a torsor under `H²(M; ℤ)` when there are any
(`TauCeti.VectorFieldClass.addTorsor`), and the map `v ↦ 𝔰(v)` from sections is equivariant
(`TauCeti.VectorFieldClass.toSpinCIsoClass_vadd`).

As for `Spinᶜ` structures, the model with corners cannot be inferred from `H²(M; ℤ)`, and moreover
the action uses the orientation, so the torsor is a definition and not an instance.

## Main definitions

* `TauCeti.VectorFieldClass.addTorsor`: the torsor of classes of nowhere vanishing sections.

## Main results

* `TauCeti.VectorFieldClass.toSpinCIsoClass_vadd`: the `Spinᶜ` structure of a vector field is
  equivariant for the actions of `H²(M; ℤ)`.
* `TauCeti.VectorFieldClass.vsub_eq_iff_toSpinCIsoClass_eq_vadd`: the difference of two classes of
  vector fields is the class of `H²(M; ℤ)` carrying one `Spinᶜ` structure to the other.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
-/

public section

noncomputable section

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
  (s : VectorBundleOrientation F V (Fin 3)) (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3))
  (hEM : finrank ℝ EM = 3) (hF : finrank ℝ F = 3)

/-- The group `H²(M; ℤ)` of singular cohomology classes. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

/-- **The `H²(M; ℤ)` torsor of classes of vector fields.** Over a closed three-manifold, Turaev's
classes of nowhere vanishing sections of an oriented rank-three bundle form a torsor under
`H²(M; ℤ)`, when there are any: the action is that by twisting on the `Spinᶜ` structures
(`TauCeti.VectorFieldClass.toSpinCIsoClass_vadd`). It is not an instance, since the model with
corners and the orientation cannot be inferred. -/
@[implicit_reducible]
def addTorsor [Nonempty (VectorFieldClass F V)] : AddTorsor (H²(M; ℤ)) (VectorFieldClass F V) :=
  let e := equivSpinCIsoClass IM s o hEM hF
  haveI := Nonempty.map e ‹_›
  letI := SpinCStructure.isoClassAddTorsor IM (F := F) o s
  letI : VAdd (H²(M; ℤ)) (VectorFieldClass F V) := ⟨fun a c ↦ e.symm (a +ᵥ e c)⟩
  letI : VSub (H²(M; ℤ)) (VectorFieldClass F V) := ⟨fun c d ↦ e c -ᵥ e d⟩
  e.injective.addTorsor e (fun _ _ ↦ e.apply_symm_apply _) fun _ _ ↦ rfl

/-- The action of `H²(M; ℤ)` in `TauCeti.VectorFieldClass.addTorsor` is transported from the
action on `Spinᶜ` structures along `TauCeti.VectorFieldClass.equivSpinCIsoClass`. -/
theorem addTorsor_vadd_def [Nonempty (VectorFieldClass F V)] (a : H²(M; ℤ))
    (c : VectorFieldClass F V) :
    haveI := Nonempty.map (equivSpinCIsoClass IM s o hEM hF) ‹_›
    letI := SpinCStructure.isoClassAddTorsor IM (F := F) o s
    letI := addTorsor IM s o hEM hF
    a +ᵥ c = (equivSpinCIsoClass IM s o hEM hF).symm (a +ᵥ equivSpinCIsoClass IM s o hEM hF c) :=
  (rfl)

/-- **The `Spinᶜ` structure of a vector field is equivariant** for the actions of `H²(M; ℤ)` on
classes of vector fields and on classes of `Spinᶜ` structures. -/
@[simp]
theorem toSpinCIsoClass_vadd [Nonempty (VectorFieldClass F V)] (a : H²(M; ℤ))
    (c : VectorFieldClass F V) :
    letI := SpinCStructure.isoClassAddAction IM (F := F) (V := V) (n := 3)
    letI := addTorsor IM s o hEM hF
    toSpinCIsoClass s o hF (a +ᵥ c) = a +ᵥ toSpinCIsoClass s o hF c := by
  have := Nonempty.map (equivSpinCIsoClass IM s o hEM hF) ‹_›
  let _ := SpinCStructure.isoClassAddTorsor IM (F := F) o s
  rw [addTorsor_vadd_def IM s o hEM hF, toSpinCIsoClass_equivSpinCIsoClass_symm,
    SpinCStructure.coe_vadd_isoClassAddTorsor, coe_equivSpinCIsoClass_apply]

/-- The difference of two classes of vector fields is the class of `H²(M; ℤ)` whose twist carries
the `Spinᶜ` structure of the second to that of the first. -/
theorem vsub_eq_iff_toSpinCIsoClass_eq_vadd [Nonempty (VectorFieldClass F V)]
    {c d : VectorFieldClass F V} {a : H²(M; ℤ)} :
    letI := SpinCStructure.isoClassAddAction IM (F := F) (V := V) (n := 3)
    letI := addTorsor IM s o hEM hF
    c -ᵥ d = a ↔ toSpinCIsoClass s o hF c = a +ᵥ toSpinCIsoClass s o hF d := by
  let _ := SpinCStructure.isoClassAddAction IM (F := F) (V := V) (n := 3)
  let _ := addTorsor IM s o hEM hF
  rw [← toSpinCIsoClass_vadd IM s o hEM hF, (toSpinCIsoClass_injective IM s o hEM hF).eq_iff,
    ← eq_vadd_iff_vsub_eq]

end TauCeti.VectorFieldClass
