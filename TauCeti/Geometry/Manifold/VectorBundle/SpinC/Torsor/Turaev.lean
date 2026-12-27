/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Classification

/-!
# The action of `H²(M; ℤ)` on classes of vector fields

Let `V` be an oriented rank-three vector bundle with fibre metrics over a compact manifold `M`, such
as the tangent bundle of a closed oriented Riemannian three-manifold. The `Spinᶜ` structures of its
nowhere vanishing sections (`TauCeti.VectorFieldClass.toSpinCIsoClass`) all induce the given
orientation. So the first Chern class determines the `Spinᶜ` structure of a vector field when
`H²(M; ℤ)` has no element of order two, by
`TauCeti.SpinCStructure.IsoClass.injOn_firstChernClass_iff`.

Let `M` have dimension three. By Turaev's classification
(`TauCeti.VectorFieldClass.toSpinCIsoClassEquiv`) the classes of nowhere vanishing sections of `V`
correspond to the classes of `Spinᶜ` structures inducing the given orientation. So the action of
`H²(M; ℤ)` on `Spinᶜ` structures by twisting (`TauCeti.SpinCStructure.isoClassAddAction`), which
preserves the induced orientation, gives an action on classes of vector fields
(`TauCeti.VectorFieldClass.addAction`), characterized by `𝔰(a +ᵥ v) = a +ᵥ 𝔰(v)`. Any two classes
of vector fields differ by a unique element of `H²(M; ℤ)`, so they form a torsor when there are any
(`TauCeti.VectorFieldClass.addTorsor`).

The action depends on the orientations of `V` and `ℝ³` used to define `𝔰`, and the model with
corners cannot be inferred. So the action and the torsor are definitions with these as explicit
arguments, not global instances.

## Main definitions

* `TauCeti.VectorFieldClass.addAction`: the action of `H²(M; ℤ)` on classes of vector fields.
* `TauCeti.VectorFieldClass.addTorsor`: the torsor of classes of vector fields.

## Main results

* `TauCeti.VectorFieldClass.toSpinCIsoClass_vadd`: the map to classes of `Spinᶜ` structures is
  equivariant.
* `TauCeti.VectorFieldClass.vadd_eq_iff` and `TauCeti.VectorFieldClass.vsub_eq_iff`: translates
  and differences of classes of vector fields are computed on their `Spinᶜ` structures.
* `TauCeti.VectorFieldClass.existsUnique_vadd_eq`: two classes of vector fields differ by a unique
  class of `H²(M; ℤ)`.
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

noncomputable section

open Bundle CategoryTheory Module
open scoped ContDiff Manifold

namespace TauCeti.VectorFieldClass

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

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
    (hM : ∀ a : H²(M; ℤ), 2 • a = 0 → a = 0) (c d : VectorFieldClass F V) :
    toSpinCIsoClass s o hF c = toSpinCIsoClass s o hF d ↔
      (toSpinCIsoClass s o hF c).firstChernClass = (toSpinCIsoClass s o hF d).firstChernClass :=
  ⟨congrArg _, fun h ↦ (SpinCStructure.IsoClass.injOn_firstChernClass_iff IM o rfl).2 hM rfl
    (funext fun x ↦ by simp) h⟩

/-! ### The action in dimension three -/

section Action

variable (s : VectorBundleOrientation F V (Fin 3))
  (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (hEM : finrank ℝ EM = 3)
  (hF : finrank ℝ F = 3)

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [SecondCountableTopology M] in
include IM hEM in
/-- Turaev's classification over a three-manifold modelled on `IM`. -/
private theorem bijective_toSpinCIsoClass : Function.Bijective
    (fun v : VectorFieldClass F V ↦ (⟨toSpinCIsoClass s o hF v,
      funext (fiberOrientation_toSpinCIsoClass s o hF v)⟩ : {c : SpinCStructure.IsoClass F V 3 //
        c.fiberOrientation SpinCStructure.det_toSpecialOrthogonal_pos o = s})) := by
  let _ : ChartedSpace EM HM := IM.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace EM M := ChartedSpace.comp _ HM M
  refine (congrArg Function.Bijective (funext fun v ↦ Subtype.ext ?_)).mp
    (toSpinCIsoClassEquiv EM s o hEM hF).bijective
  exact coe_toSpinCIsoClassEquiv EM s o hEM hF v

/-- **The action of `H²(M; ℤ)` on classes of vector fields.** Let `V` be an oriented rank-three
bundle over a closed three-manifold `M`, such as its tangent bundle. For a class `v` of nowhere
vanishing sections and `a ∈ H²(M; ℤ)`, the class `a +ᵥ v` is the one with `Spinᶜ` structure
`a +ᵥ 𝔰(v)` (`TauCeti.VectorFieldClass.toSpinCIsoClass_vadd`): the action on `Spinᶜ` structures
inducing the orientation of `V` is transferred along Turaev's bijection. It is not an instance,
since the model with corners and the orientations cannot be inferred. -/
@[implicit_reducible]
def addAction : AddAction (H²(M; ℤ)) (VectorFieldClass F V) :=
  letI := SpinCStructure.isoClassFiberOrientationAddAction IM (F := F) (V := V) (n := 3) o s
  (Equiv.ofBijective _ (bijective_toSpinCIsoClass IM s o hEM hF)).addAction (H²(M; ℤ))

/-- **The `Spinᶜ` structure of a vector field is equivariant** for the actions of `H²(M; ℤ)`. -/
@[simp]
theorem toSpinCIsoClass_vadd (a : H²(M; ℤ)) (v : VectorFieldClass F V) :
    letI := SpinCStructure.isoClassAddAction IM (F := F) (V := V) (n := 3)
    letI := addAction IM (V := V) s o hEM hF
    toSpinCIsoClass s o hF (a +ᵥ v) = a +ᵥ toSpinCIsoClass s o hF v := by
  let := SpinCStructure.isoClassFiberOrientationAddAction IM (F := F) (V := V) (n := 3) o s
  let e := Equiv.ofBijective _ (bijective_toSpinCIsoClass IM s o hEM hF)
  have h := congrArg Subtype.val (e.apply_symm_apply (a +ᵥ e v))
  rw [SpinCStructure.coe_vadd_isoClassFiberOrientationAddAction] at h
  exact h

/-- A translate of a class of vector fields is characterized by its `Spinᶜ` structure. -/
theorem vadd_eq_iff (a : H²(M; ℤ)) (v w : VectorFieldClass F V) :
    letI := SpinCStructure.isoClassAddAction IM (F := F) (V := V) (n := 3)
    letI := addAction IM (V := V) s o hEM hF
    a +ᵥ v = w ↔ a +ᵥ toSpinCIsoClass s o hF v = toSpinCIsoClass s o hF w := by
  let := SpinCStructure.isoClassAddAction IM (F := F) (V := V) (n := 3)
  let := addAction IM (V := V) s o hEM hF
  rw [← toSpinCIsoClass_vadd IM s o hEM hF]
  exact ((bijective_toSpinCIsoClass IM s o hEM hF).1.eq_iff.symm).trans Subtype.mk_eq_mk

/-- **Two classes of vector fields differ by a unique class of `H²(M; ℤ)`.** -/
theorem existsUnique_vadd_eq (v w : VectorFieldClass F V) :
    letI := addAction IM (V := V) s o hEM hF
    ∃! a : H²(M; ℤ), a +ᵥ v = w := by
  simp only [vadd_eq_iff IM s o hEM hF]
  exact SpinCStructure.existsUnique_vadd_eq IM o (funext fun x ↦ by simp)

/-- **The `H²(M; ℤ)` torsor of classes of vector fields.** For an oriented rank-three bundle `V`
over a closed three-manifold `M`, the classes of nowhere vanishing sections of `V` form a torsor
under `H²(M; ℤ)`, when there are any. It is not an instance, since the model with corners and the
orientations cannot be inferred. -/
@[implicit_reducible]
def addTorsor [hne : Nonempty (VectorFieldClass F V)] :
    AddTorsor (H²(M; ℤ)) (VectorFieldClass F V) :=
  { addAction IM (V := V) s o hEM hF with
    vsub w v := (existsUnique_vadd_eq IM s o hEM hF v w).choose
    nonempty := hne
    vsub_vadd' w v := (existsUnique_vadd_eq IM s o hEM hF v w).choose_spec.1
    vadd_vsub' a v := ((existsUnique_vadd_eq IM s o hEM hF v _).choose_spec.2 a rfl).symm }

/-- The action in the torsor of classes of vector fields is
`TauCeti.VectorFieldClass.addAction`. -/
@[simp]
theorem toAddAction_addTorsor [Nonempty (VectorFieldClass F V)] :
    (addTorsor IM (V := V) s o hEM hF).toAddAction = addAction IM s o hEM hF :=
  (rfl)

/-- The difference of two classes of vector fields is the class of `H²(M; ℤ)` translating the
`Spinᶜ` structure of the first to that of the second. -/
theorem vsub_eq_iff [Nonempty (VectorFieldClass F V)] (a : H²(M; ℤ)) (v w : VectorFieldClass F V) :
    letI := SpinCStructure.isoClassAddAction IM (F := F) (V := V) (n := 3)
    letI := addTorsor IM (V := V) s o hEM hF
    w -ᵥ v = a ↔ a +ᵥ toSpinCIsoClass s o hF v = toSpinCIsoClass s o hF w :=
  letI := addTorsor IM (V := V) s o hEM hF
  (eq_vadd_iff_vsub_eq w a v).symm.trans (eq_comm.trans (vadd_eq_iff IM s o hEM hF a v w))

end Action

end TauCeti.VectorFieldClass
