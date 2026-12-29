/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
import TauCeti.GroupTheory.GroupAction.ConjAct.HomCentralizer

/-!
# Stabilizer types on the moduli space of flat connections

Let `P → B` be a smooth principal `G`-bundle and `x₀` a point of its total space. Evaluation at `x₀`
maps the stabilizer of a connection form `A` in the gauge group to a subgroup of the structure group
`G`, and gauge equivalent connections give conjugate subgroups. So the conjugacy class of this
subgroup, the **stabilizer type** of `A` at `x₀`, is a function on the moduli space of flat
connections (`TauCeti.PrincipalBundle.flatModuliStabilizerType`). Its fibres are the pieces of the
decomposition of the moduli space by stabilizer types, which separates the irreducible from the
various reducible connections.

Over a connected base the stabilizer type does not depend on `x₀`
(`TauCeti.PrincipalBundle.flatModuliStabilizerType_eq`), and it is the conjugacy class of the
centralizer of the holonomy representation
(`TauCeti.PrincipalBundle.flatModuliStabilizerType_mk_eq_mk_centralizer`). That centralizer is the
stabilizer of the representation under conjugation by `G`. So the holonomy map
`flatModuli → Hom(π₁(B, b), G) / G` carries the decomposition by stabilizer types to the
decomposition of the space of representations by the orbit types of conjugation
(`TauCeti.PrincipalBundle.orbitType_flatModuliHolonomy`).

The stabilizer type records the subgroup of `G` and not the stabilizer as a subgroup of the gauge
group: subgroups of the gauge group whose values at `x₀` are conjugate in `G` need not be conjugate
in the gauge group.

## Main definitions

* `TauCeti.PrincipalBundle.flatModuliStabilizerType`: the stabilizer type of a point of the moduli
  space of flat connections, a conjugacy class of subgroups of the structure group.

## Main results

* `TauCeti.PrincipalBundle.flatModuliStabilizerType_eq`: over a connected base it does not depend on
  the point of the total space.
* `TauCeti.PrincipalBundle.flatModuliStabilizerType_mk_eq_mk_centralizer`: it is the class of the
  centralizer of the holonomy representation.
* `TauCeti.PrincipalBundle.orbitType_flatModuliHolonomy`: it corresponds to the orbit type of the
  conjugacy class of the holonomy representation.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (the stabilizers of a flat connection and of its holonomy representation).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### The image of the stabilizer in the structure group -/

/-- The values at `x₀` of the gauge functions fixing a form are the image of its stabilizer under
evaluation at `x₀`. -/
theorem range_evalGaugeStabilizer_eq_map (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) :
    (evalGaugeStabilizer φ x₀).range = (gaugeStabilizer φ).map (evalGauge G P IB IG x₀) := by
  ext g
  simp [Subgroup.mem_map]

/-- The values at `x₀` of the gauge functions fixing `u • φ` are the conjugates by `u(x₀)` of the
values of those fixing `φ`. -/
theorem range_evalGaugeStabilizer_smul (u : gaugeGroup G P IB IG)
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x₀ : ManifoldTotalSpace G P) :
    (evalGaugeStabilizer (u • φ) x₀).range =
      (evalGaugeStabilizer φ x₀).range.map
        (MulAut.conj ((u : ManifoldTotalSpace G P → G) x₀)).toMonoidHom := by
  rw [range_evalGaugeStabilizer_eq_map, range_evalGaugeStabilizer_eq_map,
    ← stabilizer_eq_gaugeStabilizer, ← stabilizer_eq_gaugeStabilizer,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact (Subgroup.map_map_conj _ (evalGauge G P IB IG x₀) u).trans (by rw [evalGauge_apply])

/-- **Over a connected base the values of the stabilizer at two points are conjugate**: for a
connection form `A` and points `x₀`, `y` of the total space, the values at `y` of the gauge
functions fixing `A` form a conjugate of the subgroup of their values at `x₀`. -/
theorem IsConnectionForm.exists_range_evalGaugeStabilizer_eq_map_conj [CompleteSpace EG]
    [PreconnectedSpace B] {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (x₀ y : ManifoldTotalSpace G P) :
    ∃ g : G, (evalGaugeStabilizer A y).range =
      (evalGaugeStabilizer A x₀).range.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨γ, -, -, g, rfl⟩ := hA.exists_op_smul_horizontalLift_eq x₀ y
    (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  refine ⟨g⁻¹, ?_⟩
  rw [MonoidHom.map_range]
  congr 1
  ext u
  simp [apply_op_smul_of_mem_gaugeGroup u.val.property,
    hA.apply_horizontalLift_of_mem_gaugeStabilizer u.property]

/-! ### The stabilizer type -/

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **The stabilizer type of a point of the moduli space of flat connections** at a point `x₀` of
the total space: for the class of a flat connection form `A`, the conjugacy class of the subgroup of
`G` of the values at `x₀` of the gauge functions fixing `A`. -/
def flatModuliStabilizerType (x₀ : ManifoldTotalSpace G P) :
    flatModuli G P IB IG hβ → MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G) :=
  MulAction.orbitRelQuotientLift
    (fun A ↦ Quotient.mk'' (evalGaugeStabilizer A.val x₀).range) fun u A ↦
      Quotient.sound' <| mem_orbit_conjAct_iff.2
        ⟨_, (range_evalGaugeStabilizer_smul u A.val x₀).symm⟩

/-- The stabilizer type of the class of `A` is the conjugacy class of the values at `x₀` of the
stabilizer of `A`. -/
@[simp]
theorem flatModuliStabilizerType_mk (x₀ : ManifoldTotalSpace G P)
    (A : flatConnectionForms G P IB IG hβ) :
    flatModuliStabilizerType hβ x₀ (Quotient.mk'' A) =
      Quotient.mk'' (evalGaugeStabilizer A.val x₀).range :=
  MulAction.orbitRelQuotientLift_mk A

variable [PreconnectedSpace B]

/-- **The stabilizer type does not depend on the point of the total space** over a connected
base. -/
theorem flatModuliStabilizerType_eq (x₀ y : ManifoldTotalSpace G P) :
    flatModuliStabilizerType (P := P) (IB := IB) hβ y = flatModuliStabilizerType hβ x₀ := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  funext c
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  obtain ⟨g, hg⟩ := ((mem_flatConnectionForms_iff hβ).1
    A.property).1.exists_range_evalGaugeStabilizer_eq_map_conj x₀ y
  rw [flatModuliStabilizerType_mk, flatModuliStabilizerType_mk]
  exact Quotient.sound' (mem_orbit_conjAct_iff.2 ⟨g, hg.symm⟩)

variable [FiniteDimensional ℝ EB] {b : B} {x₀ : ManifoldTotalSpace G P}
  (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)

/-- **The values at `x₀` of the stabilizer of a flat connection form the centralizer of its holonomy
representation** based at `x₀`. -/
theorem range_evalGaugeStabilizer_eq_centralizer_range_flatHolonomy
    (A : flatConnectionForms G P IB IG hβ) :
    (evalGaugeStabilizer A.val x₀).range =
      Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A)) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  obtain ⟨hA, hF⟩ := (mem_flatConnectionForms_iff hβ).1 A.property
  rw [flatHolonomy_eq_holonomy hβ hx₀ A
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hF)]
  exact hA.range_evalGaugeStabilizer_eq_centralizer_range_holonomy _ hx₀

/-- **The stabilizer type of a flat connection is the conjugacy class of the centralizer of its
holonomy representation.** -/
theorem flatModuliStabilizerType_mk_eq_mk_centralizer (A : flatConnectionForms G P IB IG hβ) :
    flatModuliStabilizerType hβ x₀ (Quotient.mk'' A) =
      Quotient.mk'' (Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A))) := by
  rw [flatModuliStabilizerType_mk, range_evalGaugeStabilizer_eq_centralizer_range_flatHolonomy]

/-- **The holonomy map matches stabilizer types with orbit types of representations**: the orbit
type, under conjugation by `G`, of the holonomy class of a point of the moduli space of flat
connections is its stabilizer type, transported along the identification of `G` with the group
`ConjAct G` which acts on representations. -/
theorem orbitType_flatModuliHolonomy (c : flatModuli G P IB IG hβ) :
    MulAction.orbitRel.Quotient.orbitType (flatModuliHolonomy IB IG hβ x₀ hx₀ c) =
      (ConjAct.toConjAct (G := G)).orbitRelQuotientSubgroupEquiv
        (flatModuliStabilizerType hβ x₀ c) := by
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  rw [flatModuliHolonomy_mk, flatModuliStabilizerType_mk_eq_mk_centralizer hβ hx₀,
    MulEquiv.orbitRelQuotientSubgroupEquiv_mk, MonoidHom.map_toConjAct_centralizer_range,
    ← MonoidHom.quotient_mk_eq_conjugacyClass, MulAction.orbitRel.Quotient.orbitType_mk]

end TauCeti.PrincipalBundle
