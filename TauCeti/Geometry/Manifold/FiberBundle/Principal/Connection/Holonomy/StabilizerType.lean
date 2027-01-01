/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Holonomy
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

The stabilizer type does not change when `x₀` moves within one connected component of the base
(`TauCeti.PrincipalBundle.flatModuliStabilizerType_eq`). Over a connected base it is the conjugacy
class of the centralizer of the holonomy representation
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

* `TauCeti.PrincipalBundle.flatModuliStabilizerType_mk_eq_mk_iff`: the class of `A` has the type of
  `K` exactly when the values at `x₀` of the stabilizer of `A` form a conjugate of `K`.
* `TauCeti.PrincipalBundle.flatModuliStabilizerType_eq`: it does not depend on the point of the
  total space within one connected component of the base.
* `flatModuliStabilizerType_mk_eq_flatModuliStabilizerType_mk_iff_of_gaugeStabilizer_le`, in
  the namespace `TauCeti.PrincipalBundle`: for compact `G`, if every gauge transformation fixing
  `A` fixes `A'`, then `A` and `A'` have the same stabilizer type only if they have the same
  stabilizer.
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

/-! ### The stabilizer type -/

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **The stabilizer type of a point of the moduli space of flat connections** at a point `x₀` of
the total space: for the class of a flat connection form `A`, the conjugacy class of the subgroup of
`G` of the values at `x₀` of the gauge functions fixing `A`. -/
def flatModuliStabilizerType (x₀ : ManifoldTotalSpace G P) :
    flatModuli G P IB IG hβ → MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G) :=
  MulAction.orbitRelQuotientLift
    (fun A ↦ Quotient.mk'' (evalGaugeStabilizer A.val x₀).range) fun u A ↦ by
      refine Quotient.sound' (mem_orbit_conjAct_iff.2 ⟨(u : ManifoldTotalSpace G P → G) x₀, ?_⟩)
      rw [SubMulAction.val_smul, range_evalGaugeStabilizer_smul, MulEquiv.toMonoidHom_eq_coe]

/-- The stabilizer type of the class of `A` is the conjugacy class of the values at `x₀` of the
stabilizer of `A`. -/
@[simp]
theorem flatModuliStabilizerType_mk (x₀ : ManifoldTotalSpace G P)
    (A : flatConnectionForms G P IB IG hβ) :
    flatModuliStabilizerType hβ x₀ (Quotient.mk'' A) =
      Quotient.mk'' (evalGaugeStabilizer A.val x₀).range :=
  MulAction.orbitRelQuotientLift_mk A

/-- The stabilizer type of the class of `A` is the conjugacy class of `K` exactly when the subgroup
of the values at `x₀` of the stabilizer of `A` is conjugate to `K`. -/
theorem flatModuliStabilizerType_mk_eq_mk_iff {x₀ : ManifoldTotalSpace G P}
    {A : flatConnectionForms G P IB IG hβ} {K : Subgroup G} :
    flatModuliStabilizerType hβ x₀ (Quotient.mk'' A) = Quotient.mk'' K ↔
      ∃ g : G, (evalGaugeStabilizer A.val x₀).range = K.map (MulAut.conj g).toMonoidHom := by
  rw [flatModuliStabilizerType_mk, Quotient.eq'', MulAction.orbitRel_apply, mem_orbit_conjAct_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- **The stabilizer type does not depend on the point of the total space** within one connected
component of the base. -/
theorem flatModuliStabilizerType_eq (x₀ y : ManifoldTotalSpace G P)
    (hy : ManifoldTotalSpace.proj G P y ∈ connectedComponent (ManifoldTotalSpace.proj G P x₀)) :
    flatModuliStabilizerType (P := P) (IB := IB) hβ y = flatModuliStabilizerType hβ x₀ := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  funext c
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  obtain ⟨g, hg⟩ := ((mem_flatConnectionForms_iff hβ).1
    A.property).1.exists_range_evalGaugeStabilizer_eq_map_conj x₀ y hy
  rw [flatModuliStabilizerType_mk, flatModuliStabilizerType_mk]
  exact Quotient.sound' (mem_orbit_conjAct_iff.2 ⟨g, hg.symm⟩)

variable [PreconnectedSpace B] [FiniteDimensional ℝ EB] {b : B} {x₀ : ManifoldTotalSpace G P}
  (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)

/-- **The stabilizer type of a flat connection is the conjugacy class of the centralizer of its
holonomy representation.** -/
theorem flatModuliStabilizerType_mk_eq_mk_centralizer (A : flatConnectionForms G P IB IG hβ) :
    flatModuliStabilizerType hβ x₀ (Quotient.mk'' A) =
      Quotient.mk'' (Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A))) := by
  rw [flatModuliStabilizerType_mk, range_evalGaugeStabilizer_eq_centralizer_range_flatHolonomy]

omit hx₀ in
/-- **A smaller stabilizer has a different stabilizer type.** Let `G` be compact and the base
connected, and suppose that every gauge transformation fixing the flat connection `A` fixes `A'`.
Then `A` and `A'` have the same stabilizer type if and only if they have the same stabilizer: the
values at `x₀` of the stabilizers are closed subgroups of `G`, and a compact subgroup of a Lie group
is conjugate to no proper subgroup of itself. -/
theorem flatModuliStabilizerType_mk_eq_flatModuliStabilizerType_mk_iff_of_gaugeStabilizer_le
    [CompactSpace G] {A A' : flatConnectionForms G P IB IG hβ}
    (h : gaugeStabilizer A.val ≤ gaugeStabilizer A'.val) :
    flatModuliStabilizerType hβ x₀ (Quotient.mk'' A) =
        flatModuliStabilizerType hβ x₀ (Quotient.mk'' A') ↔
      gaugeStabilizer A.val = gaugeStabilizer A'.val := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have hA' := ((mem_flatConnectionForms_iff hβ).1 A'.property).1
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [flatModuliStabilizerType_mk hβ x₀ A', flatModuliStabilizerType_mk_eq_mk_iff] at ht
    obtain ⟨g, hg⟩ := ht
    have hle : (evalGaugeStabilizer A.val x₀).range ≤ (evalGaugeStabilizer A'.val x₀).range := by
      rintro _ ⟨u, rfl⟩
      exact ⟨⟨u, h u.property⟩, by simp⟩
    have hK : IsCompact ((evalGaugeStabilizer A'.val x₀).range : Set G) := by
      rw [hA'.range_evalGaugeStabilizer]
      exact (Set.isClosed_centralizer _).isCompact
    have heq := Lie.eq_of_le_of_map_conj_eq_map_conj (I := IG) hK hle (g := 1) (g' := g)
      (by simpa [MulAut.one_def] using hg)
    refine le_antisymm h fun u hu ↦ ?_
    obtain ⟨v, hv⟩ := heq.ge ⟨⟨u, hu⟩, rfl⟩
    have huv : (v : gaugeGroup G P IB IG) = u :=
      hA'.eq_of_mem_gaugeStabilizer_of_apply_eq (h v.property) hu (x₀ := x₀) (by simpa using hv)
    exact huv ▸ v.property
  · rw [flatModuliStabilizerType_mk, flatModuliStabilizerType_mk, range_evalGaugeStabilizer_eq_map,
      range_evalGaugeStabilizer_eq_map, ht]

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
