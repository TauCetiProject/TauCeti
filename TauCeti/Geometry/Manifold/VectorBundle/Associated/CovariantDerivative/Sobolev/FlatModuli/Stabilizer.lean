/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.StabilizerType
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.FlatModuli.Framed
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Gauge.Stabilizer

/-!
# Stabilizers and stabilizer types on the moduli space of Sobolev flat connections

Let `P` be a principal `G`-bundle over a compact connected manifold `M`, with an `Ad`-invariant
inner product on the Lie algebra of `G`, and let `dim M < 2 s`. The moduli space of smooth flat
connections is homeomorphic to the moduli space of weakly flat connections of class `H^s`
(`TauCeti.AssociatedBundle.flatModuliHomeomorphSobolevFlatModuli`). This file compares the isotropy
of the two gauge actions.

Let `Θ + a` be a weakly flat connection of class `H^s` and `y₀` a point of the total space. A gauge
function of class `H^(s + 1)` which fixes `Θ + a` is determined by its value at `y₀`. So the gauge
functions with value `1` at `y₀` act freely, and evaluation at `y₀` is an isomorphism from the
stabilizer of `Θ + a` in the Sobolev gauge group to a subgroup of `G`. This subgroup is the
centralizer of the holonomy representation of the framed class of `Θ + a`, as for smooth flat
connections. This holds for connections which are not smooth, because each of them is related to a
smooth flat connection by a gauge function of class `H^(s + 1)` with value `1` at `y₀`.

Consequently the homeomorphism between the moduli spaces preserves the **stabilizer type**, the
conjugacy class in `G` of the values at `y₀` of the stabilizer, and restricts to homeomorphisms
between the pieces of the two decompositions by stabilizer types. Under the holonomy homeomorphism
they are the orbit types of the conjugation action of `G` on the representations of `π₁(M)`.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevGaugeStabilizerEquivCentralizerRangeHolonomy`: evaluation as an
  isomorphism from the stabilizer of a weakly flat connection to the centralizer of its holonomy
  representation.
* `TauCeti.AssociatedBundle.sobolevFlatModuliStabilizerType`: the stabilizer type of a point of the
  moduli space of weakly flat connections.
* `TauCeti.AssociatedBundle.flatModuliStratumHomeomorphSobolevFlatModuliStratum`: the homeomorphism
  between the smooth and the Sobolev flat connections of a given stabilizer type, modulo gauge.

## Main results

* `TauCeti.AssociatedBundle.sobolevGaugeStabilizer_weaklyFlatConnectionsOfSmooth`: the Sobolev
  stabilizer of a smooth flat connection is its smooth stabilizer.
* `TauCeti.AssociatedBundle.eq_one_of_mem_sobolevGaugeStabilizer_of_apply_eq_one`,
  `TauCeti.AssociatedBundle.stabilizer_basedSobolevGaugeTransformationGroup_eq_bot`: the based
  Sobolev gauge group acts freely on weakly flat connections.
* `map_evalSobolevGauge_sobolevGaugeStabilizer_eq_centralizer_range_holonomy`, in the namespace
  `TauCeti.AssociatedBundle`: the values at `y₀` of the stabilizer form the centralizer of the
  holonomy representation.
* `TauCeti.AssociatedBundle.sobolevFlatModuliStabilizerType_mk_eq_mk_iff`: the class of `Θ + a` has
  the type of `K` exactly when the values at `y₀` of its stabilizer form a conjugate of `K`.
* `TauCeti.AssociatedBundle.sobolevFlatModuliStabilizerType_mk_eq_mk_centralizer`: the stabilizer
  type is the class of the centralizer of the holonomy representation.
* `TauCeti.AssociatedBundle.sobolevFlatModuliStabilizerType_flatModuliEquivSobolevFlatModuli`,
  `TauCeti.AssociatedBundle.sobolevFlatModuliStabilizerType_flatModuliHomeomorphSobolevFlatModuli`:
  the bijection and the homeomorphism between the smooth and the Sobolev moduli space preserve
  stabilizer types.
* `TauCeti.AssociatedBundle.orbitType_sobolevFlatModuliHolonomyHomeomorph`: the holonomy
  homeomorphism carries stabilizer types to orbit types of representations.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (the stabilizers of a flat connection and of its holonomy representation).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006v1, §2 (the free action of the
  based gauge group on Sobolev connections).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (isotropy groups of connections).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff Pointwise TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
  (y₀ : ManifoldTotalSpace G P)

/-! ### Smooth flat connections -/

/-- **The Sobolev stabilizer of a smooth flat connection is its smooth stabilizer**: the gauge
functions of class `H^(s + 1)` which fix it are the smooth gauge functions which fix it. -/
theorem sobolevGaugeStabilizer_weaklyFlatConnectionsOfSmooth
    (α : flatConnectionForms G P I₀ IG hβ) :
    sobolevGaugeStabilizer hΘ A B hs (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α).val =
      (gaugeStabilizer α.val).map (Subgroup.inclusion (gaugeGroup_le_sobolevGaugeGroup A _)) := by
  rw [coe_weaklyFlatConnectionsOfSmooth, sobolevGaugeStabilizer_ofContMDiffSection, add_sub_cancel]

/-- The values at `y₀` of the Sobolev stabilizer of a smooth flat connection are the values of its
smooth stabilizer. -/
theorem map_evalSobolevGauge_sobolevGaugeStabilizer_weaklyFlatConnectionsOfSmooth
    (α : flatConnectionForms G P I₀ IG hβ) :
    (sobolevGaugeStabilizer hΘ A B hs
      (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α).val).map (evalSobolevGauge A _ y₀) =
        (evalGaugeStabilizer α.val y₀).range := by
  rw [coe_weaklyFlatConnectionsOfSmooth,
    map_evalSobolevGauge_sobolevGaugeStabilizer_ofContMDiffSection, add_sub_cancel]

/-! ### Weakly flat connections -/

/-- A weakly flat connection is related to a smooth flat connection by a Sobolev gauge function with
value `1` at `y₀`. -/
private theorem exists_sobolevGaugeAction_smul_eq (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    ∃ u : sobolevGaugeGroup (P := P) A
        (hs.trans (by linarith) : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * (s + 1)),
      u.val y₀ = 1 ∧ ∃ α, weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α =
        sobolevGaugeAction hΘ A B hs u • a := by
  obtain ⟨⟨g, hg⟩, -, α, hα⟩ :=
    exists_based_smul_eq_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht y₀ a Filter.univ_mem
  obtain ⟨u, hu, rfl⟩ := (mem_basedSobolevGaugeTransformationGroup_iff hΘ A B).1 hg
  exact ⟨u, hu, α, hα⟩

/-- **A based gauge function of class `H^(s + 1)` which fixes a weakly flat connection is the
identity**, over a connected base. -/
theorem eq_one_of_mem_sobolevGaugeStabilizer_of_apply_eq_one [PreconnectedSpace M]
    {a : B.sobolevSpace s} (ha : a ∈ weaklyFlatConnections hβ hΘ A B C hs ht)
    {v : sobolevGaugeGroup (P := P) A
      (hs.trans (by linarith) : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * (s + 1))}
    (hv : v ∈ sobolevGaugeStabilizer hΘ A B hs a) {y₀ : ManifoldTotalSpace G P}
    (h : v.val y₀ = 1) : v = 1 := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  obtain ⟨u, hu, α, hα⟩ := exists_sobolevGaugeAction_smul_eq hβ hΘ A B C hs ht y₀ ⟨a, ha⟩
  have hv' : u * v * u⁻¹ ∈ sobolevGaugeStabilizer hΘ A B hs
      (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α).val := by
    rw [hα, coe_smul_weaklyFlatConnections, sobolevGaugeStabilizer_sobolevGaugeAction_apply]
    exact ⟨v, hv, rfl⟩
  rw [sobolevGaugeStabilizer_weaklyFlatConnectionsOfSmooth] at hv'
  obtain ⟨w, hw, hwv⟩ := hv'
  have hw₁ : w = 1 := ((mem_flatConnectionForms_iff hβ).1
    α.property).1.eq_one_of_mem_gaugeStabilizer_of_apply_eq_one hw (x₀ := y₀) <| by
      simpa [hu, h] using congrFun (congrArg Subtype.val hwv) y₀
  rw [hw₁, map_one] at hwv
  exact conj_eq_one_iff.1 hwv.symm

/-- **Evaluation at a point is injective on the stabilizer of a weakly flat connection**, over a
connected base. -/
theorem evalSobolevGauge_comp_subtype_injective [PreconnectedSpace M] {a : B.sobolevSpace s}
    (ha : a ∈ weaklyFlatConnections hβ hΘ A B C hs ht) :
    Function.Injective
      ((evalSobolevGauge A _ y₀).comp (sobolevGaugeStabilizer hΘ A B hs a).subtype) := by
  refine (injective_iff_map_eq_one _).2 fun v hv ↦ Subtype.ext ?_
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, evalSobolevGauge_apply] at hv
  exact eq_one_of_mem_sobolevGaugeStabilizer_of_apply_eq_one hβ hΘ A B C hs ht ha v.property hv

/-- **The based Sobolev gauge group acts freely on weakly flat connections**, over a connected
base. -/
theorem stabilizer_basedSobolevGaugeTransformationGroup_eq_bot [PreconnectedSpace M]
    (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    MulAction.stabilizer (basedSobolevGaugeTransformationGroup hΘ A B hs y₀) a = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g h ↦ Subtype.ext ?_
  obtain ⟨u, hu, hg⟩ := (mem_basedSobolevGaugeTransformationGroup_iff hΘ A B).1 g.property
  have hfix : (sobolevGaugeAction hΘ A B hs u).val a.val = a.val := by
    rw [← coe_smul_weaklyFlatConnections, hg, ← basedSobolevGaugeTransformationGroup_smul_def,
      MulAction.mem_stabilizer_iff.1 h]
  have hu₁ : u = 1 := eq_one_of_mem_sobolevGaugeStabilizer_of_apply_eq_one hβ hΘ A B C hs ht
    a.property ((mem_sobolevGaugeStabilizer_iff hΘ A B hs).2 hfix) hu
  rw [← hg, hu₁, map_one, Subgroup.coe_one]

/-! ### The stabilizer and the holonomy -/

section Holonomy

variable [PathConnectedSpace M] [ContinuousMul G] [LocallyPathConnectedSpace M]
  [SemilocallySimplyConnectedSpace M] {b₀ : M} {y₀}
  (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)

/-- **The stabilizer of a weakly flat connection and its holonomy**: over a connected base, the
values at `y₀` of the gauge functions of class `H^(s + 1)` which fix a weakly flat connection are
the elements of `G` which commute with the holonomy representation of its framed class. -/
theorem map_evalSobolevGauge_sobolevGaugeStabilizer_eq_centralizer_range_holonomy
    (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    (sobolevGaugeStabilizer hΘ A B hs a.val).map (evalSobolevGauge A _ y₀) =
      Subgroup.centralizer (range (framedSobolevFlatModuliHolonomyHomeomorph hβ hΘ A B C hs ht y₀
        hy₀ (Quotient.mk'' a)).val) := by
  obtain ⟨u, hu, α, hα⟩ := exists_sobolevGaugeAction_smul_eq hβ hΘ A B C hs ht y₀ a
  have hclass : (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α) :
      framedSobolevFlatModuli hβ hΘ A B C hs ht y₀) = Quotient.mk'' a :=
    Quotient.sound' (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨_, (mem_basedSobolevGaugeTransformationGroup_iff hΘ A B).2 ⟨u, hu, rfl⟩⟩, by
        rw [basedSobolevGaugeTransformationGroup_smul_def, hα]⟩))
  rw [← hclass, coe_framedSobolevFlatModuliHolonomyHomeomorph_mk,
    ← range_evalGaugeStabilizer_eq_centralizer_range_flatHolonomy hβ hy₀,
    ← map_evalSobolevGauge_sobolevGaugeStabilizer_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht,
    hα, coe_smul_weaklyFlatConnections, sobolevGaugeStabilizer_sobolevGaugeAction_apply]
  refine Eq.trans ?_ (Subgroup.map_map_conj _ (evalSobolevGauge A _ y₀) u).symm
  rw [evalSobolevGauge_apply, hu, map_one, MulAut.one_def, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_refl, Subgroup.map_id]

/-- **Evaluation at `y₀` identifies the stabilizer of a weakly flat connection with the centralizer
of its holonomy representation.** -/
def sobolevGaugeStabilizerEquivCentralizerRangeHolonomy
    (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    sobolevGaugeStabilizer hΘ A B hs a.val ≃*
      Subgroup.centralizer (range (framedSobolevFlatModuliHolonomyHomeomorph hβ hΘ A B C hs ht y₀
        hy₀ (Quotient.mk'' a)).val) :=
  (MonoidHom.ofInjective
    (evalSobolevGauge_comp_subtype_injective hβ hΘ A B C hs ht y₀ a.property)).trans
      (MulEquiv.subgroupCongr (by
        rw [MonoidHom.range_comp, Subgroup.range_subtype,
          map_evalSobolevGauge_sobolevGaugeStabilizer_eq_centralizer_range_holonomy]))

/-- The isomorphism onto the centralizer of the holonomy representation is evaluation at `y₀`. -/
@[simp]
theorem coe_sobolevGaugeStabilizerEquivCentralizerRangeHolonomy_apply
    (a : weaklyFlatConnections hβ hΘ A B C hs ht) (u : sobolevGaugeStabilizer hΘ A B hs a.val) :
    (sobolevGaugeStabilizerEquivCentralizerRangeHolonomy hβ hΘ A B C hs ht hy₀ a u : G) =
      u.val.val y₀ :=
  evalSobolevGauge_apply A _ y₀ u.val

/-- The gauge function fixing a weakly flat connection attached to an element `g` of the
centralizer of its holonomy representation takes the value `g` at `y₀`. -/
@[simp]
theorem sobolevGaugeStabilizerEquivCentralizerRangeHolonomy_symm_apply_apply
    (a : weaklyFlatConnections hβ hΘ A B C hs ht)
    (g : Subgroup.centralizer (range (framedSobolevFlatModuliHolonomyHomeomorph hβ hΘ A B C hs ht y₀
      hy₀ (Quotient.mk'' a)).val)) :
    ((sobolevGaugeStabilizerEquivCentralizerRangeHolonomy hβ hΘ A B C hs ht hy₀ a).symm g).val.val
      y₀ = g := by
  rw [← coe_sobolevGaugeStabilizerEquivCentralizerRangeHolonomy_apply hβ hΘ A B C hs ht hy₀,
    MulEquiv.apply_symm_apply]

end Holonomy

/-! ### Stabilizer types -/

/-- **The stabilizer type of a point of the moduli space of weakly flat connections** of class `H^s`
at a point `y₀` of the total space: for the class of `Θ + a`, the conjugacy class of the subgroup of
`G` of the values at `y₀` of the gauge functions of class `H^(s + 1)` which fix `Θ + a`. -/
def sobolevFlatModuliStabilizerType :
    sobolevFlatModuli hβ hΘ A B C hs ht → MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G) :=
  MulAction.orbitRelQuotientLift (fun a ↦ Quotient.mk''
    ((sobolevGaugeStabilizer hΘ A B hs a.val).map (evalSobolevGauge A _ y₀))) fun g a ↦ by
      obtain ⟨u, rfl⟩ := sobolevGaugeAction_surjective hΘ A B hs g
      refine Quotient.sound' (mem_orbit_conjAct_iff.2 ⟨evalSobolevGauge A _ y₀ u, ?_⟩)
      rw [coe_smul_weaklyFlatConnections, sobolevGaugeStabilizer_sobolevGaugeAction_apply]
      exact (Subgroup.map_map_conj _ (evalSobolevGauge A _ y₀) u).symm

/-- The stabilizer type of the class of `Θ + a` is the conjugacy class of the values at `y₀` of the
stabilizer of `Θ + a`. -/
@[simp]
theorem sobolevFlatModuliStabilizerType_mk (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a) =
      Quotient.mk'' ((sobolevGaugeStabilizer hΘ A B hs a.val).map (evalSobolevGauge A _ y₀)) :=
  MulAction.orbitRelQuotientLift_mk a

variable {y₀} in
/-- The stabilizer type of the class of `Θ + a` is the conjugacy class of `K` exactly when the
subgroup of the values at `y₀` of the stabilizer of `Θ + a` is conjugate to `K`. -/
theorem sobolevFlatModuliStabilizerType_mk_eq_mk_iff {a : weaklyFlatConnections hβ hΘ A B C hs ht}
    {K : Subgroup G} :
    sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a) = Quotient.mk'' K ↔
      ∃ g : G, (sobolevGaugeStabilizer hΘ A B hs a.val).map (evalSobolevGauge A _ y₀) =
        K.map (MulAut.conj g).toMonoidHom := by
  rw [sobolevFlatModuliStabilizerType_mk, Quotient.eq'', MulAction.orbitRel_apply,
    mem_orbit_conjAct_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- **The bijection between the smooth and the Sobolev moduli space of flat connections preserves
stabilizer types.** -/
@[simp]
theorem sobolevFlatModuliStabilizerType_flatModuliEquivSobolevFlatModuli
    (c : flatModuli G P I₀ IG hβ) :
    sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀
        (flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht c) =
      flatModuliStabilizerType hβ y₀ c := by
  obtain ⟨α, rfl⟩ := Quotient.mk''_surjective c
  rw [flatModuliEquivSobolevFlatModuli_mk, sobolevFlatModuliStabilizerType_mk,
    map_evalSobolevGauge_sobolevGaugeStabilizer_weaklyFlatConnectionsOfSmooth,
    flatModuliStabilizerType_mk]

/-- The stabilizer type of a weakly flat connection does not depend on the point of the total space
within one connected component of the base. -/
theorem sobolevFlatModuliStabilizerType_eq (y : ManifoldTotalSpace G P)
    (hy : ManifoldTotalSpace.proj G P y ∈ connectedComponent (ManifoldTotalSpace.proj G P y₀)) :
    sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y =
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ := by
  funext c
  obtain ⟨c, rfl⟩ := (flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht).surjective c
  rw [sobolevFlatModuliStabilizerType_flatModuliEquivSobolevFlatModuli,
    sobolevFlatModuliStabilizerType_flatModuliEquivSobolevFlatModuli,
    flatModuliStabilizerType_eq hβ y₀ y hy]

variable [PathConnectedSpace M]

/-- **The homeomorphism between the smooth and the Sobolev moduli space of flat connections
preserves stabilizer types.** -/
@[simp]
theorem sobolevFlatModuliStabilizerType_flatModuliHomeomorphSobolevFlatModuli
    (c : flatModuli G P I₀ IG hβ) :
    sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀
        (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht c) =
      flatModuliStabilizerType hβ y₀ c := by
  rw [← Homeomorph.coe_toEquiv, flatModuliHomeomorphSobolevFlatModuli_toEquiv,
    sobolevFlatModuliStabilizerType_flatModuliEquivSobolevFlatModuli]

/-- **The smooth and the Sobolev flat connections of stabilizer type `τ` have homeomorphic moduli
spaces**: the restriction of `flatModuliHomeomorphSobolevFlatModuli` to the points of stabilizer
type `τ`. -/
def flatModuliStratumHomeomorphSobolevFlatModuliStratum
    (τ : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) :
    {c : flatModuli G P I₀ IG hβ // flatModuliStabilizerType hβ y₀ c = τ} ≃ₜ
      {c : sobolevFlatModuli hβ hΘ A B C hs ht //
        sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ c = τ} :=
  (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht).subtype fun c ↦ by
    rw [sobolevFlatModuliStabilizerType_flatModuliHomeomorphSobolevFlatModuli]

/-- The homeomorphism of the points of stabilizer type `τ` is the restriction of
`flatModuliHomeomorphSobolevFlatModuli`. -/
@[simp]
theorem coe_flatModuliStratumHomeomorphSobolevFlatModuliStratum_apply
    (τ : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G))
    (c : {c : flatModuli G P I₀ IG hβ // flatModuliStabilizerType hβ y₀ c = τ}) :
    (flatModuliStratumHomeomorphSobolevFlatModuliStratum hβ hΘ A B C hs ht y₀ τ c).val =
      flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht c.val :=
  (rfl)

/-- The inverse homeomorphism of the points of stabilizer type `τ` is the restriction of the inverse
of `flatModuliHomeomorphSobolevFlatModuli`. -/
@[simp]
theorem coe_flatModuliStratumHomeomorphSobolevFlatModuliStratum_symm_apply
    (τ : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G))
    (c : {c : sobolevFlatModuli hβ hΘ A B C hs ht //
      sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ c = τ}) :
    ((flatModuliStratumHomeomorphSobolevFlatModuliStratum hβ hΘ A B C hs ht y₀ τ).symm c).val =
      (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht).symm c.val :=
  (rfl)

variable {y₀} in
/-- **The stabilizer type of a weakly flat connection is the conjugacy class of the centralizer of
its holonomy representation**, the representation of its framed class. The connection need not be
smooth. -/
theorem sobolevFlatModuliStabilizerType_mk_eq_mk_centralizer [ContinuousMul G]
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀) (a : weaklyFlatConnections hβ hΘ A B C hs ht) :
    sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ (Quotient.mk'' a) =
      Quotient.mk'' (Subgroup.centralizer (range (framedSobolevFlatModuliHolonomyHomeomorph hβ hΘ
        A B C hs ht y₀ hy₀ (Quotient.mk'' a)).val)) := by
  rw [sobolevFlatModuliStabilizerType_mk,
    map_evalSobolevGauge_sobolevGaugeStabilizer_eq_centralizer_range_holonomy]

/-- **The holonomy homeomorphism carries stabilizer types to orbit types of representations**: the
orbit type, under conjugation by `G`, of the holonomy class of a point of the Sobolev moduli space
is its stabilizer type, transported along the identification of `G` with the group `ConjAct G` which
acts on representations. -/
theorem orbitType_sobolevFlatModuliHolonomyHomeomorph [ContinuousMul G]
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀) (c : sobolevFlatModuli hβ hΘ A B C hs ht) :
    MulAction.orbitRel.Quotient.orbitType
        (sobolevFlatModuliHolonomyHomeomorph hβ hΘ A B C hs ht y₀ hy₀ c).val =
      (ConjAct.toConjAct (G := G)).orbitRelQuotientSubgroupEquiv
        (sobolevFlatModuliStabilizerType hβ hΘ A B C hs ht y₀ c) := by
  obtain ⟨c, rfl⟩ := (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht).surjective c
  obtain ⟨α, rfl⟩ := Quotient.mk''_surjective c
  rw [sobolevFlatModuliStabilizerType_flatModuliHomeomorphSobolevFlatModuli,
    ← orbitType_flatModuliHolonomy hβ hy₀, flatModuliHomeomorphSobolevFlatModuli_mk,
    coe_sobolevFlatModuliHolonomyHomeomorph_mk, flatModuliHolonomy_mk]

end TauCeti.AssociatedBundle
