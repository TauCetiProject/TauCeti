/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# Cylinders of a one-sided subshift of finite type

The cylinder `TauCeti.sftCylinder x n` consists of the points of `sftOneSided A` that agree with `x`
on the first `n` coordinates. It is the trace on the subshift of the cylinder `PiNat.cylinder` of
the space of all sequences (`TauCeti.sftCylinder_eq_preimage_cylinder`). Over a discrete alphabet
the cylinders around `x` are open and closed and form a neighbourhood basis of `x`
(`TauCeti.hasBasis_nhds_sftCylinder`), and agreement on the first `n` coordinates gives a basis of
the uniformity of `sftOneSided A` (`TauCeti.hasBasis_uniformity_sftOneSided`).

The Bowen balls of the shift over `n` steps are compared with cylinders: they lie in the cylinder of
length `n` for every entourage finer than agreement at the coordinate `0`
(`TauCeti.ball_dynEntourage_subset_sftCylinder`), and contain the cylinder of length `n + c` for
every entourage coarser than agreement on the first `c` coordinates
(`TauCeti.sftCylinder_add_subset_ball_dynEntourage`).

Over a finite alphabet, a uniformity that defines the topology of `sftOneSided A` is its uniformity
(`TauCeti.uniformSpace_sftOneSided_eq_of_topology_eq`), so agreement on the first `n` coordinates
is a basis of it (`TauCeti.hasBasis_uniformity_sftOneSided_of_topology_eq`). Hence the comparison
applies to the small balls of every metric that defines the topology, for example
`θ ^ min {k | x k ≠ y k}`. In particular the shift is positively expansive for every such metric
(`TauCeti.exists_isPositivelyExpansive_sftShift`).
-/

public section

open Dynamics Filter Set
open scoped Topology Uniformity

namespace TauCeti

variable {α : Type*} {A : α → α → Bool} {x y : sftOneSided A} {m n : ℕ}

/-- The points of a one-sided subshift of finite type that agree with `x` on the first `n`
coordinates. -/
def sftCylinder (x : sftOneSided A) (n : ℕ) : Set (sftOneSided A) :=
  Subtype.val ⁻¹' PiNat.cylinder x.val n

theorem sftCylinder_eq_preimage_cylinder (x : sftOneSided A) (n : ℕ) :
    sftCylinder x n = Subtype.val ⁻¹' PiNat.cylinder x.val n :=
  (rfl)

@[simp]
theorem mem_sftCylinder : y ∈ sftCylinder x n ↔ ∀ k < n, y.val k = x.val k := by
  rw [sftCylinder_eq_preimage_cylinder, mem_preimage, PiNat.mem_cylinder_iff]

theorem self_mem_sftCylinder (x : sftOneSided A) (n : ℕ) : x ∈ sftCylinder x n :=
  mem_sftCylinder.2 fun _ _ ↦ rfl

@[simp]
theorem sftCylinder_zero (x : sftOneSided A) : sftCylinder x 0 = univ := by
  rw [sftCylinder_eq_preimage_cylinder, PiNat.cylinder_zero, preimage_univ]

/-- A cylinder is determined by its length and any of its points, so two cylinders of the same
length are equal or disjoint. -/
theorem mem_sftCylinder_iff_eq : y ∈ sftCylinder x n ↔ sftCylinder y n = sftCylinder x n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ self_mem_sftCylinder y n⟩
  rw [sftCylinder_eq_preimage_cylinder, mem_preimage, PiNat.mem_cylinder_iff_eq] at h
  rw [sftCylinder_eq_preimage_cylinder, h, sftCylinder_eq_preimage_cylinder]

/-- Longer cylinders are smaller. -/
theorem sftCylinder_antitone (x : sftOneSided A) : Antitone (sftCylinder x) :=
  fun m n hmn ↦ by
    simp only [sftCylinder_eq_preimage_cylinder]
    exact preimage_mono (PiNat.cylinder_anti x.val hmn)

/-- A cylinder contains at most one point of every fibre of the `n`-th iterate of the shift. -/
theorem injOn_sftShift_iterate_sftCylinder (x : sftOneSided A) (n : ℕ) :
    InjOn (sftShift A)^[n] (sftCylinder x n) := fun _ hy _ hz h ↦
  eq_of_sftShift_iterate_eq (fun k hk ↦ (mem_sftCylinder.1 hy k hk).trans
    (mem_sftCylinder.1 hz k hk).symm) h

/-- For a relation that implies agreement at the coordinate `0`, the Bowen balls over `n` steps lie
in the cylinders of length `n`. -/
theorem ball_dynEntourage_subset_sftCylinder {U : SetRel (sftOneSided A) (sftOneSided A)}
    (hU : ∀ p ∈ U, p.1.val 0 = p.2.val 0) (x : sftOneSided A) (n : ℕ) :
    (dynEntourage (sftShift A) U n).ball x ⊆ sftCylinder x n := fun y hy ↦
  mem_sftCylinder.2 fun k hk ↦ by
    simpa using hU _ (mem_dynEntourage.1 (SetRel.mem_ball.1 hy) k hk)

/-- For a relation that holds between points agreeing on the first `c` coordinates, the Bowen balls
over `n` steps contain the cylinders of length `n + c`. -/
theorem sftCylinder_add_subset_ball_dynEntourage {U : SetRel (sftOneSided A) (sftOneSided A)}
    {c : ℕ} (hU : ∀ x y : sftOneSided A, (∀ k < c, x.val k = y.val k) → (x, y) ∈ U)
    (x : sftOneSided A) (n : ℕ) :
    sftCylinder x (n + c) ⊆ (dynEntourage (sftShift A) U n).ball x := fun y hy ↦
  SetRel.mem_ball.2 (mem_dynEntourage.2 fun k hk ↦ hU _ _ fun i hi ↦ by
    simpa using mem_sftCylinder.1 hy (k + i) (by omega))

/-- The cylinders of a one-sided subshift of finite type are measurable if the singletons of the
alphabet are. -/
theorem measurableSet_sftCylinder [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : sftOneSided A) (n : ℕ) : MeasurableSet (sftCylinder x n) := by
  rw [sftCylinder_eq_preimage_cylinder, PiNat.cylinder_eq_pi]
  exact measurable_subtypeVal
    (.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _)

section Topology

variable [TopologicalSpace α] [DiscreteTopology α]

/-- The cylinders of a one-sided subshift of finite type over a discrete alphabet are open and
closed. -/
theorem isClopen_sftCylinder (x : sftOneSided A) (n : ℕ) : IsClopen (sftCylinder x n) := by
  have h : IsClosed (PiNat.cylinder x.val n) := by
    rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi fun _ _ ↦ isClosed_discrete _
  rw [sftCylinder_eq_preimage_cylinder]
  exact IsClopen.preimage ⟨h, PiNat.isOpen_cylinder _ x.val n⟩ continuous_subtypeVal

end Topology

section Uniformity

variable [UniformSpace α] [DiscreteUniformity α]

/-- Agreement on the first `n` coordinates, for `n : ℕ`, is a basis of the uniformity of a one-sided
subshift of finite type over a discrete alphabet. -/
theorem hasBasis_uniformity_sftOneSided :
    (𝓤 (sftOneSided A)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ {p | ∀ k < n, p.1.val k = p.2.val k} := by
  rw [uniformity_subtype]
  refine (Pi.hasBasis_uniformity_of_discreteUniformity.comap _).to_hasBasis (fun S hS ↦ ?_)
    fun n _ ↦ ⟨Iio n, finite_Iio n, fun _ hp ↦ hp⟩
  obtain ⟨n, hn⟩ := hS.bddAbove
  exact ⟨n + 1, trivial, fun p hp i hi ↦ hp i (Nat.lt_succ_of_le (hn hi))⟩

/-- Over a finite alphabet, a uniformity that defines the topology of `sftOneSided A` is its
uniformity. -/
theorem uniformSpace_sftOneSided_eq_of_topology_eq [Finite α] {u : UniformSpace (sftOneSided A)}
    (hu : u.toTopologicalSpace = instTopologicalSpaceSubtype) : u = instUniformSpaceSubtype :=
  unique_uniformity_of_compact (t := instTopologicalSpaceSubtype) hu rfl

end Uniformity

section Metric

/-! ### Metrics -/

variable [TopologicalSpace α] [DiscreteTopology α]

/-- Over a finite discrete alphabet, agreement on the first `n` coordinates, for `n : ℕ`, is a basis
of every uniformity that defines the topology of the one-sided subshift of finite type. -/
theorem hasBasis_uniformity_sftOneSided_of_topology_eq [Finite α] {u : UniformSpace (sftOneSided A)}
    (hu : u.toTopologicalSpace = instTopologicalSpaceSubtype) :
    (𝓤[u]).HasBasis (fun _ : ℕ ↦ True) fun n ↦ {p | ∀ k < n, p.1.val k = p.2.val k} := by
  -- The proof uses the discrete uniformity of the alphabet, which defines its topology.
  obtain ⟨_, rfl, _⟩ := DiscreteTopology.exists_discreteUniformity α
  rw [uniformSpace_sftOneSided_eq_of_topology_eq hu]
  exact hasBasis_uniformity_sftOneSided

variable [Finite α] {d : PseudoMetricSpace (sftOneSided A)}

/-- For a metric that defines the topology, points at small distance have the same first symbol. -/
theorem exists_forall_dist_lt_imp_apply_zero_eq
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    ∃ ε > 0, ∀ x y : sftOneSided A, dist x y < ε → x.val 0 = y.val 0 := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1
    ((hasBasis_uniformity_sftOneSided_of_topology_eq hd).mem_of_mem (i := 1) trivial)
  exact ⟨ε, hε, fun x y hxy ↦ h hxy 0 one_pos⟩

/-- For a metric that defines the topology, points that agree on sufficiently many coordinates are
close. -/
theorem exists_forall_lt_apply_eq_imp_dist_lt
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c, ∀ x y : sftOneSided A, (∀ k < c, x.val k = y.val k) → dist x y < ε := by
  obtain ⟨c, -, hc⟩ := (hasBasis_uniformity_sftOneSided_of_topology_eq hd).mem_iff.1
    (Metric.dist_mem_uniformity hε)
  exact ⟨c, fun x y hxy ↦ hc (a := (x, y)) hxy⟩

/-- The shift of a one-sided subshift of finite type over a finite alphabet is positively expansive
for every metric that defines the topology. -/
theorem exists_isPositivelyExpansive_sftShift
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    ∃ δ > 0, IsPositivelyExpansive (sftShift A) δ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_dist_lt_imp_apply_zero_eq hd
  refine ⟨ε / 2, half_pos hε, isPositivelyExpansive_iff.2 fun x y hxy ↦ ?_⟩
  by_contra! hle
  refine hxy (Subtype.ext (funext fun n ↦ ?_))
  simpa using h _ _ ((hle n).trans_lt (half_lt_self hε))

end Metric

/-- The cylinders around a point form a neighbourhood basis. -/
theorem hasBasis_nhds_sftCylinder [TopologicalSpace α] [DiscreteTopology α] (x : sftOneSided A) :
    (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (sftCylinder x) := by
  -- The proof uses the discrete uniformity of the alphabet, which defines its topology.
  obtain ⟨_, rfl, _⟩ := DiscreteTopology.exists_discreteUniformity α
  exact (nhds_basis_uniformity hasBasis_uniformity_sftOneSided).congr (fun _ ↦ Iff.rfl)
    fun n _ ↦ Set.ext fun _ ↦ mem_sftCylinder.symm

end TauCeti
