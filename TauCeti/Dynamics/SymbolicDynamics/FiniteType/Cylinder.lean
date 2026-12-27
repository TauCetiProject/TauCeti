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
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# Cylinders of a one-sided subshift of finite type

The cylinder `TauCeti.sftCylinder x n` consists of the points of `sftOneSided A` that agree with `x`
on the first `n` coordinates. Over a discrete alphabet the cylinders around `x` are open and closed
and form a neighbourhood basis of `x` (`TauCeti.exists_sftCylinder_subset_of_mem_nhds`), and
agreement on the first `n` coordinates gives a basis of the uniformity of `sftOneSided A`
(`TauCeti.setOf_forall_lt_apply_eq_mem_uniformity`,
`TauCeti.exists_forall_lt_apply_eq_mem_of_mem_uniformity`).

The Bowen balls of the shift over `n` steps are compared with cylinders: they lie in the cylinder of
length `n` for every entourage finer than agreement at the coordinate `0`
(`TauCeti.ball_dynEntourage_subset_sftCylinder`), and contain the cylinder of length `n + c` for
every entourage coarser than agreement on the first `c` coordinates
(`TauCeti.sftCylinder_add_subset_ball_dynEntourage`).

Over a finite alphabet, a metric that defines the topology of `sftOneSided A`, for example
`θ ^ min {k | x k ≠ y k}`, defines its uniformity (`TauCeti.uniformSpace_eq_of_topology_eq`), so the
comparison applies to its small balls. In particular the shift is positively expansive for every
such metric (`TauCeti.exists_isPositivelyExpansive_sftShift`).
-/

public section

open Dynamics Filter Set
open scoped Topology Uniformity

namespace TauCeti

variable {α : Type*} {A : α → α → Bool} {x y : sftOneSided A} {m n : ℕ}

/-- The points of a one-sided subshift of finite type that agree with `x` on the first `n`
coordinates. -/
def sftCylinder (x : sftOneSided A) (n : ℕ) : Set (sftOneSided A) :=
  {y | ∀ k < n, y.val k = x.val k}

@[simp]
theorem mem_sftCylinder : y ∈ sftCylinder x n ↔ ∀ k < n, y.val k = x.val k :=
  Iff.rfl

theorem self_mem_sftCylinder (x : sftOneSided A) (n : ℕ) : x ∈ sftCylinder x n :=
  fun _ _ ↦ rfl

@[simp]
theorem sftCylinder_zero (x : sftOneSided A) : sftCylinder x 0 = univ := by
  ext
  simp

/-- Longer cylinders are smaller. -/
theorem sftCylinder_anti (x : sftOneSided A) : Antitone (sftCylinder x) :=
  fun _ _ hmn _ hy k hk ↦ hy k (hk.trans_le hmn)

/-- A cylinder contains at most one point of every fibre of the `n`-th iterate of the shift. -/
theorem injOn_sftShift_iterate_sftCylinder (x : sftOneSided A) (n : ℕ) :
    InjOn (sftShift A)^[n] (sftCylinder x n) := fun _ hy _ hz h ↦
  eq_of_sftShift_iterate_eq (fun k hk ↦ (hy k hk).trans (hz k hk).symm) h

/-- For a relation that implies agreement at the coordinate `0`, the Bowen balls over `n` steps lie
in the cylinders of length `n`. -/
theorem ball_dynEntourage_subset_sftCylinder {U : SetRel (sftOneSided A) (sftOneSided A)}
    (hU : ∀ p ∈ U, p.1.val 0 = p.2.val 0) (x : sftOneSided A) (n : ℕ) :
    (dynEntourage (sftShift A) U n).ball x ⊆ sftCylinder x n := fun y hy k hk ↦ by
  simpa using hU _ (mem_dynEntourage.1 (SetRel.mem_ball.1 hy) k hk)

/-- For a relation that holds between points agreeing on the first `c` coordinates, the Bowen balls
over `n` steps contain the cylinders of length `n + c`. -/
theorem sftCylinder_add_subset_ball_dynEntourage {U : SetRel (sftOneSided A) (sftOneSided A)}
    {c : ℕ} (hU : ∀ x y : sftOneSided A, (∀ k < c, x.val k = y.val k) → (x, y) ∈ U)
    (x : sftOneSided A) (n : ℕ) :
    sftCylinder x (n + c) ⊆ (dynEntourage (sftShift A) U n).ball x := fun y hy ↦
  SetRel.mem_ball.2 (mem_dynEntourage.2 fun k hk ↦ hU _ _ fun i hi ↦ by
    simpa using hy (k + i) (by omega))

section Topology

variable [TopologicalSpace α] [DiscreteTopology α]

/-- The cylinders of a one-sided subshift of finite type over a discrete alphabet are open and
closed. -/
theorem isClopen_sftCylinder (x : sftOneSided A) (n : ℕ) : IsClopen (sftCylinder x n) := by
  have h : sftCylinder x n = ⋂ k ∈ Iio n, {y : sftOneSided A | y.val k = x.val k} := by
    ext
    simp
  rw [h]
  exact (finite_Iio n).isClopen_biInter fun k _ ↦
    (isClopen_discrete {x.val k}).preimage ((continuous_apply k).comp continuous_subtypeVal)

theorem measurableSet_sftCylinder [MeasurableSpace (sftOneSided A)]
    [OpensMeasurableSpace (sftOneSided A)] (x : sftOneSided A) (n : ℕ) :
    MeasurableSet (sftCylinder x n) :=
  (isClopen_sftCylinder x n).1.measurableSet

/-- A real function on a one-sided subshift of finite type whose oscillation on the cylinders of
length `m` is at most `K θ ^ m` for a `θ < 1` is continuous. -/
theorem continuous_of_forall_abs_sub_le_mul_pow {f : sftOneSided A → ℝ} {K θ : ℝ} (hθ₁ : θ < 1)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      |f x - f y| ≤ K * θ ^ m) : Continuous f := by
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` the function is constant.
    refine continuous_of_const fun x y ↦ ?_
    have hK : K ≤ 0 := nonpos_of_mul_nonneg_left (by simpa using hf 1 x x fun _ _ ↦ rfl) hθ₀
    have h : |f x - f y| ≤ K := by simpa using hf 0 x y (by simp)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (h.trans hK))
  refine continuous_iff_continuousAt.2 fun x ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun m : ℕ ↦ K * θ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul K
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  filter_upwards [(isClopen_sftCylinder x m).2.mem_nhds (self_mem_sftCylinder x m)] with y hy
  exact (hf m y x hy).trans_lt hm

end Topology

section Uniformity

variable [UniformSpace α] [DiscreteUniformity α]

/-- Agreement on the first `n` coordinates is an entourage. -/
theorem setOf_forall_lt_apply_eq_mem_uniformity (n : ℕ) :
    {p : sftOneSided A × sftOneSided A | ∀ k < n, p.1.val k = p.2.val k} ∈
      𝓤 (sftOneSided A) := by
  rw [uniformity_subtype]
  exact preimage_mem_comap (Pi.hasBasis_uniformity_of_discreteUniformity.mem_of_mem (finite_Iio n))

/-- Every entourage contains agreement on the first `n` coordinates for some `n`. -/
theorem exists_forall_lt_apply_eq_mem_of_mem_uniformity
    {U : SetRel (sftOneSided A) (sftOneSided A)} (hU : U ∈ 𝓤 (sftOneSided A)) :
    ∃ n, ∀ x y : sftOneSided A, (∀ k < n, x.val k = y.val k) → (x, y) ∈ U := by
  rw [uniformity_subtype] at hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
  obtain ⟨S, hS, hSV⟩ := Pi.hasBasis_uniformity_of_discreteUniformity.mem_iff.1 hV
  obtain ⟨n, hn⟩ := hS.bddAbove
  exact ⟨n + 1, fun x y hxy ↦ hVU (hSV fun i hi ↦ hxy i (Nat.lt_succ_of_le (hn hi)))⟩

/-! ### Metrics -/

variable [Finite α] {d : MetricSpace (sftOneSided A)}

/-- A metric that defines the topology of `sftOneSided A` defines its uniformity. -/
theorem uniformSpace_eq_of_topology_eq
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    d.toUniformSpace = instUniformSpaceSubtype :=
  unique_uniformity_of_compact (t := instTopologicalSpaceSubtype) hd rfl

/-- For a metric that defines the topology, points at small distance have the same first symbol. -/
theorem exists_forall_dist_lt_imp_apply_zero_eq
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    ∃ ε > 0, ∀ x y : sftOneSided A, dist x y < ε → x.val 0 = y.val 0 := by
  have h := setOf_forall_lt_apply_eq_mem_uniformity (A := A) 1
  rw [← uniformSpace_eq_of_topology_eq hd] at h
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 h
  exact ⟨ε, hε, fun x y hxy ↦ h hxy 0 one_pos⟩

/-- For a metric that defines the topology, points that agree on sufficiently many coordinates are
close. -/
theorem exists_forall_lt_apply_eq_imp_dist_lt
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c, ∀ x y : sftOneSided A, (∀ k < c, x.val k = y.val k) → dist x y < ε := by
  have h : {p : sftOneSided A × sftOneSided A | dist p.1 p.2 < ε} ∈
      @uniformity _ d.toUniformSpace := Metric.dist_mem_uniformity hε
  rw [uniformSpace_eq_of_topology_eq hd] at h
  exact exists_forall_lt_apply_eq_mem_of_mem_uniformity h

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

end Uniformity

/-- The cylinders around a point form a neighbourhood basis. -/
theorem exists_sftCylinder_subset_of_mem_nhds [TopologicalSpace α] [DiscreteTopology α]
    {s : Set (sftOneSided A)} (hs : s ∈ 𝓝 x) :
    ∃ n, sftCylinder x n ⊆ s := by
  -- The proof uses the discrete uniformity of the alphabet, which defines its topology.
  obtain rfl : ‹TopologicalSpace α› = ⊥ := DiscreteTopology.eq_bot
  let : UniformSpace α := ⊥
  have : DiscreteUniformity α := ⟨rfl⟩
  obtain ⟨U, hU, hUs⟩ := UniformSpace.mem_nhds_iff.1 hs
  obtain ⟨n, hn⟩ := exists_forall_lt_apply_eq_mem_of_mem_uniformity hU
  exact ⟨n, fun y hy ↦ hUs (hn _ _ hy)⟩

end TauCeti
