/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.LocalBox
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Real split coordinates for an automorphism of a linear group

Embed the group in a normed algebra with finitely many real coordinates.
The automorphism scales displacements in these coordinates by positive
factors. The coordinates give both an intrinsic topology and quantitative
control on the change under multiplication.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MulAction

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [NormedRing E] [NormedAlgebra ℝ E]
  [Fintype ι] {D : G ≃ₜ* G}

/-- A group embedding with diagonal displacement coordinates. -/
structure SplitCoordinates (D : G ≃ₜ* G) (E ι : Type*) [NormedRing E] [NormedAlgebra ℝ E]
    [Fintype ι] where
  /-- The faithful representation. -/
  ρ : G →* E
  /-- The representation induces the topology on the group. -/
  embedding : Topology.IsEmbedding ρ
  /-- Real linear coordinates on the representation algebra. -/
  e : E ≃L[ℝ] (ι → ℝ)
  /-- The scale of each coordinate. -/
  scale : ι → ℝ
  /-- Each scale is positive. -/
  positive : ∀ i, 0 < scale i
  /-- The displacement coordinates diagonalize the automorphism. -/
  diagonal : ∀ (g : G) (i : ι), e (ρ (D g) - 1) i = scale i * e (ρ g - 1) i

namespace SplitCoordinates

variable (C : SplitCoordinates D E ι)

/-- The matrix of a displacement from the identity, in split coordinates. -/
noncomputable def coord (g : G) : ι → ℝ := C.e (C.ρ g - 1)

theorem coord_apply (g : G) : C.coord g = C.e (C.ρ g - 1) := rfl

@[simp] theorem coord_one : C.coord 1 = 0 := by simp [coord]

theorem isEmbedding_coord : Topology.IsEmbedding C.coord := by
  exact C.e.toHomeomorph.isEmbedding.comp
    ((Homeomorph.subRight (1 : E)).isEmbedding.comp C.embedding)

theorem continuous_coord : Continuous C.coord := C.isEmbedding_coord.continuous

theorem coord_iterate (n : ℕ) (g : G) (i : ι) :
    C.coord (D^[n] g) i = C.scale i ^ n * C.coord g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    exact C.diagonal _ _

/-- A small coordinate ball lies in any prescribed identity neighborhood. -/
theorem exists_coord_ball {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, ‖C.coord g‖ < δ → g ∈ U := by
  rw [C.isEmbedding_coord.isInducing.nhds_eq_comap, C.coord_one] at hU
  obtain ⟨s, hs, h⟩ := mem_comap.mp hU
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ, hδ, fun g hg ↦ h (ht (by simpa using hg))⟩

omit [TopologicalSpace G] in
private theorem square_growth {x : E} (hx : ‖x - 1‖ ≤ 1 / 2) :
    (3 / 2 : ℝ) * ‖x - 1‖ ≤ ‖x ^ 2 - 1‖ := by
  have he : (2 : ℝ) • (x - 1) = (x ^ 2 - 1) - (x - 1) * (x - 1) := by
    rw [two_smul]
    noncomm_ring
  have h := norm_sub_le (x ^ 2 - 1) ((x - 1) * (x - 1))
  rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  nlinarith [norm_mul_le (x - 1) (x - 1), norm_nonneg (x - 1)]

/-- Only the identity has all its powers within half a unit of the
identity in the representation algebra. -/
theorem eq_one_of_powers (g : G) (h : ∀ n : ℕ, ‖C.ρ (g ^ n) - 1‖ ≤ 1 / 2) : g = 1 := by
  have hpow (n : ℕ) : (3 / 2 : ℝ) ^ n * ‖C.ρ g - 1‖ ≤ ‖C.ρ (g ^ (2 ^ n)) - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ, pow_mul, map_pow]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (square_growth (h _))
  by_contra hn
  have hp : 0 < ‖C.ρ g - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun he ↦ hn (C.embedding.injective (he.trans
      (map_one C.ρ).symm)))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2 : ℝ) / ‖C.ρ g - 1‖)
    (by norm_num : (1 : ℝ) < 3 / 2)
  exact ((div_lt_iff₀ hp).mp hn).not_ge ((hpow n).trans (h _))

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- Around a point with discrete stabilizer there is a box with
compact displacement range and small split coordinates. -/
theorem exists_localBox {X : Type*} [MulAction G X]
    (z : X) [DiscreteTopology (MulAction.stabilizer G z)] :
    ∃ L : LocalBox G X, L.center = z ∧ L.K ∈ 𝓝 1 ∧ IsCompact L.U ∧
      ∀ g ∈ L.K, ‖C.coord g‖ ≤ 1 / 2 := by
  obtain ⟨M, hM, hm⟩ := exists_compact_mem_nhds (1 : G)
  have h₁ : {g : G | ‖C.ρ g - 1‖ ≤ 1 / 2} ∈ 𝓝 1 :=
    (C.embedding.continuous.sub continuous_const).norm.continuousAt.eventually
      (ge_mem_nhds (by simp))
  have h₂ : {g : G | ‖C.coord g‖ ≤ 1 / 2} ∈ 𝓝 1 :=
    C.continuous_coord.norm.continuousAt.eventually (ge_mem_nhds (by simp))
  obtain ⟨L, hz, hk, hu⟩ := LocalBox.exists_of_discrete z (inter_mem hm (inter_mem h₁ h₂))
    (fun g hg ↦ C.eq_one_of_powers g fun n ↦ (hg n).2.1)
  refine ⟨L, hz, hk, hM.of_isClosed_subset L.closed (hu.trans inter_subset_left), ?_⟩
  intro g hg
  have h : g / 1 ∈ L.U := L.small 1 (mem_of_mem_nhds hk) g hg
  rw [div_one] at h
  exact (hu h).2.2

end SplitCoordinates

end MulAction
