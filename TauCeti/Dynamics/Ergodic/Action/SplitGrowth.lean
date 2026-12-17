/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.SplitCoordinates

/-!
# Growth of split displacements

Bounded trajectories converge to their neutral coordinates. On the
contracting subgroup the neutral coordinates also vanish. Finitely many
scales give one geometric rate of contraction on the entire subgroup.
-/

public section

open Set Filter
open scoped Topology

namespace MulAction.SplitCoordinates

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [NormedRing E] [NormedAlgebra ℝ E]
  [Fintype ι] {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

theorem norm_coord_iterate (n : ℕ) (g : G) (i : ι) :
    ‖C.coord (D^[n] g) i‖ = C.scale i ^ n * ‖C.coord g i‖ := by
  rw [C.coord_iterate, norm_mul, Real.norm_of_nonneg (pow_nonneg (C.positive i).le n)]

include C in
/-- In a compact set, expanding coordinates vanish and only neutral
coordinates remain in the limit. -/
theorem tendsto_of_compact {U : Set G} (hU : IsCompact U)
    (g : G) (h : ∀ n : ℕ, D^[n] g ∈ U) :
    ∃ c, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 c) := by
  let z (i : ι) := if C.scale i < 1 then 0 else C.coord g i
  have ht : Tendsto (fun n ↦ C.coord (D^[n] g)) atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    simp_rw [C.coord_iterate]
    rcases lt_trichotomy (C.scale i) 1 with hi | hi | hi
    · simpa [z, hi] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (C.positive i).le hi).mul_const (C.coord g i)
    · simp [z, hi]
    · have hz : C.coord g i = 0 := by
        by_contra hne
        obtain ⟨M, hM⟩ := hU.exists_bound_of_continuousOn C.continuous_coord.continuousOn
        have hp := norm_pos_iff.mpr hne
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ‖C.coord g i‖) hi
        rw [div_lt_iff₀ hp, ← C.norm_coord_iterate] at hn
        exact hn.not_ge ((norm_le_pi_norm _ _).trans (hM _ (h n)))
      simp [hz, z]
  have hz : z ∈ C.coord '' U := (hU.image C.continuous_coord).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun n ↦ mem_image_of_mem _ (h n))
  obtain ⟨c, _, he⟩ := hz
  rw [← he] at ht
  exact ⟨c, C.isEmbedding_coord.tendsto_nhds_iff.mpr ht⟩

/-- The contracting group is defined by zero neutral and expanding coordinates. -/
theorem contracting_iff (g : G) :
    Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1) ↔
      ∀ i, 1 ≤ C.scale i → C.coord g i = 0 := by
  rw [C.isEmbedding_coord.tendsto_nhds_iff, C.coord_one, tendsto_pi_nhds]
  constructor
  · intro h i hi
    have ht : Tendsto (fun n ↦ ‖C.coord (D^[n] g) i‖) atTop (𝓝 0) := by
      simpa using (h i).norm
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n ↦ by
      rw [C.norm_coord_iterate]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hi)
  · intro h i
    simp only [Function.comp_apply, Pi.zero_apply, C.coord_iterate]
    rcases lt_or_ge (C.scale i) 1 with hi | hi
    · simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (C.positive i).le hi).mul_const (C.coord g i)
    · simp [h i hi]

/-- One exponential rate works for every contracting displacement. -/
theorem exists_rate :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ g : G, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1) →
      ∀ n : ℕ, ‖C.coord (D^[n] g)‖ ≤ a ^ n * ‖C.coord g‖ := by
  have h : ∀ᶠ a : ℝ in 𝓝[<] 1, ∀ i : ι, C.scale i < 1 → C.scale i ≤ a := by
    rw [eventually_all]
    intro i
    by_cases hi : C.scale i < 1
    · exact (eventually_ge_nhds hi).filter_mono nhdsWithin_le_nhds |>.mono fun _ he _ ↦ he
    · exact Eventually.of_forall fun _ hlt ↦ (hi hlt).elim
  have hpos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 :=
    ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨a, ⟨ha, ha1⟩, hall⟩ := (hpos.and h).exists
  refine ⟨a, ha, ha1, fun g hg n ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [C.norm_coord_iterate]
  rcases lt_or_ge (C.scale i) 1 with hi | hi
  · exact mul_le_mul (pow_le_pow_left₀ (C.positive i).le (hall i hi) n)
      (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)
  · rw [(C.contracting_iff g).mp hg i hi, norm_zero, mul_zero]
    positivity

/-- Any common upper bound on the scales controls all forward iterates. -/
theorem norm_iterate_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, C.scale i ≤ b)
    (n : ℕ) (g : G) : ‖C.coord (D^[n] g)‖ ≤ b ^ n * ‖C.coord g‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [C.norm_coord_iterate]
  exact mul_le_mul (pow_le_pow_left₀ (C.positive i).le (h i) n)
    (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)

end MulAction.SplitCoordinates
