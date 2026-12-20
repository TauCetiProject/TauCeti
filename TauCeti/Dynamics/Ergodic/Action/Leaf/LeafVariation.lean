/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.BoxCoordinates
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Coordinates

/-!
# Geometric variation in local coordinates

Use the uniform contraction rate on the stable group and the compact
set of representatives. The same geometric rate controls translation
in every coordinate of the local box.
-/

public section

open TauCeti MeasureTheory Set Filter MulAction
open scoped Topology

namespace TauCeti.SplitCoordinates

variable {G E ι X V : Type*} [Group G] [TopologicalSpace G]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] [MeasurableSpace X]
  [Group V] [TopologicalSpace V] [MulAction V X] [MulAction G X]
  {μ : Measure X} {A : ExpandingAction μ V} {F : FullStableAction A G}
  (C : SplitCoordinates F.D E ι) (L : LocalBox G X) {a : ℝ}

/-- All stable displacements contract at rate `a` in the split coordinates. -/
def HasRate (a : ℝ) : Prop :=
  ∀ g : G, Tendsto (fun n ↦ F.D^[n] g) atTop (𝓝 1) →
    ∀ n : ℕ, ‖C.coord (F.D^[n] g)‖ ≤ a ^ n * ‖C.coord g‖

theorem hasRate_iff (a : ℝ) :
    C.HasRate a ↔
      ∀ g : G, Tendsto (fun n ↦ F.D^[n] g) atTop (𝓝 1) →
        ∀ n : ℕ, ‖C.coord (F.D^[n] g)‖ ≤ a ^ n * ‖C.coord g‖ := Iff.rfl

/-- Small stable displacements stay in the requested neighborhood, and
the local representative varies geometrically whenever both points
are inside the box. -/
theorem eventually_variation (ha : 0 < a) (ha1 : a < 1) (h : C.HasRate a)
    {U : Set G} (hU : U ∈ 𝓝 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : V in 𝓝 1, ∀ n : ℕ, F.ι (A.D.symm^[n] v) ∈ U ∧
      ∀ x ∈ L.domain, A.D.symm^[n] v • x ∈ L.domain →
        ‖C.coord (L.lift (A.D.symm^[n] v • x)) - C.coord (L.lift x)‖ < ε * a ^ n := by
  obtain ⟨δ, hδ, hball⟩ := C.exists_coord_ball (inter_mem hU L.U_mem_nhds)
  obtain ⟨M, hM, hmul⟩ := C.exists_norm_coord_mul_sub_le L.isCompact_K
  have ht := (C.continuous_coord.comp F.closed.continuous).norm.tendsto 1
  have hsmall : ∀ᶠ v : V in 𝓝 1, ‖C.coord (F.ι v)‖ < min δ (ε / M) :=
    ht.eventually_lt_const (by simpa using lt_min hδ (div_pos hε hM))
  filter_upwards [hsmall] with v hv
  intro n
  have hcon : ‖C.coord (F.ι (A.D.symm^[n] v))‖ ≤ a ^ n * ‖C.coord (F.ι v)‖ := by
    rw [← F.commute_iterate]
    exact (C.hasRate_iff _).mp h _ (F.contracting v) n
  have hmem := hball _ ((hcon.trans
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le ha1.le))).trans_lt
      (lt_min_iff.mp hv).1)
  refine ⟨hmem.1, ?_⟩
  intro x hx hy
  have he : L.lift (A.D.symm^[n] v • x) = F.ι (A.D.symm^[n] v) * L.lift x :=
    ((eq_div_iff_mul_eq').mp (L.eq_div_lift hx hy hmem.2 (F.action _ _))).symm
  rw [he]
  have hb := hmul _ (L.lift_spec hx).1 (F.ι (A.D.symm^[n] v)) 1
  rw [one_mul, C.coord_one, sub_zero] at hb
  refine hb.trans_lt ?_
  calc
    _ ≤ M * (a ^ n * ‖C.coord (F.ι v)‖) := mul_le_mul_of_nonneg_left hcon hM.le
    _ = ‖C.coord (F.ι v)‖ * M * a ^ n := by ring
    _ < _ := mul_lt_mul_of_pos_right ((lt_div_iff₀ hM).mp (lt_min_iff.mp hv).2)
      (pow_pos ha n)

/-- Every scalar coordinate has geometrically decreasing variation
along the contracting leaves inside the box. -/
theorem stableCoordinateOn_scalar (ha : 0 < a) (ha1 : a < 1) (h : C.HasRate a) (i : ι) :
    StableCoordinateOn A a L.domain (C.scalar L i) := by
  rw [stableCoordinateOn_iff]
  intro ε hε
  filter_upwards [C.eventually_variation L ha ha1 h univ_mem hε] with v hv
  intro j x hx hy
  rw [C.scalar_sub, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans_lt ((hv j).2 _ hx hy)

end TauCeti.SplitCoordinates
