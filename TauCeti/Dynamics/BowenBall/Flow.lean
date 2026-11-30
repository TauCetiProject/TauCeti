/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Dynamics.BowenBall.Basic
public import TauCeti.Dynamics.TopologicalEntropy.Flow
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Dynamics.Flow.Basic

/-!
# Dynamical distances, Bowen balls, and two-sided sets for continuous flows

For a continuous real flow `ϕ : Flow ℝ X` on a pseudometric space `(X, d)`, the time-`t` dynamical
distance is

```text
d_t^ϕ(x, y) = sup_{s ∈ [0, t]} d(ϕ s x, ϕ s y)   (and d_t^ϕ = 0 for t < 0),
```

implemented by `Flow.dynDist`. The open and closed `(t, ε)`-Bowen balls `Flow.bowenBall` and
`Flow.closedBowenBall` coincide with the open and closed `ε`-balls of `Flow.dynDist` whenever
`ε > 0` (respectively `ε ≥ 0`), and with the balls of `Flow.flowBowenEntourage`.

We relate flow Bowen balls to the discrete-time Bowen balls of the time-`t` map `ϕ t`: for `0 ≤ t`,
the `(n * t)`-Bowen ball of `ϕ` is contained in the `n`-step Bowen ball of `ϕ t`, while uniform
control of `ϕ` over `[0, t]` yields the reverse inclusion for `n > 0` (automatically holding on any
compact space by uniform equicontinuity on `[0, t]`). Finally, `Flow.twoSidedBowenSet` defines
the two-sided `ε`-close orbit set of a flow, proves that it is closed (and compact when `X` is
compact), and relates it to `TauCeti.twoSidedBowenSet` of the time-`t` homeomorphism.

## Main definitions

* `Flow.dynDist`: the continuous-time dynamical distance over `[0, t]`.
* `Flow.bowenBall`, `Flow.closedBowenBall`: open and closed continuous-time `(t, ε)`-Bowen balls.
* `Flow.twoSidedBowenSet`: the two-sided `ε`-close orbit set of a continuous flow.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), 745–799.
-/

public section

open Dynamics Set Filter
open scoped Uniformity

namespace Flow

section DynDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The time-`t` dynamical distance for a continuous real flow `ϕ`: the supremum of
`dist (ϕ s x) (ϕ s y)` over `s ∈ [0, t]` (equal to `0` when `t < 0`). -/
noncomputable def dynDist (ϕ : Flow ℝ X) (t : ℝ) (x y : X) : ℝ :=
  sSup ((fun s ↦ dist (ϕ s x) (ϕ s y)) '' Icc 0 t)

/-- Unfolding lemma for `Flow.dynDist`. -/
theorem dynDist_def (ϕ : Flow ℝ X) (t : ℝ) (x y : X) :
    ϕ.dynDist t x y = sSup ((fun s ↦ dist (ϕ s x) (ϕ s y)) '' Icc 0 t) :=
  (rfl)

private theorem continuous_dist_eval (ϕ : Flow ℝ X) (x y : X) :
    Continuous fun s ↦ dist (ϕ s x) (ϕ s y) :=
  (ϕ.continuous_eval_const x).dist (ϕ.continuous_eval_const y)

private theorem bddAbove_image_dist (ϕ : Flow ℝ X) (t : ℝ) (x y : X) :
    BddAbove ((fun s ↦ dist (ϕ s x) (ϕ s y)) '' Icc 0 t) :=
  (isCompact_Icc.image (continuous_dist_eval ϕ x y)).bddAbove

private theorem exists_mem_Icc_dynDist_eq (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    ∃ s₀ ∈ Icc 0 t, ϕ.dynDist t x y = dist (ϕ s₀ x) (ϕ s₀ y) := by
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 ht⟩
    (continuous_dist_eval ϕ x y).continuousOn
  refine ⟨s₀, hs₀, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨_, ⟨0, left_mem_Icc.2 ht, rfl⟩⟩ fun _ ⟨_, hs, h⟩ ↦ h ▸ hmax hs
  · exact le_csSup (bddAbove_image_dist ϕ t x y) ⟨s₀, hs₀, rfl⟩

theorem dynDist_of_neg (ϕ : Flow ℝ X) {t : ℝ} (ht : t < 0) (x y : X) :
    ϕ.dynDist t x y = 0 := by
  simp [dynDist, Icc_eq_empty ht.not_ge]

@[simp]
theorem dynDist_zero (ϕ : Flow ℝ X) (x y : X) : ϕ.dynDist 0 x y = dist x y := by
  simp [dynDist]

theorem dynDist_nonneg (ϕ : Flow ℝ X) (t : ℝ) (x y : X) : 0 ≤ ϕ.dynDist t x y := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [dynDist_of_neg ϕ ht]
  · obtain ⟨s₀, _, hs₀⟩ := exists_mem_Icc_dynDist_eq ϕ ht x y
    rw [hs₀]
    exact dist_nonneg

@[simp]
theorem dynDist_self (ϕ : Flow ℝ X) (t : ℝ) (x : X) : ϕ.dynDist t x x = 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [dynDist_of_neg ϕ ht]
  · obtain ⟨s₀, _, hs₀⟩ := exists_mem_Icc_dynDist_eq ϕ ht x x
    simp [hs₀]

theorem dynDist_comm (ϕ : Flow ℝ X) (t : ℝ) (x y : X) : ϕ.dynDist t x y = ϕ.dynDist t y x := by
  simp only [dynDist, dist_comm]

theorem dynDist_le_iff_of_nonneg (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t) {x y : X} {ε : ℝ} :
    ϕ.dynDist t x y ≤ ε ↔ ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) ≤ ε := by
  rw [dynDist, csSup_le_iff (bddAbove_image_dist ϕ t x y) ⟨_, 0, left_mem_Icc.2 ht, rfl⟩]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem dynDist_le_iff (ϕ : Flow ℝ X) (t : ℝ) {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    ϕ.dynDist t x y ≤ ε ↔ ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) ≤ ε := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [dynDist_of_neg ϕ ht, Icc_eq_empty ht.not_ge, hε]
  · exact dynDist_le_iff_of_nonneg ϕ ht

theorem dynDist_lt_iff_of_nonneg (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t) {x y : X} {ε : ℝ} :
    ϕ.dynDist t x y < ε ↔ ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) < ε := by
  obtain ⟨s₀, hs₀, heq⟩ := exists_mem_Icc_dynDist_eq ϕ ht x y
  refine ⟨fun h s hs ↦ ?_, fun h ↦ heq ▸ h s₀ hs₀⟩
  calc dist (ϕ s x) (ϕ s y)
      ≤ ϕ.dynDist t x y := le_csSup (bddAbove_image_dist ϕ t x y) ⟨s, hs, rfl⟩
    _ < ε := h

theorem dynDist_lt_iff (ϕ : Flow ℝ X) (t : ℝ) {x y : X} {ε : ℝ} (hε : 0 < ε) :
    ϕ.dynDist t x y < ε ↔ ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) < ε := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [dynDist_of_neg ϕ ht, Icc_eq_empty ht.not_ge, hε]
  · exact dynDist_lt_iff_of_nonneg ϕ ht

theorem dist_apply_le_dynDist (ϕ : Flow ℝ X) {t s : ℝ} (hs : s ∈ Icc 0 t) (x y : X) :
    dist (ϕ s x) (ϕ s y) ≤ ϕ.dynDist t x y :=
  le_csSup (bddAbove_image_dist ϕ t x y) ⟨s, hs, rfl⟩

/-- Triangle inequality for the continuous-time dynamical distance. -/
theorem dynDist_triangle (ϕ : Flow ℝ X) (t : ℝ) (x y z : X) :
    ϕ.dynDist t x z ≤ ϕ.dynDist t x y + ϕ.dynDist t y z := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [dynDist_of_neg ϕ ht]
  · rw [dynDist_le_iff_of_nonneg ϕ ht]
    intro s hs
    exact (dist_triangle (ϕ s x) (ϕ s y) (ϕ s z)).trans
      (add_le_add (dist_apply_le_dynDist ϕ hs x y) (dist_apply_le_dynDist ϕ hs y z))

/-- Monotonicity of `Flow.dynDist` in the time horizon. -/
theorem dynDist_mono (ϕ : Flow ℝ X) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x y : X) :
    ϕ.dynDist t₁ x y ≤ ϕ.dynDist t₂ x y := by
  rcases lt_or_ge t₁ 0 with ht₁ | ht₁
  · rw [dynDist_of_neg ϕ ht₁]
    exact dynDist_nonneg ϕ t₂ x y
  · rw [dynDist_le_iff_of_nonneg ϕ ht₁]
    intro s hs
    exact dist_apply_le_dynDist ϕ ⟨hs.1, hs.2.trans ht⟩ x y

/-- On a metric space, `Flow.dynDist t` separates distinct points whenever `0 ≤ t`. -/
theorem dynDist_eq_zero_iff {X : Type*} [MetricSpace X] (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t)
    {x y : X} : ϕ.dynDist t x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h0 := dist_apply_le_dynDist ϕ (left_mem_Icc.2 ht) x y
    rw [map_zero_apply, map_zero_apply, h] at h0
    exact dist_le_zero.1 h0
  · rintro rfl
    exact dynDist_self ϕ t x

/-- The `n`-step dynamical distance of the time-`t` map `ϕ t` is bounded above by the
continuous-time dynamical distance over `[0, n * t]`. -/
theorem dynDist_apply_le_dynDist (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x y : X) :
    TauCeti.dynDist (ϕ t) n x y ≤ ϕ.dynDist (n * t) x y := by
  rw [TauCeti.dynDist_le_iff (ϕ.dynDist_nonneg _ _ _)]
  intro k hk
  rw [← ϕ.map_nsmul, nsmul_eq_mul]
  refine dist_apply_le_dynDist ϕ ⟨mul_nonneg k.cast_nonneg ht, ?_⟩ x y
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) ht

end DynDist

section BowenBall

variable {X : Type*} [PseudoMetricSpace X]

/-- The open `(t, ε)`-Bowen ball of a continuous flow `ϕ` around `x`: the points `y` with
`dist (ϕ s x) (ϕ s y) < ε` for all `s ∈ [0, t]`. -/
def bowenBall (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) : Set X :=
  {y | ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) < ε}

/-- The closed `(t, ε)`-Bowen ball of a continuous flow `ϕ` around `x`: the points `y` with
`dist (ϕ s x) (ϕ s y) ≤ ε` for all `s ∈ [0, t]`. -/
def closedBowenBall (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) : Set X :=
  {y | ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) ≤ ε}

/-- Membership characterization for `Flow.bowenBall`. -/
@[simp]
theorem mem_bowenBall_iff (ϕ : Flow ℝ X) {t : ℝ} {x y : X} {ε : ℝ} :
    y ∈ ϕ.bowenBall t x ε ↔ ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) < ε :=
  (Iff.rfl)

/-- Membership characterization for `Flow.closedBowenBall`. -/
@[simp]
theorem mem_closedBowenBall_iff (ϕ : Flow ℝ X) {t : ℝ} {x y : X} {ε : ℝ} :
    y ∈ ϕ.closedBowenBall t x ε ↔ ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) ≤ ε :=
  (Iff.rfl)

/-- For `ε > 0`, the open `(t, ε)`-Bowen ball is the open `ε`-ball of `ϕ.dynDist t`. -/
theorem bowenBall_eq_setOf_dynDist_lt (ϕ : Flow ℝ X) (t : ℝ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ϕ.bowenBall t x ε = {y | ϕ.dynDist t x y < ε} := by
  ext y
  exact (dynDist_lt_iff ϕ t hε).symm

theorem mem_bowenBall_iff_dynDist_lt (ϕ : Flow ℝ X) (t : ℝ) {x y : X} {ε : ℝ} (hε : 0 < ε) :
    y ∈ ϕ.bowenBall t x ε ↔ ϕ.dynDist t x y < ε :=
  (dynDist_lt_iff ϕ t hε).symm

/-- For `ε ≥ 0`, the closed `(t, ε)`-Bowen ball is the closed `ε`-ball of `ϕ.dynDist t`. -/
theorem closedBowenBall_eq_setOf_dynDist_le (ϕ : Flow ℝ X) (t : ℝ) (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    ϕ.closedBowenBall t x ε = {y | ϕ.dynDist t x y ≤ ε} := by
  ext y
  exact (dynDist_le_iff ϕ t hε).symm

theorem mem_closedBowenBall_iff_dynDist_le (ϕ : Flow ℝ X) (t : ℝ) {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    y ∈ ϕ.closedBowenBall t x ε ↔ ϕ.dynDist t x y ≤ ε :=
  (dynDist_le_iff ϕ t hε).symm

/-- The open `(t, ε)`-Bowen ball coincides with the ball of `ϕ.flowBowenEntourage`. -/
theorem bowenBall_eq_ball_flowBowenEntourage (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    ϕ.bowenBall t x ε = (ϕ.flowBowenEntourage {p | dist p.1 p.2 < ε} t).ball x := by
  ext y
  simp [bowenBall, dist_comm]

/-- The open `(t, ε)`-Bowen ball coincides with `.inv.ball x` of `ϕ.flowBowenEntourage`. -/
theorem bowenBall_eq_inv_ball_flowBowenEntourage (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    ϕ.bowenBall t x ε = (ϕ.flowBowenEntourage {p | dist p.1 p.2 < ε} t).inv.ball x := by
  ext y
  simp [bowenBall]

/-- The closed `(t, ε)`-Bowen ball coincides with the ball of `ϕ.flowBowenEntourage`. -/
theorem closedBowenBall_eq_ball_flowBowenEntourage (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    ϕ.closedBowenBall t x ε = (ϕ.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} t).ball x := by
  ext y
  simp [closedBowenBall, dist_comm]

/-- The closed `(t, ε)`-Bowen ball coincides with `.inv.ball x` of `ϕ.flowBowenEntourage`. -/
theorem closedBowenBall_eq_inv_ball_flowBowenEntourage (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    ϕ.closedBowenBall t x ε = (ϕ.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} t).inv.ball x := by
  ext y
  simp [closedBowenBall]

theorem bowenBall_of_neg (ϕ : Flow ℝ X) {t : ℝ} (ht : t < 0) (x : X) (ε : ℝ) :
    ϕ.bowenBall t x ε = univ := by
  ext y
  simp [bowenBall, Icc_eq_empty ht.not_ge]

theorem closedBowenBall_of_neg (ϕ : Flow ℝ X) {t : ℝ} (ht : t < 0) (x : X) (ε : ℝ) :
    ϕ.closedBowenBall t x ε = univ := by
  ext y
  simp [closedBowenBall, Icc_eq_empty ht.not_ge]

@[simp]
theorem bowenBall_zero (ϕ : Flow ℝ X) (x : X) (ε : ℝ) :
    ϕ.bowenBall 0 x ε = Metric.ball x ε := by
  ext y
  simp [bowenBall, Metric.mem_ball, dist_comm]

@[simp]
theorem closedBowenBall_zero (ϕ : Flow ℝ X) (x : X) (ε : ℝ) :
    ϕ.closedBowenBall 0 x ε = Metric.closedBall x ε := by
  ext y
  simp [closedBowenBall, Metric.mem_closedBall, dist_comm]

theorem self_mem_bowenBall (ϕ : Flow ℝ X) (t : ℝ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    x ∈ ϕ.bowenBall t x ε :=
  fun _ _ ↦ by simpa using hε

theorem self_mem_closedBowenBall (ϕ : Flow ℝ X) (t : ℝ) (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ ϕ.closedBowenBall t x ε :=
  fun _ _ ↦ by simpa using hε

theorem bowenBall_subset_closedBowenBall (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    ϕ.bowenBall t x ε ⊆ ϕ.closedBowenBall t x ε :=
  fun _ h s hs ↦ (h s hs).le

@[gcongr]
theorem bowenBall_mono_radius (ϕ : Flow ℝ X) (t : ℝ) (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ϕ.bowenBall t x ε₁ ⊆ ϕ.bowenBall t x ε₂ :=
  fun _ h s hs ↦ (h s hs).trans_le hε

@[gcongr]
theorem bowenBall_anti_time (ϕ : Flow ℝ X) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : X) (ε : ℝ) :
    ϕ.bowenBall t₂ x ε ⊆ ϕ.bowenBall t₁ x ε :=
  fun _ h s hs ↦ h s ⟨hs.1, hs.2.trans ht⟩

@[gcongr]
theorem closedBowenBall_mono_radius (ϕ : Flow ℝ X) (t : ℝ) (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ϕ.closedBowenBall t x ε₁ ⊆ ϕ.closedBowenBall t x ε₂ :=
  fun _ h s hs ↦ (h s hs).trans hε

@[gcongr]
theorem closedBowenBall_anti_time (ϕ : Flow ℝ X) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : X) (ε : ℝ) :
    ϕ.closedBowenBall t₂ x ε ⊆ ϕ.closedBowenBall t₁ x ε :=
  fun _ h s hs ↦ h s ⟨hs.1, hs.2.trans ht⟩

/-- Open `(t, ε)`-Bowen balls of a continuous flow are open. -/
theorem isOpen_bowenBall (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    IsOpen (ϕ.bowenBall t x ε) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hopen : IsOpen {p : ℝ × X | dist (ϕ p.1 x) (ϕ p.1 p.2) < ε} :=
    isOpen_lt (((ϕ.continuous_eval_const x).comp continuous_fst).dist
      (ϕ.continuous continuous_fst continuous_snd)) continuous_const
  have hsub : Icc 0 t ×ˢ {y} ⊆ {p : ℝ × X | dist (ϕ p.1 x) (ϕ p.1 p.2) < ε} := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact hy s hs
  obtain ⟨_, v, _, hvopen, hsu, hyv, huv⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact (Icc 0 t)) isCompact_singleton hopen hsub
  refine mem_nhds_iff.2 ⟨v, fun z hz s hs ↦ ?_, hvopen, hyv (mem_singleton y)⟩
  exact huv (mk_mem_prod (hsu hs) hz)

/-- Closed `(t, ε)`-Bowen balls of a continuous flow are closed. -/
theorem isClosed_closedBowenBall (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    IsClosed (ϕ.closedBowenBall t x ε) := by
  have hset : ϕ.closedBowenBall t x ε = ⋂ s ∈ Icc 0 t, {y | dist (ϕ s x) (ϕ s y) ≤ ε} := by
    ext y
    simp
  rw [hset]
  exact isClosed_biInter fun s _ ↦
    isClosed_le (continuous_const.dist (ϕ.continuous_toFun s)) continuous_const

/-- Closed `(t, ε)`-Bowen balls of a continuous flow on a compact space are compact. -/
theorem isCompact_closedBowenBall [CompactSpace X] (ϕ : Flow ℝ X) (t : ℝ) (x : X) (ε : ℝ) :
    IsCompact (ϕ.closedBowenBall t x ε) :=
  (isClosed_closedBowenBall ϕ t x ε).isCompact

/-- For `0 ≤ t`, the continuous-time `(n * t)`-Bowen ball of `ϕ` is contained in the `n`-step
Bowen ball of the time-`t` map `ϕ t`. -/
theorem bowenBall_mul_subset_bowenBall_apply (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (x : X) (ε : ℝ) :
    ϕ.bowenBall (n * t) x ε ⊆ TauCeti.bowenBall (ϕ t) n x ε := by
  intro y hy
  rw [TauCeti.mem_bowenBall_iff]
  intro k hk
  rw [← ϕ.map_nsmul, nsmul_eq_mul]
  exact hy (k * t) ⟨mul_nonneg k.cast_nonneg ht,
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) ht⟩

/-- For `0 ≤ t`, the closed continuous-time `(n * t)`-Bowen ball of `ϕ` is contained in the
closed `n`-step Bowen ball of the time-`t` map `ϕ t`. -/
theorem closedBowenBall_mul_subset_closedBowenBall_apply (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (x : X) (ε : ℝ) :
    ϕ.closedBowenBall (n * t) x ε ⊆ TauCeti.closedBowenBall (ϕ t) n x ε := by
  intro y hy
  rw [TauCeti.mem_closedBowenBall_iff]
  intro k hk
  rw [← ϕ.map_nsmul, nsmul_eq_mul]
  exact hy (k * t) ⟨mul_nonneg k.cast_nonneg ht,
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) ht⟩

private theorem exists_lt_sub_mul_mem_Icc (ϕ : Flow ℝ X) {t s : ℝ} (ht : 0 < t) {m : ℕ}
    (hs : s ∈ Icc 0 ((m + 1 : ℕ) * t)) :
    ∃ k < m + 1, s - k * t ∈ Icc 0 t ∧ ∀ z : X, ϕ (s - k * t) ((ϕ t)^[k] z) = ϕ s z := by
  let k := min ⌊s / t⌋₊ m
  have hk : k < m + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  have hkt : (k : ℝ) * t ≤ s := by
    refine (le_div_iff₀ ht).1 ?_
    exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (div_nonneg hs.1 ht.le))
  have hsk : s ≤ (k + 1 : ℝ) * t := by
    dsimp only [k]
    rcases le_total ⌊s / t⌋₊ m with h | h
    · rw [min_eq_left h]
      exact ((div_lt_iff₀ ht).1 (Nat.lt_floor_add_one (s / t))).le
    · rw [min_eq_right h, ← Nat.cast_one, ← Nat.cast_add]
      exact hs.2
  have hu : s - k * t ∈ Icc 0 t := ⟨sub_nonneg.2 hkt, by linarith⟩
  refine ⟨k, hk, hu, fun z ↦ ?_⟩
  rw [← ϕ.map_nsmul, nsmul_eq_mul, ← ϕ.map_add, sub_add_cancel]

/-- If `δ`-close points remain `ε`-close under `ϕ u` for all `u ∈ [0, t]`, then for `n > 0` the
`(n, δ)`-Bowen ball of `ϕ t` is contained in the `(n * t, ε)`-Bowen ball of `ϕ`. -/
theorem bowenBall_apply_subset_bowenBall_mul (ϕ : Flow ℝ X) {t δ ε : ℝ} (ht : 0 ≤ t)
    (hδ : ∀ y z, dist y z < δ → ∀ u ∈ Icc 0 t, dist (ϕ u y) (ϕ u z) < ε) {n : ℕ} (hn : 0 < n)
    (x : X) :
    TauCeti.bowenBall (ϕ t) n x δ ⊆ ϕ.bowenBall (n * t) x ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro y hy s hs
  rw [TauCeti.mem_bowenBall_iff] at hy
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
    subst hs0
    have hxy : dist x y < δ := by simpa using hy 0 hn
    exact hδ x y hxy 0 ⟨le_rfl, le_rfl⟩
  · obtain ⟨k, hk, hu, hflow⟩ := exists_lt_sub_mul_mem_Icc ϕ ht' hs
    rw [← hflow x, ← hflow y]
    exact hδ _ _ (hy k hk) _ hu

/-- Closed-ball analogue of `bowenBall_apply_subset_bowenBall_mul`. -/
theorem closedBowenBall_apply_subset_closedBowenBall_mul (ϕ : Flow ℝ X) {t δ ε : ℝ} (ht : 0 ≤ t)
    (hδ : ∀ y z, dist y z ≤ δ → ∀ u ∈ Icc 0 t, dist (ϕ u y) (ϕ u z) ≤ ε) {n : ℕ} (hn : 0 < n)
    (x : X) :
    TauCeti.closedBowenBall (ϕ t) n x δ ⊆ ϕ.closedBowenBall (n * t) x ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro y hy s hs
  rw [TauCeti.mem_closedBowenBall_iff] at hy
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
    subst hs0
    have hxy : dist x y ≤ δ := by simpa using hy 0 hn
    exact hδ x y hxy 0 ⟨le_rfl, le_rfl⟩
  · obtain ⟨k, hk, hu, hflow⟩ := exists_lt_sub_mul_mem_Icc ϕ ht' hs
    rw [← hflow x, ← hflow y]
    exact hδ _ _ (hy k hk) _ hu

/-- On a compact space, for every `t ≥ 0` and `ε > 0`, there is `δ > 0` such that for all `n > 0`
and `x : X`, `TauCeti.bowenBall (ϕ t) n x δ ⊆ ϕ.bowenBall (n * t) x ε`. -/
theorem exists_pos_bowenBall_apply_subset_bowenBall_mul [CompactSpace X] (ϕ : Flow ℝ X)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (x : X), 0 < n →
      TauCeti.bowenBall (ϕ t) n x δ ⊆ ϕ.bowenBall (n * t) x ε := by
  obtain ⟨V, hV, hVU⟩ := TauCeti.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact ϕ
    (isCompact_Icc : IsCompact (Icc 0 t)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.1 hV
  refine ⟨δ, hδ, fun n x hn ↦ ?_⟩
  exact bowenBall_apply_subset_bowenBall_mul ϕ ht (fun y z hyz u hu ↦ hVU y z (hδV hyz) u hu) hn x

/-- On a compact space, for every `t ≥ 0` and `ε > 0`, there is `δ > 0` such that for all `n > 0`
and `x : X`, `TauCeti.closedBowenBall (ϕ t) n x δ ⊆ ϕ.closedBowenBall (n * t) x ε`. -/
theorem exists_pos_closedBowenBall_apply_subset_closedBowenBall_mul [CompactSpace X] (ϕ : Flow ℝ X)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (x : X), 0 < n →
      TauCeti.closedBowenBall (ϕ t) n x δ ⊆ ϕ.closedBowenBall (n * t) x ε := by
  obtain ⟨V, hV, hVU⟩ := TauCeti.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact ϕ
    (isCompact_Icc : IsCompact (Icc 0 t)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.1 hV
  refine ⟨δ / 2, half_pos hδ, fun n x hn ↦ ?_⟩
  refine closedBowenBall_apply_subset_closedBowenBall_mul ϕ ht (fun y z hyz u hu ↦ ?_) hn x
  exact (hVU y z (hδV (hyz.trans_lt (half_lt_self hδ))) u hu).le

end BowenBall

section TwoSided

variable {X : Type*} [PseudoMetricSpace X]

/-- The two-sided set `Γ_ε^ϕ(x)` of a continuous flow `ϕ`: all points whose full `ℝ`-orbit stays
within distance `ε` of that of `x`. -/
def twoSidedBowenSet (ϕ : Flow ℝ X) (x : X) (ε : ℝ) : Set X :=
  {y | ∀ t : ℝ, dist (ϕ t x) (ϕ t y) ≤ ε}

/-- Membership characterization for `Flow.twoSidedBowenSet`. -/
@[simp]
theorem mem_twoSidedBowenSet_iff (ϕ : Flow ℝ X) {x y : X} {ε : ℝ} :
    y ∈ ϕ.twoSidedBowenSet x ε ↔ ∀ t : ℝ, dist (ϕ t x) (ϕ t y) ≤ ε :=
  (Iff.rfl)

theorem self_mem_twoSidedBowenSet (ϕ : Flow ℝ X) (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ ϕ.twoSidedBowenSet x ε :=
  fun _ ↦ by simpa using hε

@[gcongr]
theorem twoSidedBowenSet_mono_radius (ϕ : Flow ℝ X) (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ϕ.twoSidedBowenSet x ε₁ ⊆ ϕ.twoSidedBowenSet x ε₂ :=
  fun _ h t ↦ (h t).trans hε

/-- `ϕ.twoSidedBowenSet x ε` is the intersection over `n : ℕ` of the preimages under
`ϕ (-(n : ℝ))` of `ϕ.closedBowenBall (2 * n) (ϕ (-(n : ℝ)) x) ε`. -/
theorem twoSidedBowenSet_eq_iInter_preimage_closedBowenBall (ϕ : Flow ℝ X) (x : X) (ε : ℝ) :
    ϕ.twoSidedBowenSet x ε =
      ⋂ n : ℕ, (ϕ (-(n : ℝ))) ⁻¹' ϕ.closedBowenBall (2 * n) (ϕ (-(n : ℝ)) x) ε := by
  ext y
  simp only [mem_twoSidedBowenSet_iff, mem_iInter, mem_preimage, mem_closedBowenBall_iff]
  constructor
  · intro h n s _
    rw [← ϕ.map_add, ← ϕ.map_add]
    exact h _
  · intro h t
    set n : ℕ := ⌈|t|⌉₊
    have hn : |t| ≤ n := Nat.le_ceil |t|
    have htn : -(n : ℝ) ≤ t ∧ t ≤ n := abs_le.1 hn
    have hs : t + n ∈ Icc 0 (2 * (n : ℝ)) := ⟨by linarith, by linarith⟩
    have hspec := h n (t + n) hs
    rw [← ϕ.map_add, ← ϕ.map_add, add_neg_cancel_right] at hspec
    exact hspec

/-- `ϕ.twoSidedBowenSet x ε` is the intersection over `n : ℕ` of
`(ϕ (n : ℝ)) '' ϕ.closedBowenBall (2 * n) (ϕ (-(n : ℝ)) x) ε`. -/
theorem twoSidedBowenSet_eq_iInter_image_closedBowenBall (ϕ : Flow ℝ X) (x : X) (ε : ℝ) :
    ϕ.twoSidedBowenSet x ε =
      ⋂ n : ℕ, (ϕ (n : ℝ)) '' ϕ.closedBowenBall (2 * n) (ϕ (-(n : ℝ)) x) ε := by
  rw [twoSidedBowenSet_eq_iInter_preimage_closedBowenBall]
  refine iInter_congr fun n ↦ ?_
  ext y
  simp only [mem_preimage, mem_image]
  exact ⟨fun hy ↦ ⟨ϕ (-(n : ℝ)) y, hy, ϕ.map_apply_map_neg _ _⟩,
    fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by simpa only [map_neg_apply_map] using hz⟩

/-- Two-sided sets of a continuous flow are closed. -/
theorem isClosed_twoSidedBowenSet (ϕ : Flow ℝ X) (x : X) (ε : ℝ) :
    IsClosed (ϕ.twoSidedBowenSet x ε) := by
  have hset : ϕ.twoSidedBowenSet x ε = ⋂ t : ℝ, {y | dist (ϕ t x) (ϕ t y) ≤ ε} := by
    ext y
    simp
  rw [hset]
  exact isClosed_iInter fun t ↦
    isClosed_le (continuous_const.dist (ϕ.continuous_toFun t)) continuous_const

/-- Two-sided sets of a continuous flow on a compact space are compact. -/
theorem isCompact_twoSidedBowenSet [CompactSpace X] (ϕ : Flow ℝ X) (x : X) (ε : ℝ) :
    IsCompact (ϕ.twoSidedBowenSet x ε) :=
  (isClosed_twoSidedBowenSet ϕ x ε).isCompact

/-- The two-sided set of `ϕ` is contained in the two-sided set of every time-`t` homeomorphism
`ϕ.toHomeomorph t`. -/
theorem twoSidedBowenSet_subset_twoSidedBowenSet_toHomeomorph (ϕ : Flow ℝ X) (t : ℝ) (x : X)
    (ε : ℝ) :
    ϕ.twoSidedBowenSet x ε ⊆ TauCeti.twoSidedBowenSet (ϕ.toHomeomorph t).toEquiv x ε := by
  intro y hy
  rw [TauCeti.mem_twoSidedBowenSet_iff]
  intro k
  have hinv : (ϕ.toHomeomorph t)⁻¹ = ϕ.toHomeomorph (-t) := by
    refine inv_eq_of_mul_eq_one_right ?_
    ext w
    exact ϕ.map_apply_map_neg t w
  have hpow (z : X) : (((ϕ.toHomeomorph t).toEquiv ^ k) z) = ϕ (k * t) z := by
    rw [← Homeomorph.coe_zpow]
    induction k using Int.induction_on with
    | zero => simp [ϕ.map_zero_apply]
    | succ n _ =>
      rw [← Nat.cast_add_one, zpow_natCast, Homeomorph.coe_pow, ϕ.coe_toHomeomorph,
        ← ϕ.map_nsmul, nsmul_eq_mul]
      push_cast
      rfl
    | pred n _ =>
      have hneg : (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hneg, zpow_neg, zpow_natCast, ← inv_pow, hinv, Homeomorph.coe_pow, ϕ.coe_toHomeomorph,
        ← ϕ.map_nsmul, nsmul_eq_mul]
      push_cast
      ring_nf
  rw [hpow x, hpow y]
  exact hy _

end TwoSided

end Flow
