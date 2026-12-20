/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Hyperplane

/-!
# The associated zonoid of a stationary hyperplane process

The associated zonoid `Π` of a stationary hyperplane process with intensity `γ ≥ 0` and
directional law `φ` is the convex body whose support function is

  `h_Π(u) = (γ / 2) ∫ |⟪u, v⟫| φ(dv)`,

half the mean number of hyperplanes that hit the segment from `0` to `u`. It is defined here as
the set `{x | ∀ u, ⟪x, u⟫ ≤ h_Π(u)}`. The function `h_Π` (`TauCeti.zonoidSupport`) is even,
positively homogeneous and, for `γ ≥ 0`, subadditive, so the set is a centrally symmetric convex
body and its support function is `h_Π`.

The support function needs only that the identity is `φ`-integrable, which holds for a directional
law. For `γ < 0` the set is empty unless `h_Π` vanishes.

## Main definitions

* `TauCeti.associatedZonoid γ φ`: the associated zonoid.

## Main results

* `TauCeti.zonoidSupport_neg`, `TauCeti.zonoidSupport_smul`, `TauCeti.zonoidSupport_add_le`,
  `TauCeti.abs_zonoidSupport_le`: the function `h_Π` is even, absolutely homogeneous,
  subadditive for `γ ≥ 0`, and bounded by a multiple of the norm; `TauCeti.zonoidSupport_zero` and
  `TauCeti.zonoidSupport_nonneg` give its value at `0` and its sign.
* `TauCeti.convex_associatedZonoid`, `TauCeti.isClosed_associatedZonoid`,
  `TauCeti.isCompact_associatedZonoid`, `TauCeti.neg_associatedZonoid`,
  `TauCeti.zero_mem_associatedZonoid`: the associated zonoid is a centrally symmetric convex body
  that contains the origin.
* `TauCeti.associatedZonoid_eq_empty`: it is empty if `h_Π` has a negative value.
* `TauCeti.realSupportFunction_associatedZonoid`: its support function is `h_Π`.
* `TauCeti.IsDirectionalLaw.integrable_id`: the identity is integrable for a directional law.
* `TauCeti.IsDirectionalLaw.associatedZonoid_subset_closedBall`: for a directional law it lies in
  the ball of radius `|γ| / 2`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (4.57), p. 155,
  and (4.58)–(4.59), p. 156.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace TauCeti

section SeminormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {γ : ℝ} {φ : Measure E}

/-! ### The support function -/

/-- The support function of the associated zonoid vanishes at the origin. -/
@[simp]
theorem zonoidSupport_zero (γ : ℝ) (φ : Measure E) : zonoidSupport γ φ 0 = 0 := by
  simp [zonoidSupport_def]

/-- The support function of the associated zonoid is even. -/
@[simp]
theorem zonoidSupport_neg (γ : ℝ) (φ : Measure E) (u : E) :
    zonoidSupport γ φ (-u) = zonoidSupport γ φ u := by
  simp [zonoidSupport_def]

/-- The support function of the associated zonoid is absolutely homogeneous. -/
theorem zonoidSupport_smul (γ : ℝ) (φ : Measure E) (c : ℝ) (u : E) :
    zonoidSupport γ φ (c • u) = |c| * zonoidSupport γ φ u := by
  simp only [zonoidSupport_def, real_inner_smul_left, abs_mul, integral_const_mul]
  ring

/-- The support function of the associated zonoid is nonnegative for `γ ≥ 0`. -/
theorem zonoidSupport_nonneg (hγ : 0 ≤ γ) (φ : Measure E) (u : E) : 0 ≤ zonoidSupport γ φ u := by
  rw [zonoidSupport_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)

/-! ### The zonoid -/

/-- The **associated zonoid** of a stationary hyperplane process with intensity `γ ≥ 0` and
directional law `φ`: the points `x` with `⟪x, u⟫ ≤ (γ / 2) ∫ |⟪u, v⟫| φ(dv)` for every `u`. -/
def associatedZonoid (γ : ℝ) (φ : Measure E) : Set E :=
  {x | ∀ u, ⟪x, u⟫ ≤ zonoidSupport γ φ u}

/-- The associated zonoid is the set of points whose inner products are bounded by
`zonoidSupport γ φ`. -/
theorem associatedZonoid_def (γ : ℝ) (φ : Measure E) :
    associatedZonoid γ φ = {x | ∀ u, ⟪x, u⟫ ≤ zonoidSupport γ φ u} :=
  (rfl)

/-- A point lies in the associated zonoid exactly when its inner products are bounded by
`zonoidSupport γ φ`. -/
theorem mem_associatedZonoid_iff {x : E} :
    x ∈ associatedZonoid γ φ ↔ ∀ u, ⟪x, u⟫ ≤ zonoidSupport γ φ u :=
  Iff.rfl

/-- The associated zonoid is convex. -/
theorem convex_associatedZonoid (γ : ℝ) (φ : Measure E) : Convex ℝ (associatedZonoid γ φ) :=
  convex_setOf_forall_inner_le _

/-- The associated zonoid is closed. -/
theorem isClosed_associatedZonoid (γ : ℝ) (φ : Measure E) : IsClosed (associatedZonoid γ φ) :=
  isClosed_setOf_forall_inner_le _

/-- The associated zonoid is centrally symmetric. -/
@[simp]
theorem neg_associatedZonoid (γ : ℝ) (φ : Measure E) :
    -associatedZonoid γ φ = associatedZonoid γ φ := by
  ext x
  rw [Set.mem_neg, mem_associatedZonoid_iff, mem_associatedZonoid_iff,
    neg_surjective.forall (p := fun u ↦ ⟪x, u⟫ ≤ zonoidSupport γ φ u)]
  simp

/-- The associated zonoid contains the origin for `γ ≥ 0`. -/
theorem zero_mem_associatedZonoid (hγ : 0 ≤ γ) (φ : Measure E) : 0 ∈ associatedZonoid γ φ :=
  mem_associatedZonoid_iff.2 fun u ↦ by simpa using zonoidSupport_nonneg hγ φ u

/-- The associated zonoid is empty when the function `zonoidSupport γ φ` has a negative value,
which can happen only for `γ < 0`. -/
theorem associatedZonoid_eq_empty {u : E} (hu : zonoidSupport γ φ u < 0) :
    associatedZonoid γ φ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have h1 := hx u
  have h2 := hx (-u)
  rw [inner_neg_right, zonoidSupport_neg] at h2
  linarith

/-- For a directional law the associated zonoid lies in the closed ball of radius `|γ| / 2` about
the origin. -/
theorem IsDirectionalLaw.associatedZonoid_subset_closedBall (hφ : IsDirectionalLaw φ) (γ : ℝ) :
    associatedZonoid γ φ ⊆ closedBall 0 (|γ| / 2) := by
  have := hφ.isProbabilityMeasure
  intro x hx
  -- `|⟪x, v⟫| ≤ ‖x‖` for `φ`-almost every `v`, so `zonoidSupport γ φ x ≤ |γ| / 2 * ‖x‖`
  have hint : ‖∫ v, |⟪x, v⟫| ∂φ‖ ≤ ‖x‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := φ) (f := fun v ↦ |⟪x, v⟫|)
      (hφ.ae_norm_eq_one.mono fun v hv ↦ by simpa [hv] using abs_real_inner_le_norm x v)
  have h : ‖x‖ * ‖x‖ ≤ |γ| / 2 * ‖x‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    refine (hx x).trans ((le_abs_self _).trans ?_)
    rw [zonoidSupport_def, abs_mul, abs_div, abs_two, ← Real.norm_eq_abs (∫ v, _ ∂φ)]
    gcongr
  rw [mem_closedBall_zero_iff]
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h h0

end SeminormedSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {γ : ℝ} {φ : Measure E}

/-! ### Integrable directions -/

/-- The support function of the associated zonoid is subadditive for `γ ≥ 0`. -/
theorem zonoidSupport_add_le (hγ : 0 ≤ γ) (hφ : Integrable id φ) (u w : E) :
    zonoidSupport γ φ (u + w) ≤ zonoidSupport γ φ u + zonoidSupport γ φ w := by
  have hint (u : E) : Integrable (fun v ↦ |⟪u, v⟫|) φ := (hφ.const_inner u).abs
  simp only [zonoidSupport_def]
  rw [← mul_add, ← integral_add (hint u) (hint w)]
  refine mul_le_mul_of_nonneg_left (integral_mono (hint _) ((hint u).add (hint w)) fun v ↦ ?_)
    (by positivity)
  simpa only [inner_add_left] using abs_add_le ⟪u, v⟫ ⟪w, v⟫

/-- The support function of the associated zonoid is bounded in absolute value by
`(|γ| / 2) ∫ ‖v‖ φ(dv)` times the norm. -/
theorem abs_zonoidSupport_le (γ : ℝ) (hφ : Integrable id φ) (u : E) :
    |zonoidSupport γ φ u| ≤ |γ| / 2 * (∫ v, ‖v‖ ∂φ) * ‖u‖ := by
  rw [zonoidSupport_def, abs_mul, abs_div, abs_two,
    abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (integral_mono (hφ.const_inner u).abs
    (hφ.norm.mul_const _) fun v ↦ ?_) (by positivity)
  simpa only [id_eq, mul_comm ‖v‖] using abs_real_inner_le_norm u v

omit [InnerProductSpace ℝ E] in
/-- The identity is integrable for a directional law. -/
theorem IsDirectionalLaw.integrable_id [SecondCountableTopology E] [OpensMeasurableSpace E]
    (hφ : IsDirectionalLaw φ) : Integrable id φ := by
  have := hφ.isProbabilityMeasure
  exact .of_bound aestronglyMeasurable_id 1 (hφ.ae_norm_eq_one.mono fun _ hv ↦ hv.le)

/-- The associated zonoid is compact in finite dimension, for every measure `φ` and every `γ`. -/
theorem isCompact_associatedZonoid [FiniteDimensional ℝ E] (γ : ℝ) (φ : Measure E) :
    IsCompact (associatedZonoid γ φ) :=
  isCompact_setOf_forall_inner_le _

/-- **The support function of the associated zonoid** is `u ↦ (γ / 2) ∫ |⟪u, v⟫| φ(dv)`. -/
theorem realSupportFunction_associatedZonoid [CompleteSpace E] (hγ : 0 ≤ γ)
    (hφ : Integrable id φ) :
    realSupportFunction (associatedZonoid γ φ) = zonoidSupport γ φ := by
  refine realSupportFunction_setOf_forall_inner_le (C := |γ| / 2 * ∫ v, ‖v‖ ∂φ)
    (fun c hc u ↦ by rw [zonoidSupport_smul, abs_of_pos hc]) (zonoidSupport_add_le hγ hφ) ?_
  filter_upwards [closedBall_mem_nhds (0 : E) one_pos] with u hu
  exact ((le_abs_self _).trans (abs_zonoidSupport_le γ hφ u)).trans (mul_le_of_le_one_right
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
    (mem_closedBall_zero_iff.1 hu))

end NormedSpace

end TauCeti
