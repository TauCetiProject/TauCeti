/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Hyperplane.Basic
import TauCeti.Analysis.Convex.SublinearSupport

/-!
# The associated zonoid of a stationary hyperplane process

The associated zonoid `Π` of a stationary hyperplane process with intensity `γ ≥ 0` and
directional law `φ` is the convex body whose support function is

  `h_Π(u) = (γ / 2) ∫ |⟪u, v⟫| φ(dv)`,

half the mean number of hyperplanes that hit the segment from `0` to `u`. It is defined here as
the set `{x | ∀ u, ⟪x, u⟫ ≤ h_Π(u)}`. The function `h_Π` (`TauCeti.zonoidSupport`) is even,
absolutely homogeneous and, for `γ ≥ 0` and `φ`-integrable identity, subadditive. The set is
always closed, convex and centrally symmetric, compact in finite dimension, and it contains the
origin for `γ ≥ 0`. In a real Hilbert space, for `γ ≥ 0` and `φ`-integrable identity, its support
function is `h_Π`; the identity is integrable for instance for a directional law in finite
dimension with the Borel measurable structure.

## Main definitions

* `TauCeti.associatedZonoid γ φ`: the associated zonoid.

## Main results

* `TauCeti.zonoidSupport_neg`, `TauCeti.zonoidSupport_smul`, `TauCeti.zonoidSupport_add_le`,
  `TauCeti.abs_zonoidSupport_le`: the function `h_Π` is even, absolutely homogeneous,
  subadditive for `γ ≥ 0` and integrable absolute projections, and bounded by a multiple of the
  norm when the norm is integrable. In particular, `Integrable id φ` suffices for both in a
  normed space. `TauCeti.zonoidSupport_zero` and
  `TauCeti.zonoidSupport_nonneg` give its value at `0` and its sign.
* `TauCeti.convex_associatedZonoid`, `TauCeti.isClosed_associatedZonoid`,
  `TauCeti.isCompact_associatedZonoid`, `TauCeti.neg_associatedZonoid`,
  `TauCeti.zero_mem_associatedZonoid`: the associated zonoid is convex, closed, compact in finite
  dimension, centrally symmetric, and contains the origin for `γ ≥ 0`.
* `TauCeti.realSupportFunction_associatedZonoid`: in a real Hilbert space, for `γ ≥ 0` and
  `φ`-integrable identity, its support function is `h_Π`.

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

/-! ### The integral formula -/

/-- `zonoidSupport γ φ` vanishes at the origin. -/
@[simp]
theorem zonoidSupport_zero (γ : ℝ) (φ : Measure E) : zonoidSupport γ φ 0 = 0 := by
  simp [zonoidSupport_def]

/-- `zonoidSupport γ φ` is even. -/
@[simp]
theorem zonoidSupport_neg (γ : ℝ) (φ : Measure E) (u : E) :
    zonoidSupport γ φ (-u) = zonoidSupport γ φ u := by
  simp [zonoidSupport_def]

/-- `zonoidSupport γ φ` is absolutely homogeneous. -/
theorem zonoidSupport_smul (γ : ℝ) (φ : Measure E) (c : ℝ) (u : E) :
    zonoidSupport γ φ (c • u) = |c| * zonoidSupport γ φ u := by
  simp only [zonoidSupport_def, real_inner_smul_left, abs_mul, integral_const_mul]
  ring

/-- `zonoidSupport γ φ` is nonnegative for `γ ≥ 0`. -/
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
@[simp]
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

/-- The associated zonoid is compact in finite dimension, for every measure `φ` and every `γ`. -/
theorem isCompact_associatedZonoid [FiniteDimensional ℝ E] (γ : ℝ) (φ : Measure E) :
    IsCompact (associatedZonoid γ φ) :=
  isCompact_setOf_forall_inner_le _

/-! ### Integrable directions -/

/-- For `γ ≥ 0`, `zonoidSupport γ φ` is subadditive at `u` and `w` when the two absolute
projections are integrable. -/
theorem zonoidSupport_add_le (hγ : 0 ≤ γ) {u w : E}
    (hu : Integrable (fun v ↦ |⟪u, v⟫|) φ) (hw : Integrable (fun v ↦ |⟪w, v⟫|) φ) :
    zonoidSupport γ φ (u + w) ≤ zonoidSupport γ φ u + zonoidSupport γ φ w := by
  simp only [zonoidSupport_def, inner_add_left]
  rw [← mul_add, ← integral_add hu hw]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (hu.add hw)
    (Eventually.of_forall fun _ ↦ abs_add_le _ _)) (by positivity)

/-- When the norm is integrable, `zonoidSupport γ φ` is bounded in absolute value by
`(|γ| / 2) ∫ ‖v‖ φ(dv)` times the norm. -/
theorem abs_zonoidSupport_le (γ : ℝ) (hφ : Integrable (fun v ↦ ‖v‖) φ) (u : E) :
    |zonoidSupport γ φ u| ≤ |γ| / 2 * (∫ v, ‖v‖ ∂φ) * ‖u‖ := by
  rw [zonoidSupport_def, abs_mul, abs_div, abs_two,
    abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (hφ.mul_const _)
    (Eventually.of_forall fun v ↦ ?_)) (by positivity)
  exact (abs_real_inner_le_norm u v).trans_eq (mul_comm _ _)

end SeminormedSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {γ : ℝ} {φ : Measure E}

/-- **The support function of the associated zonoid.** In a real Hilbert space, for `γ ≥ 0` and a
measure `φ` for which the identity is integrable, the support function of the associated zonoid
is `u ↦ (γ / 2) ∫ |⟪u, v⟫| φ(dv)`. -/
theorem realSupportFunction_associatedZonoid [CompleteSpace E] (hγ : 0 ≤ γ)
    (hφ : Integrable id φ) :
    realSupportFunction (associatedZonoid γ φ) = zonoidSupport γ φ := by
  refine realSupportFunction_setOf_forall_inner_le (C := |γ| / 2 * ∫ v, ‖v‖ ∂φ)
    (fun c hc u ↦ by rw [zonoidSupport_smul, abs_of_pos hc])
    (fun u w ↦ zonoidSupport_add_le hγ (hφ.const_inner u).abs (hφ.const_inner w).abs) ?_
  filter_upwards [closedBall_mem_nhds (0 : E) one_pos] with u hu
  exact ((le_abs_self _).trans (abs_zonoidSupport_le γ hφ.norm u)).trans (mul_le_of_le_one_right
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
    (mem_closedBall_zero_iff.1 hu))

end NormedSpace

end TauCeti
