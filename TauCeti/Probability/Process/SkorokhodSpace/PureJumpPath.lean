/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import TauCeti.Probability.Process.SkorokhodSpace.Basic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Cumulative
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim

/-!
# Càdlàg paths with prescribed jumps

Let `φ` be a family indexed by the times `t ≥ 0`, with values in a complete Hausdorff topological
abelian group, such as a Banach space, and summable over each interval `[0, t]`. The path
`TauCeti.Cadlag.pureJumpPath φ hφ` is `t ↦ ∑_{s ≤ t} φ s`. It starts at `φ 0`, and its jump at each
time `t > 0` is `φ t`. The jump times may accumulate, and may even be dense, unlike
those of the counting path of a locally finite set (`TauCeti.Cadlag.countingPath`).

The jump times of a càdlàg path with values in a pseudometric space form a countable set
(`TauCeti.Cadlag.countable_setOf_jumpSize_pos`) which does not contain `0`. Conversely, every
countable set of positive times is the set of jump times of a real càdlàg path, which can be chosen
nondecreasing (`Set.Countable.exists_monotone_setOf_jumpSize_pos_eq`).

## Main declarations

* `TauCeti.Cadlag.pureJumpPath`: the path `t ↦ ∑_{s ≤ t} φ s`.
* `TauCeti.Cadlag.leftLim_pureJumpPath`, `TauCeti.Cadlag.pureJumpPath_sub_leftLim`: its left limits
  and its jumps.
* `TauCeti.Cadlag.jumpSize_pureJumpPath`: its jump sizes, for `φ` with values in a normed group.
* `TauCeti.Cadlag.continuousAt_pureJumpPath_iff`: its continuity times.
* `TauCeti.Cadlag.monotone_pureJumpPath_iff`: it is nondecreasing exactly when its jumps are
  nonnegative.
* `Set.Countable.exists_monotone_setOf_jumpSize_pos_eq`: every countable set of positive times is
  the set of jump times of a nondecreasing real càdlàg path.
* `TauCeti.Cadlag.exists_setOf_jumpSize_pos_eq_iff`: the sets of jump times of real càdlàg paths are
  the countable sets of positive times.
-/

public section

open Filter Function Set Topology
open scoped NNReal

namespace TauCeti.Cadlag

section Group

variable {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [T2Space E] {φ : ℝ≥0 → E}

/-- The path `t ↦ ∑_{s ≤ t} φ s`, for a family `φ` which is summable over each interval `[0, t]` and
takes values in a complete Hausdorff topological abelian group. -/
noncomputable def pureJumpPath (φ : ℝ≥0 → E) (hφ : ∀ t : ℝ≥0, Summable fun s : Iic t ↦ φ s) :
    Cadlag E :=
  ⟨fun t ↦ ∑' s : Iic t, φ s, isCadlag_tsum_Iic hφ⟩

variable (hφ : ∀ t : ℝ≥0, Summable fun s : Iic t ↦ φ s) (t : ℝ≥0)

/-- The function underlying the pure jump path of `φ` is `t ↦ ∑_{s ≤ t} φ s`. -/
theorem coe_pureJumpPath : ⇑(pureJumpPath φ hφ) = fun t ↦ ∑' s : Iic t, φ s := (rfl)

/-- The value of the pure jump path of `φ` at time `t` is the sum of `φ` over `[0, t]`. -/
@[simp] theorem pureJumpPath_apply : pureJumpPath φ hφ t = ∑' s : Iic t, φ s := (rfl)

/-- The pure jump path of `φ` starts at `φ 0`. -/
@[simp high] theorem pureJumpPath_apply_zero : pureJumpPath φ hφ 0 = φ 0 := by
  rw [pureJumpPath_apply, isBot_zero.isMin.Iic_eq, tsum_singleton 0 φ]

/-- The pure jump path of the zero family is constantly `0`. -/
@[simp] theorem pureJumpPath_zero (h : ∀ t : ℝ≥0, Summable fun s : Iic t ↦ (0 : ℝ≥0 → E) s) :
    pureJumpPath 0 h = const 0 := by
  ext t
  simp

variable {t}

/-- The left limit of the pure jump path of `φ` at a positive time `t` is the sum of `φ` over
`[0, t)`. -/
@[simp] theorem leftLim_pureJumpPath (ht : 0 < t) :
    leftLim (pureJumpPath φ hφ) t = ∑' s : Iio t, φ s := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [coe_pureJumpPath]
  exact leftLim_eq_of_tendsto <| Summable.tendsto_tsum_Iic_nhdsLT <|
    (hφ t).comp_injective (inclusion_injective Iio_subset_Iic_self)

/-- The jump of the pure jump path of `φ` at a positive time `t` is `φ t`. -/
@[simp↓] theorem pureJumpPath_sub_leftLim (ht : 0 < t) :
    pureJumpPath φ hφ t - leftLim (pureJumpPath φ hφ) t = φ t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [coe_pureJumpPath]
  exact Summable.tsum_Iic_sub_leftLim <|
    (hφ t).comp_injective (inclusion_injective Iio_subset_Iic_self)

/-- The pure jump path of `φ` is nondecreasing exactly when `φ t ≥ 0` at each positive time `t`. The
initial value `φ 0` can be negative. -/
@[simp] theorem monotone_pureJumpPath_iff [Preorder E] [IsOrderedAddMonoid E]
    [OrderClosedTopology E] : Monotone (pureJumpPath φ hφ) ↔ ∀ t, 0 < t → 0 ≤ φ t := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ?_⟩
  · rw [← pureJumpPath_sub_leftLim hφ ht, sub_nonneg]
    exact leftLim_le_of_forall_le fun _ hs ↦ h hs
  · exact monotone_tsum_Iic hφ fun t ht ↦ h t (pos_iff_ne_zero.2 fun h0 ↦ ht (h0 ▸ isBot_zero))

/-- The pure jump path of `φ` is continuous at `t` exactly when `t = 0` or `φ t = 0`. -/
@[simp] theorem continuousAt_pureJumpPath_iff (t : ℝ≥0) :
    ContinuousAt (pureJumpPath φ hφ) t ↔ t = 0 ∨ φ t = 0 := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp
  · rw [← (pureJumpPath φ hφ).isCadlag.inseparable_leftLim_iff, inseparable_iff_eq, eq_comm,
      ← sub_eq_zero, pureJumpPath_sub_leftLim hφ ht, or_iff_right ht.ne']

end Group

section Normed

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {φ : ℝ≥0 → E}
  (hφ : ∀ t : ℝ≥0, Summable fun s : Iic t ↦ φ s) (t : ℝ≥0)

/-- The jump size of the pure jump path of `φ` is `‖φ t‖` at each positive time `t`. At time `0` no
path jumps, and `φ 0` is the initial value. -/
@[simp] theorem jumpSize_pureJumpPath :
    (pureJumpPath φ hφ).jumpSize t = if t = 0 then 0 else ‖φ t‖ := by
  split_ifs with h
  · rw [h, jumpSize_zero]
  · rw [jumpSize_eq_dist, dist_comm, dist_eq_norm,
      pureJumpPath_sub_leftLim hφ (pos_iff_ne_zero.2 h)]

end Normed

/-- Every countable set of positive times is the set of jump times of a nondecreasing real càdlàg
path. -/
theorem _root_.Set.Countable.exists_monotone_setOf_jumpSize_pos_eq {A : Set ℝ≥0}
    (hA : A.Countable) (h0 : 0 ∉ A) :
    ∃ x : Cadlag ℝ, Monotone x ∧ {t | 0 < x.jumpSize t} = A := by
  obtain ⟨w, hw, c, hc, -⟩ := hA.exists_pos_hasSum_le one_pos
  have hs : Summable (A.indicator w) := summable_subtype_iff_indicator.1 hc.summable
  refine ⟨pureJumpPath (A.indicator w) fun t ↦ hs.subtype _,
    (monotone_pureJumpPath_iff _).2 fun _ _ ↦ indicator_nonneg (fun t _ ↦ (hw t).le) _, ?_⟩
  ext t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [h0]
  · by_cases htA : t ∈ A <;> simp [ht, htA, (hw t).ne']

/-- A set of times is the set of jump times of a real càdlàg path exactly when it is countable and
does not contain `0`. -/
theorem exists_setOf_jumpSize_pos_eq_iff {A : Set ℝ≥0} :
    (∃ x : Cadlag ℝ, {t | 0 < x.jumpSize t} = A) ↔ A.Countable ∧ 0 ∉ A := by
  refine ⟨?_, fun ⟨hA, h0⟩ ↦
    (hA.exists_monotone_setOf_jumpSize_pos_eq h0).imp fun _ h ↦ h.2⟩
  rintro ⟨x, rfl⟩
  exact ⟨x.countable_setOf_jumpSize_pos, by simp⟩

end TauCeti.Cadlag
