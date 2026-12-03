/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction.Basic

/-!
# Real support functions of compact sets

The real support function records the largest inner product with a direction. For a nonempty
compact set it is attained, commutes with Minkowski addition and nonnegative scaling, and is
Lipschitz in the direction whenever the set is contained in a ball. These properties allow
support functions to be integrated over directions.

The definition uses the real part of the extended-real support function; its value on the empty
set, and in directions where the support function is infinite, is zero.
-/

public section

noncomputable section

open Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued support function. Infinite support values, including that of the empty set,
are sent to zero. -/
def realSupportFunction (K : Set E) (u : E) : ℝ :=
  (supportFunction (innerₗ E) K u).toReal

/-- The defining formula for the real support function. -/
theorem realSupportFunction_def (K : Set E) (u : E) :
    realSupportFunction K u = (supportFunction (innerₗ E) K u).toReal := (rfl)

/-- The empty set has real support function zero. -/
@[simp]
theorem realSupportFunction_empty (u : E) : realSupportFunction (∅ : Set E) u = 0 := by
  simp [realSupportFunction_def]

/-- The support function of a singleton is the inner product with its point. -/
@[simp]
theorem realSupportFunction_singleton (x u : E) : realSupportFunction {x} u = ⟪x, u⟫ := by
  simp [realSupportFunction_def]

/-- A point attaining the largest inner product computes the real support function. -/
theorem realSupportFunction_eq_of_mem_of_forall_le {K : Set E} {x u : E} (hx : x ∈ K)
    (hmax : ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫) : realSupportFunction K u = ⟪x, u⟫ := by
  have h : supportFunction (innerₗ E) K u = (⟪x, u⟫ : EReal) := by
    apply le_antisymm
    · exact (supportFunction_le_iff _).2 fun y hy ↦ EReal.coe_le_coe_iff.2 (hmax y hy)
    · exact le_supportFunction (innerₗ E) hx u
  simp [realSupportFunction_def, h]

/-- In a nonempty compact set the support value is the greatest inner product with the direction.
In particular, the value is attained. -/
theorem isGreatest_inner_image_realSupportFunction {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) (u : E) :
    IsGreatest ((fun x ↦ ⟪x, u⟫) '' K) (realSupportFunction K u) := by
  obtain ⟨x, hx, hmax⟩ :=
    hK.exists_isMaxOn hne (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
  rw [realSupportFunction_eq_of_mem_of_forall_le hx hmax]
  exact ⟨mem_image_of_mem _ hx, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hmax hy⟩

/-- The support function vanishes in the zero direction, even for an empty or unbounded set. -/
@[simp]
theorem realSupportFunction_zero (K : Set E) : realSupportFunction K 0 = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · simpa using realSupportFunction_eq_of_mem_of_forall_le (u := 0) hx (by simp)

/-- On a nonempty compact set the extended-real support value is finite and equals the real one. -/
@[simp]
theorem coe_realSupportFunction {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (u : E) :
    (realSupportFunction K u : EReal) = supportFunction (innerₗ E) K u := by
  obtain ⟨x, hx, heq⟩ := (isGreatest_inner_image_realSupportFunction hK hne u).1
  rw [← heq]
  exact le_antisymm (le_supportFunction (innerₗ E) hx u)
    ((supportFunction_le_iff _).2 fun y hy ↦ EReal.coe_le_coe_iff.2
      (heq ▸ (isGreatest_inner_image_realSupportFunction hK hne u).2
        (mem_image_of_mem _ hy)))

/-- Every inner product from a compact set is bounded by its real support value. -/
theorem inner_le_realSupportFunction {K : Set E} (hK : IsCompact K) {x : E} (hx : x ∈ K)
    (u : E) : ⟪x, u⟫ ≤ realSupportFunction K u :=
  (isGreatest_inner_image_realSupportFunction hK ⟨x, hx⟩ u).2 (mem_image_of_mem _ hx)

/-- Upper bounds on a real support value are exactly upper bounds on all inner products. -/
theorem realSupportFunction_le_iff {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {u : E} {a : ℝ} : realSupportFunction K u ≤ a ↔ ∀ x ∈ K, ⟪x, u⟫ ≤ a := by
  constructor
  · exact fun h x hx ↦ (inner_le_realSupportFunction hK hx u).trans h
  · obtain ⟨x, hx, heq⟩ := (isGreatest_inner_image_realSupportFunction hK hne u).1
    exact fun h ↦ heq ▸ h x hx

/-- Real support functions are monotone between nonempty compact sets. -/
@[gcongr]
theorem realSupportFunction_mono {K L : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hL : IsCompact L) (hKL : K ⊆ L) (u : E) :
    realSupportFunction K u ≤ realSupportFunction L u :=
  (realSupportFunction_le_iff hK hne).2 fun _ hx ↦ inner_le_realSupportFunction hL (hKL hx) u

/-- Minkowski addition adds the support functions of nonempty compact sets. -/
theorem realSupportFunction_add {K L : Set E} (hK : IsCompact K) (hneK : K.Nonempty)
    (hL : IsCompact L) (hneL : L.Nonempty) (u : E) :
    realSupportFunction (K + L) u = realSupportFunction K u + realSupportFunction L u := by
  obtain ⟨x, hx, heqx⟩ := (isGreatest_inner_image_realSupportFunction hK hneK u).1
  obtain ⟨y, hy, heqy⟩ := (isGreatest_inner_image_realSupportFunction hL hneL u).1
  dsimp only at heqx heqy
  rw [← heqx, ← heqy, ← inner_add_left]
  apply realSupportFunction_eq_of_mem_of_forall_le (add_mem_add hx hy)
  rintro z ⟨a, ha, b, hb, rfl⟩
  simp only [inner_add_left]
  rw [heqx, heqy]
  exact add_le_add (inner_le_realSupportFunction hK ha u) (inner_le_realSupportFunction hL hb u)

/-- Reflection of a set reverses the support direction, including for infinite support values. -/
@[simp]
theorem realSupportFunction_neg_set (K : Set E) (u : E) :
    realSupportFunction (-K) u = realSupportFunction K (-u) := by
  simp only [realSupportFunction_def, supportFunction_apply, ← image_neg_eq_neg, iSup_image,
    innerₗ_apply_apply, inner_neg_left, inner_neg_right]

/-- A ball containing the set bounds the oscillation of its support function. -/
theorem abs_realSupportFunction_sub_le {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {R : ℝ} (hR : K ⊆ Metric.closedBall 0 R) (u v : E) :
    |realSupportFunction K u - realSupportFunction K v| ≤ R * ‖u - v‖ := by
  have h (u v : E) : realSupportFunction K u - realSupportFunction K v ≤ R * ‖u - v‖ := by
    obtain ⟨x, hx, heq⟩ := (isGreatest_inner_image_realSupportFunction hK hne u).1
    have hxR : ‖x‖ ≤ R := by simpa using hR hx
    calc
      realSupportFunction K u - realSupportFunction K v ≤ ⟪x, u⟫ - ⟪x, v⟫ := by
        rw [← heq]
        exact sub_le_sub_left (inner_le_realSupportFunction hK hx v) _
      _ = ⟪x, u - v⟫ := (inner_sub_right _ _ _).symm
      _ ≤ ‖x‖ * ‖u - v‖ := real_inner_le_norm _ _
      _ ≤ R * ‖u - v‖ := mul_le_mul_of_nonneg_right hxR (norm_nonneg _)
  exact abs_sub_le_iff.2 ⟨h u v, by simpa [norm_sub_rev] using h v u⟩

/-- The support function of a compact set is continuous in the direction. -/
theorem continuous_realSupportFunction {K : Set E} (hK : IsCompact K) :
    Continuous (realSupportFunction K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have hempty : realSupportFunction (∅ : Set E) = fun _ ↦ 0 :=
      funext realSupportFunction_empty
    rw [hempty]
    exact continuous_const
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨x, hx⟩ := hne
  have hR0 : 0 ≤ R := (norm_nonneg x).trans (by simpa using hR hx)
  have hLip : LipschitzWith R.toNNReal (realSupportFunction K) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hR0] using
      abs_realSupportFunction_sub_le hK ⟨x, hx⟩ hR u v
  exact hLip.continuous

/-- Translation adds the inner product with the translation vector to the support function. -/
theorem realSupportFunction_vadd {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (a u : E) : realSupportFunction (a +ᵥ K) u = ⟪a, u⟫ + realSupportFunction K u := by
  simpa only [singleton_add, ← image_vadd, vadd_eq_add, realSupportFunction_singleton] using
    realSupportFunction_add isCompact_singleton (singleton_nonempty a) hK hne u

/-- The support function is positively homogeneous in its direction, including for infinite
support values. -/
theorem realSupportFunction_smul (K : Set E) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    realSupportFunction K (c • u) = c * realSupportFunction K u := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · simp only [realSupportFunction_def, supportFunction_smul (innerₗ E) K hc, EReal.toReal_mul,
      EReal.toReal_coe]

/-- Nonnegative scaling of a set scales its support function, including for infinite support
values. -/
theorem realSupportFunction_smul_set (K : Set E) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    realSupportFunction (c • K) u = c * realSupportFunction K u := by
  calc
    realSupportFunction (c • K) u = realSupportFunction K (c • u) := by
      simp only [realSupportFunction_def, supportFunction_apply, ← image_smul, iSup_image,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_smul_right]
    _ = c * realSupportFunction K u := realSupportFunction_smul K hc u

/-- The support function of a closed ball of nonnegative radius. This holds without compactness
of the ball. -/
@[simp]
theorem realSupportFunction_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) (u : E) :
    realSupportFunction (Metric.closedBall c r) u = ⟪c, u⟫ + r * ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hmem : c + (r / ‖u‖) • u ∈ Metric.closedBall c r := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr (norm_nonneg u))]
    exact le_of_eq (div_mul_cancel₀ r hnorm)
  have hvalue : ⟪c + (r / ‖u‖) • u, u⟫ = ⟪c, u⟫ + r * ‖u‖ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [← hvalue]
  apply realSupportFunction_eq_of_mem_of_forall_le hmem
  intro y hy
  rw [hvalue]
  have hyNorm : ‖y - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  calc
    ⟪y, u⟫ = ⟪c, u⟫ + ⟪y - c, u⟫ := by rw [inner_sub_left]; ring
    _ ≤ ⟪c, u⟫ + r * ‖u‖ := by
      gcongr
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hyNorm (norm_nonneg u))

end TauCeti

end

end
