/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Dynamics.BirkhoffSum.BowenProperty
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Cylinder

/-!
# Lipschitz functions on a one-sided subshift of finite type

For `θ ∈ [0, 1)`, the functions on `sftOneSided A` that are Lipschitz for the metric
`d_θ x y = θ ^ min {k | x k ≠ y k}` are those with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y`
agree on the first `m` coordinates. They form the submodule `TauCeti.sftLipschitz A θ` of the
continuous functions.

For a potential with such a bound, the Birkhoff sums over `n` steps at two points that agree on the
first `n + m` coordinates differ by at most `K / (1 - θ) * θ ^ m` (bounded distortion,
`TauCeti.abs_birkhoffSum_sftShift_sub_le`).

## Main definitions

* `TauCeti.sftLipschitz A θ`: the submodule of continuous functions that are Lipschitz for `d_θ`.

## Main results

* `TauCeti.continuous_of_forall_dist_le_mul_pow`: a function to a pseudometric space with such a
  bound, for some `θ < 1`, is continuous.
* `HolderWith.dist_le_mul_pow_of_forall_lt_apply_eq`, `HolderWith.mem_sftLipschitz`: for a
  metric in which points that agree on the first `m` coordinates are at distance at most
  `K κ ^ m`, an `η`-Hölder function is Lipschitz for `d_(κ ^ η)`.
* `TauCeti.sftLipschitz_mono`: a Lipschitz function for `d_θ` is Lipschitz for `d_θ'` if
  `θ ≤ θ'`.
* `TauCeti.abs_birkhoffSum_sftShift_sub_le`: bounded distortion of Birkhoff sums.
* `TauCeti.mul_mem_sftLipschitz`: products of Lipschitz functions are Lipschitz.
* `TauCeti.dense_sftLipschitz`: for `0 < θ` over a finite alphabet, the Lipschitz functions are
  dense in the continuous functions.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {α : Type*} {A : α → α → Bool}

/-- For `θ < 0`, a function with `dist (f x) (f y) ≤ K θ ^ m` whenever `x` and `y` agree on the
first `m` coordinates has all its values at distance `0` from each other. -/
private theorem dist_apply_eq_zero_of_dist_le_mul_pow_of_neg {E : Type*} [PseudoMetricSpace E]
    {f : sftOneSided A → E} {θ K : ℝ} (hθ : θ < 0)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      dist (f x) (f y) ≤ K * θ ^ m) (a b : sftOneSided A) : dist (f a) (f b) = 0 := by
  have hK : K ≤ 0 := nonpos_of_mul_nonneg_left (by simpa using hf 1 a a fun _ _ ↦ rfl) hθ
  have h := hf 0 a b (by simp)
  rw [pow_zero, mul_one] at h
  exact (h.trans hK).antisymm dist_nonneg

/-- For `θ < 0`, a function with `|f x - f y| ≤ K θ ^ m` whenever `x` and `y` agree on the first `m`
coordinates is constant. -/
private theorem apply_eq_of_abs_sub_le_mul_pow_of_neg {f : sftOneSided A → ℝ} {θ K : ℝ}
    (hθ : θ < 0)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ K * θ ^ m)
    (a b : sftOneSided A) : f a = f b := by
  simp only [← Real.dist_eq] at hf
  exact dist_eq_zero.1 (dist_apply_eq_zero_of_dist_le_mul_pow_of_neg hθ hf a b)

section Submodule

variable [TopologicalSpace α]

variable (A) in
/-- The functions on a one-sided subshift of finite type with `|f x - f y| ≤ K θ ^ m`, for some `K`,
whenever `x` and `y` agree on the first `m` coordinates. For `0 ≤ θ < 1` these are the functions
that are Lipschitz for the metric `d_θ x y = θ ^ min {k | x k ≠ y k}`; for `1 ≤ θ` they are the
bounded continuous functions, and for `θ < 0` the constant functions. -/
def sftLipschitz (θ : ℝ) : Submodule ℝ C(sftOneSided A, ℝ) where
  carrier := {f | ∃ K, ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
    |f x - f y| ≤ K * θ ^ m}
  zero_mem' := ⟨0, fun m x y _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨M, hM⟩
    refine ⟨K + M, fun m x y h ↦ ?_⟩
    rw [add_apply, add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hK m x y h) (hM m x y h))
  smul_mem' := by
    rintro c f ⟨K, hK⟩
    refine ⟨|c| * K, fun m x y h ↦ ?_⟩
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK m x y h) (abs_nonneg c)

theorem mem_sftLipschitz_iff {θ : ℝ} {f : C(sftOneSided A, ℝ)} :
    f ∈ sftLipschitz A θ ↔ ∃ K, ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      |f x - f y| ≤ K * θ ^ m :=
  Iff.rfl

/-- A Lipschitz function for `d_θ` is Lipschitz for `d_θ'` if `θ ≤ θ'`. -/
theorem sftLipschitz_mono {θ θ' : ℝ} (h : θ ≤ θ') : sftLipschitz A θ ≤ sftLipschitz A θ' := by
  rintro f ⟨K, hK⟩
  rcases lt_or_ge θ 0 with hθ | hθ
  · -- For `θ < 0` only the constants are Lipschitz.
    refine ⟨0, fun m x y _ ↦ ?_⟩
    rw [apply_eq_of_abs_sub_le_mul_pow_of_neg hθ hK x y, sub_self, abs_zero, zero_mul]
  refine ⟨|K|, fun m x y hxy ↦ (hK m x y hxy).trans ?_⟩
  gcongr
  exact le_abs_self K

/-- A function from a one-sided subshift of finite type to a pseudometric space whose oscillation on
the cylinders of length `m` is at most `K θ ^ m` for a `θ < 1` is continuous. -/
theorem continuous_of_forall_dist_le_mul_pow [DiscreteTopology α] {E : Type*} [PseudoMetricSpace E]
    {f : sftOneSided A → E} {K θ : ℝ} (hθ₁ : θ < 1)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      dist (f x) (f y) ≤ K * θ ^ m) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · exact .of_forall fun y ↦
      (dist_apply_eq_zero_of_dist_le_mul_pow_of_neg hθ₀ hf y x).trans_lt hε
  have hlim : Tendsto (fun m : ℕ ↦ K * θ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul K
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  filter_upwards [(hasBasis_nhds_sftCylinder x).mem_of_mem (i := m) trivial] with y hy
  exact (hf m y x (mem_sftCylinder.1 hy)).trans_lt hm

end Submodule

section Holder

variable [PseudoMetricSpace (sftOneSided A)] {K κ : ℝ} {C η : ℝ≥0}

/-- Let points of a one-sided subshift of finite type that agree on the first `m` coordinates be at
distance at most `K κ ^ m`. Then the values of an `η`-Hölder function with constant `C` at two such
points are at distance at most `C K ^ η (κ ^ η) ^ m`. -/
theorem _root_.HolderWith.dist_le_mul_pow_of_forall_lt_apply_eq {E : Type*} [PseudoMetricSpace E]
    {f : sftOneSided A → E} (hf : HolderWith C η f)
    (hd : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → dist x y ≤ K * κ ^ m)
    {m : ℕ} {x y : sftOneSided A} (hxy : ∀ k < m, x.val k = y.val k) :
    dist (f x) (f y) ≤ C * K ^ (η : ℝ) * (κ ^ (η : ℝ)) ^ m := by
  have hK : 0 ≤ K := by simpa using hd 0 x x fun _ _ ↦ rfl
  rcases lt_or_ge κ 0 with hκ | hκ
  · -- For `κ < 0` the distance of `x` and `y` is `0`.
    obtain rfl : K = 0 :=
      (nonpos_of_mul_nonneg_left (by simpa using hd 1 x x fun _ _ ↦ rfl) hκ).antisymm hK
    refine (hf.dist_le_of_le (by simpa using hd m x y hxy)).trans_eq ?_
    rcases eq_or_ne η 0 with rfl | hη
    · simp
    · simp [Real.zero_rpow (NNReal.coe_ne_zero.2 hη)]
  refine (hf.dist_le_of_le (hd m x y hxy)).trans_eq ?_
  rw [Real.mul_rpow hK (pow_nonneg hκ m), Real.rpow_pow_comm hκ, mul_assoc]

/-- Let points of a one-sided subshift of finite type that agree on the first `m` coordinates be at
distance at most `K κ ^ m`. Then a continuous `η`-Hölder function is Lipschitz for `d_(κ ^ η)`. -/
theorem _root_.HolderWith.mem_sftLipschitz [TopologicalSpace α] {f : C(sftOneSided A, ℝ)}
    (hf : HolderWith C η f)
    (hd : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      dist x y ≤ K * κ ^ m) : f ∈ sftLipschitz A (κ ^ (η : ℝ)) :=
  ⟨C * K ^ (η : ℝ), fun _ _ _ hxy ↦ hf.dist_le_mul_pow_of_forall_lt_apply_eq hd hxy⟩

end Holder

/-- Bounded distortion: if `x` and `y` agree on the first `n + m` coordinates, the Birkhoff sums
over `n` steps of a potential with Lipschitz constant `K` for `d_θ` differ by at most
`K / (1 - θ) * θ ^ m`. -/
theorem abs_birkhoffSum_sftShift_sub_le {φ : sftOneSided A → ℝ} {θ K : ℝ} (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (n m : ℕ) {x y : sftOneSided A} (hxy : ∀ k < n + m, x.val k = y.val k) :
    |birkhoffSum (sftShift A) φ n x - birkhoffSum (sftShift A) φ n y| ≤ K / (1 - θ) * θ ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` the potential is constant.
    have : birkhoffSum (sftShift A) φ n x = birkhoffSum (sftShift A) φ n y := by
      rw [birkhoffSum, birkhoffSum]
      exact Finset.sum_congr rfl fun _ _ ↦ apply_eq_of_abs_sub_le_mul_pow_of_neg hθ₀ hφ _ _
    have h := hφ m x x fun _ _ ↦ rfl
    rw [sub_self, abs_zero] at h
    rw [this, sub_self, abs_zero, div_mul_eq_mul_div]
    exact div_nonneg h (sub_nonneg.2 hθ₁.le)
  rw [div_mul_eq_mul_div]
  refine abs_birkhoffSum_sub_le_of_abs_sub_le_pow_sub (by positivity) hθ₀ hθ₁ fun j hj ↦ ?_
  rw [mul_assoc, ← pow_add]
  refine (hφ (n + m - j) _ _ fun k hk ↦ ?_).trans ?_
  · rw [sftShift_iterate_apply, sftShift_iterate_apply, hxy _ (by omega)]
  · gcongr K * ?_
    exact pow_le_pow_of_le_one hθ₀ hθ₁.le (by omega)

/-- For `θ < 0`, a function with norm and Lipschitz constant for `d_θ` at most `M` is `0`, and
`M = 0`. -/
theorem eq_zero_of_abs_sub_le_mul_pow_of_neg [TopologicalSpace α]
    [CompactSpace (sftOneSided A)] [Nonempty (sftOneSided A)] {θ M : ℝ} (hθ : θ < 0)
    {f : C(sftOneSided A, ℝ)} (hfM : ‖f‖ ≤ M)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      |f x - f y| ≤ M * θ ^ m) : M = 0 ∧ f = 0 := by
  have hM : M ≤ 0 := nonpos_of_mul_nonneg_left
    (by simpa using hf 1 (Classical.arbitrary _) (Classical.arbitrary _) fun _ _ ↦ rfl) hθ
  exact ⟨hM.antisymm ((norm_nonneg f).trans hfM), norm_le_zero_iff.1 (hfM.trans hM)⟩

section Algebra

variable [TopologicalSpace α] [DiscreteTopology α] {θ : ℝ}

omit [DiscreteTopology α] in
/-- The constant function `1` is Lipschitz for `d_θ`. -/
theorem one_mem_sftLipschitz : (1 : C(sftOneSided A, ℝ)) ∈ sftLipschitz A θ :=
  ⟨0, fun m x y _ ↦ by simp⟩

omit [DiscreteTopology α] in
/-- Products of Lipschitz functions for `d_θ` are Lipschitz for `d_θ`. -/
theorem mul_mem_sftLipschitz {f g : C(sftOneSided A, ℝ)} (hf : f ∈ sftLipschitz A θ)
    (hg : g ∈ sftLipschitz A θ) : f * g ∈ sftLipschitz A θ := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨M, hM⟩ := hg
  rcases isEmpty_or_nonempty (sftOneSided A) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun _ x ↦ hX.elim x⟩
  -- Lipschitz functions are bounded: take `m = 0`.
  have hbd {u : C(sftOneSided A, ℝ)} {B : ℝ} (hu : ∀ (m : ℕ) (x y : sftOneSided A),
      (∀ k < m, x.val k = y.val k) → |u x - u y| ≤ B * θ ^ m) (x : sftOneSided A) :
      |u x| ≤ |u x₀| + B := by
    have h := hu 0 x x₀ (by simp)
    rw [pow_zero, mul_one] at h
    linarith [abs_sub_abs_le_abs_sub (u x) (u x₀)]
  refine ⟨(|f x₀| + K) * M + (|g x₀| + M) * K, fun m x y h ↦ ?_⟩
  have hsplit : (f * g) x - (f * g) y = f x * (g x - g y) + g y * (f x - f y) := by
    rw [mul_apply, mul_apply]
    ring
  rw [hsplit, add_mul, mul_assoc, mul_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul (hbd hK x) (hM m x y h) (abs_nonneg _) ((abs_nonneg _).trans (hbd hK x)))
    (mul_le_mul (hbd hM y) (hK m x y h) (abs_nonneg _) ((abs_nonneg _).trans (hbd hM y)))

variable [Finite α]

/-- For `0 < θ`, a continuous function that depends only on the first `n` coordinates is Lipschitz
for `d_θ`. -/
theorem mem_sftLipschitz_of_forall_eq (hθ : 0 < θ) {f : C(sftOneSided A, ℝ)} (n : ℕ)
    (hf : ∀ x y : sftOneSided A, (∀ k < n, x.val k = y.val k) → f x = f y) :
    f ∈ sftLipschitz A θ := by
  refine ⟨2 * ‖f‖ * ∑ i ∈ Finset.range n, (θ ^ i)⁻¹, fun m x y h ↦ ?_⟩
  rcases lt_or_ge m n with hm | hm
  · have hsum : (θ ^ m)⁻¹ ≤ ∑ i ∈ Finset.range n, (θ ^ i)⁻¹ :=
      Finset.single_le_sum (f := fun i ↦ (θ ^ i)⁻¹) (fun i _ ↦ by positivity)
        (Finset.mem_range.2 hm)
    calc |f x - f y| ≤ 2 * ‖f‖ := by
          rw [← Real.dist_eq]
          exact f.dist_le_two_norm x y
      _ = 2 * ‖f‖ * (θ ^ m)⁻¹ * θ ^ m := by
          rw [mul_assoc, inv_mul_cancel₀ (pow_pos hθ m).ne', mul_one]
      _ ≤ _ := by gcongr
  · rw [hf x y fun k hk ↦ h k (hk.trans_le hm), sub_self, abs_zero]
    positivity

/-- For `0 < θ`, the Lipschitz functions for `d_θ` are dense in the continuous functions. For
`θ = 0` they are the functions of the first coordinate, and the statement fails as soon as two
distinct points have the same first symbol. -/
theorem dense_sftLipschitz (hθ : 0 < θ) :
    Dense (sftLipschitz A θ : Set C(sftOneSided A, ℝ)) := by
  classical
  let B : Subalgebra ℝ C(sftOneSided A, ℝ) :=
    (sftLipschitz A θ).toSubalgebra one_mem_sftLipschitz fun _ _ ↦ mul_mem_sftLipschitz
  have hB : B.SeparatesPoints := by
    intro x y hxy
    obtain ⟨k, hk⟩ : ∃ k, x.val k ≠ y.val k :=
      Function.ne_iff.1 fun h ↦ hxy (Subtype.ext h)
    -- The indicator of the symbol `x k` at the coordinate `k` separates `x` from `y`.
    let f : C(sftOneSided A, ℝ) := ⟨fun z ↦ if z.val k = x.val k then 1 else 0,
      (continuous_of_discreteTopology (f := fun i ↦ if i = x.val k then (1 : ℝ) else 0)).comp
        ((continuous_apply k).comp continuous_subtypeVal)⟩
    have hf : f ∈ sftLipschitz A θ := mem_sftLipschitz_of_forall_eq hθ (k + 1) fun z w h ↦ by
      simp only [f, ContinuousMap.coe_mk, h k k.lt_succ_self]
    exact ⟨f, ⟨f, hf, rfl⟩, by simp [f, hk.symm]⟩
  intro f
  have := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hB f
  rwa [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at this

end Algebra

end TauCeti
