/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.ContinuousMap.RelLipschitz
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Dynamics.BirkhoffSum.BowenProperty
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Cylinder

/-!
# Lipschitz functions on a one-sided subshift of finite type

For `θ ∈ [0, 1)`, let `d_θ x y = θ ^ min {k | x k ≠ y k}` for `x ≠ y`, and `d_θ x x = 0`. For
`0 < θ` this is a metric on `sftOneSided A`; for `θ = 0` it is a pseudometric, not necessarily a
metric, since `d_0 x y = 0` whenever `x 0 = y 0`, even if `x ≠ y`. A function `f` on `sftOneSided A`
is Lipschitz for `d_θ` if and only if, for some `K`, `|f x - f y| ≤ K θ ^ m` whenever `x` and `y`
agree on the first `m` coordinates. The continuous functions with this property form the submodule
`TauCeti.sftLipschitz A θ`. The same bound makes sense for every real `θ`, and outside `[0, 1)` the
phrase *Lipschitz for `d_θ`* below refers to the bound.

For `θ < 1` and a potential with such a bound, the Birkhoff sums over `n` steps at two points that
agree on the first `n + m` coordinates differ by at most `K / (1 - θ) * θ ^ m` (bounded distortion,
`TauCeti.abs_birkhoffSum_sftShift_sub_le`).

## Main definitions

* `TauCeti.sftLipschitz A θ`: the submodule of continuous functions satisfying this bound.

## Main results

* `TauCeti.continuous_of_forall_dist_le_mul_pow`: a function to a pseudometric space with such a
  bound, for some `θ < 1`, is continuous.
* `HolderWith.dist_le_mul_pow_of_forall_lt_apply_eq`, `HolderWith.mem_sftLipschitz`: for a
  metric in which points that agree on the first `m` coordinates are at distance at most
  `K κ ^ m`, an `η`-Hölder function is Lipschitz for `d_(κ ^ η)`.
* `TauCeti.sftLipschitz_mono`: the submodule `sftLipschitz A θ` is monotone in `θ`.
* `TauCeti.exists_continuousMap_re_im_of_forall_norm_sub_le_mul_pow`: a complex function with such
  a bound is `u + i v` for continuous real `u`, `v` with the same bound.
* `TauCeti.abs_birkhoffSum_sftShift_sub_le`: bounded distortion of Birkhoff sums, for `θ < 1`; in
  particular they vary by a bounded amount on cylinders
  (`TauCeti.exists_forall_abs_birkhoffSum_sftShift_sub_le`).
* `TauCeti.mul_mem_sftLipschitz`: products of Lipschitz functions are Lipschitz.
* `TauCeti.dense_sftLipschitz`: for `0 < θ` over a finite discrete alphabet, the Lipschitz functions
  are dense in the continuous functions.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {α : Type*} {A : α → α → Bool}

section Submodule

variable [TopologicalSpace α]

variable (A) in
/-- The continuous functions on a one-sided subshift of finite type with `|f x - f y| ≤ K θ ^ m`,
for some `K`, whenever `x` and `y` agree on the first `m` coordinates. For `0 ≤ θ < 1` these are the
continuous functions that are Lipschitz for the distance `d_θ x y = θ ^ min {k | x k ≠ y k}`, a
metric if `0 < θ` and a pseudometric if `θ = 0`; for `1 ≤ θ` they are the bounded continuous
functions, and for `θ < 0` the constant functions. -/
def sftLipschitz (θ : ℝ) : Submodule ℝ C(sftOneSided A, ℝ) :=
  relLipschitz (fun m x y ↦ ∀ k < m, x.val k = y.val k) θ

theorem mem_sftLipschitz_iff {θ : ℝ} {f : C(sftOneSided A, ℝ)} :
    f ∈ sftLipschitz A θ ↔ ∃ K, ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      |f x - f y| ≤ K * θ ^ m :=
  mem_relLipschitz_iff

/-- The submodule `sftLipschitz A θ` is monotone in `θ`. -/
theorem sftLipschitz_mono {θ θ' : ℝ} (h : θ ≤ θ') : sftLipschitz A θ ≤ sftLipschitz A θ' :=
  relLipschitz_mono (by simp) (fun _ _ _ ↦ rfl) h

/-- A function from a one-sided subshift of finite type to a pseudometric space whose oscillation on
the cylinders of length `m` is at most `K θ ^ m` for a `θ < 1` is continuous. -/
theorem continuous_of_forall_dist_le_mul_pow [DiscreteTopology α] {E : Type*} [PseudoMetricSpace E]
    {f : sftOneSided A → E} {K θ : ℝ} (hθ₁ : θ < 1)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      dist (f x) (f y) ≤ K * θ ^ m) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` the distance to `f x` is a constant function, so it is `0`.
    refine .of_forall fun y ↦ ?_
    rwa [apply_eq_of_abs_sub_le_mul_pow_of_neg (f := fun z ↦ dist (f z) (f x)) (by simp)
      (fun _ _ _ ↦ rfl) hθ₀ (fun m a b h ↦ (abs_dist_sub_le _ _ _).trans (hf m a b h)) y x,
      dist_self]
  have hlim : Tendsto (fun m : ℕ ↦ K * θ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul K
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  filter_upwards [(hasBasis_nhds_sftCylinder x).mem_of_mem (i := m) trivial] with y hy
  exact (hf m y x (mem_sftCylinder.1 hy)).trans_lt hm

/-- A complex function whose norm is at most `M` and whose oscillation on the cylinders of length
`m` is at most `M τ ^ m`, `τ < 1`, is `u + i v` for continuous real `u`, `v` with the same
bounds. -/
theorem exists_continuousMap_re_im_of_forall_norm_sub_le_mul_pow [DiscreteTopology α] [Finite α]
    {F : sftOneSided A → ℂ} {M τ : ℝ} (hM : 0 ≤ M) (hτ₁ : τ < 1) (hF : ∀ x, ‖F x‖ ≤ M)
    (hosc : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      ‖F x - F y‖ ≤ M * τ ^ m) :
    ∃ u v : C(sftOneSided A, ℝ), (F = fun x ↦ u x + Complex.I * v x) ∧
      ‖u‖ ≤ M ∧ (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
        |u x - u y| ≤ M * τ ^ m) ∧
      ‖v‖ ≤ M ∧ ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
        |v x - v y| ≤ M * τ ^ m := by
  have hre (m : ℕ) (x y : sftOneSided A) (hxy : ∀ k < m, x.val k = y.val k) :
      |(F x).re - (F y).re| ≤ M * τ ^ m := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hosc m x y hxy)
  have him (m : ℕ) (x y : sftOneSided A) (hxy : ∀ k < m, x.val k = y.val k) :
      |(F x).im - (F y).im| ≤ M * τ ^ m := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hosc m x y hxy)
  have hFc : Continuous F := continuous_of_forall_dist_le_mul_pow hτ₁ fun m x y hxy ↦ by
    rw [dist_eq_norm]
    exact hosc m x y hxy
  refine ⟨⟨fun x ↦ (F x).re, Complex.continuous_re.comp hFc⟩,
    ⟨fun x ↦ (F x).im, Complex.continuous_im.comp hFc⟩,
    funext fun x ↦ by simp [mul_comm Complex.I, Complex.re_add_im],
    (ContinuousMap.norm_le _ hM).2 fun x ↦ (Complex.abs_re_le_norm _).trans (hF x), hre,
    (ContinuousMap.norm_le _ hM).2 fun x ↦ (Complex.abs_im_le_norm _).trans (hF x), him⟩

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
  mem_sftLipschitz_iff.2
    ⟨C * K ^ (η : ℝ), fun _ _ _ hxy ↦ hf.dist_le_mul_pow_of_forall_lt_apply_eq hd hxy⟩

end Holder

/-- Bounded distortion, for `θ < 1`: if `x` and `y` agree on the first `n + m` coordinates, the
Birkhoff sums over `n` steps of a potential with Lipschitz constant `K` for `d_θ` differ by at most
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
      exact Finset.sum_congr rfl fun _ _ ↦
        apply_eq_of_abs_sub_le_mul_pow_of_neg (by simp) (fun _ _ _ ↦ rfl) hθ₀ hφ _ _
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

/-- **Bounded distortion on cylinders.** For a potential that is Lipschitz for `d_θ`, `θ < 1`, the
Birkhoff sums over `n` steps at two points that agree on the first `n` coordinates differ by at most
a constant that does not depend on `n`. -/
theorem exists_forall_abs_birkhoffSum_sftShift_sub_le [TopologicalSpace α]
    {φ : C(sftOneSided A, ℝ)} {θ : ℝ} (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ D, ∀ (n : ℕ) (x y : sftOneSided A), (∀ k < n, x.val k = y.val k) →
      |birkhoffSum (sftShift A) φ n x - birkhoffSum (sftShift A) φ n y| ≤ D := by
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hφ
  exact ⟨K / (1 - θ), fun n x y hxy ↦ by
    simpa using abs_birkhoffSum_sftShift_sub_le hθ₁ hK n 0 hxy⟩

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
  mem_sftLipschitz_iff.2 ⟨0, fun m x y _ ↦ by simp⟩

omit [DiscreteTopology α] in
/-- Products of Lipschitz functions for `d_θ` are Lipschitz for `d_θ`. -/
theorem mul_mem_sftLipschitz {f g : C(sftOneSided A, ℝ)} (hf : f ∈ sftLipschitz A θ)
    (hg : g ∈ sftLipschitz A θ) : f * g ∈ sftLipschitz A θ := by
  rw [mem_sftLipschitz_iff] at hf hg ⊢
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
  refine mem_sftLipschitz_iff.2 ⟨2 * ‖f‖ * ∑ i ∈ Finset.range n, (θ ^ i)⁻¹, fun m x y h ↦ ?_⟩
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
