/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Iterated derivatives of functions flat at a point or on a set

If the derivatives of order `1 ≤ i ≤ k` of a `C^{k+1}` function `f` vanish at `x`, then iterating
the mean value inequality down the tower of derivatives bounds how far each derivative of order at
most `k` moves away from `x`: on a convex set where `‖D^{k+1} f‖ ≤ M`, the derivative of order
`k - j` moves by at most `M * ‖y - x‖ ^ (j + 1)`
(`TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero`). For `j = k` this is the
Taylor-type estimate `‖f y - f x‖ ≤ M * ‖y - x‖ ^ (k + 1)`
(`TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero`).

The derivatives of a function smooth at a point are bounded near it
(`ContDiffAt.isBigO_iteratedFDeriv_one`). If they vanish along a whole set `A`, then they vanish on
the closure of `A` too (`TauCeti.iteratedFDeriv_eq_zero_of_mem_closure`,
`TauCeti.iteratedFDeriv_eq_zero_of_mem_inter_closure`), and comparing with the points of `A`
nearest to `y` turns the estimate into a bound by powers of the distance to `A`: if the derivatives
of `f` of order less than `n + N` vanish on `A`, the `n`-th derivative is `O(infDist y A ^ N)`
(`TauCeti.isBigO_iteratedFDeriv_infDist_pow`). A smooth function all of whose derivatives vanish on
`A` is thus, with all its derivatives, smaller than every power of the distance to `A`.

Inverse powers of the distance to a nonempty set `A` are compared near any point, off the closure of
`A`: larger powers dominate smaller ones (`TauCeti.isBigO_inv_infDist_pow`), and if the distance to
`A` is at most a constant times `d`, the inverse powers of `d` are bounded by those of the distance
to `A` (`TauCeti.isBigO_inv_pow_of_infDist_le`).
-/

public section

open Asymptotics Filter Function Metric
open scoped Topology

namespace TauCeti

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {k : ℕ} {s : Set E}

/-- If `f` is `C^{k+1}` on a convex set `s` with `‖D^{k+1} f‖ ≤ M` there, and the derivatives of
order `1 ≤ i ≤ k` vanish at `x ∈ s`, then for every `j ≤ k` the derivative of order `k - j` moves
by at most `M * ‖y - x‖ ^ (j + 1)` between `x` and `y ∈ s`. -/
theorem norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero {M : ℝ} {x : E}
    (hf : ∀ y ∈ s, ContDiffAt ℝ (k + 1 : ℕ) f y) (hs : Convex ℝ s) (hx : x ∈ s)
    (hM : ∀ y ∈ s, ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ M)
    (hzero : ∀ i, 1 ≤ i → i ≤ k → iteratedFDeriv ℝ i f x = 0) :
    ∀ j ≤ k, ∀ y ∈ s, ‖iteratedFDeriv ℝ (k - j) f y - iteratedFDeriv ℝ (k - j) f x‖
      ≤ M * ‖y - x‖ ^ (j + 1) := by
  -- Descending induction on the order: each step is one application of the mean value
  -- inequality along the segment from `x` to `y`.
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hdiff : ∀ i ≤ k, ∀ y ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ i f) y := fun i hi y hy ↦
    (hf y hy).differentiableAt_iteratedFDeriv (mod_cast Nat.lt_succ_of_le hi)
  intro j
  induction j with
  | zero =>
    intro _ y hy
    simpa using hs.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ hdiff k le_rfl z hz)
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hM z hz) hx hy
  | succ j ih =>
    intro hjk y hy
    have hj : j ≤ k := by omega
    have hstep : k - (j + 1) + 1 = k - j := by omega
    have hvanish : ∀ z ∈ s, ‖iteratedFDeriv ℝ (k - j) f z‖ ≤ M * ‖z - x‖ ^ (j + 1) := by
      intro z hz
      simpa [hzero (k - j) (by omega) (by omega)] using ih hj z hz
    have hseg : segment ℝ x y ⊆ s := hs.segment_subset hx hy
    have hbound : ∀ z ∈ segment ℝ x y,
        ‖fderiv ℝ (iteratedFDeriv ℝ (k - (j + 1)) f) z‖ ≤ M * ‖y - x‖ ^ (j + 1) := by
      intro z hz
      rw [norm_fderiv_iteratedFDeriv, hstep]
      refine (hvanish z (hseg hz)).trans ?_
      gcongr
      exact norm_sub_le_of_mem_segment hz
    have := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff _ (by omega) z (hseg hz)) hbound (left_mem_segment ℝ x y)
      (right_mem_segment ℝ x y)
    calc ‖iteratedFDeriv ℝ (k - (j + 1)) f y - iteratedFDeriv ℝ (k - (j + 1)) f x‖
        ≤ M * ‖y - x‖ ^ (j + 1) * ‖y - x‖ := this
      _ = M * ‖y - x‖ ^ (j + 1 + 1) := by rw [mul_assoc, ← pow_succ]

/-- **The Taylor-type estimate at a flat point.** If `f` is `C^{k+1}` on a convex set `s` whose
`(k+1)`-st derivative is bounded by `M`, and if all iterated derivatives of order `1 ≤ i ≤ k`
vanish at `x ∈ s`, then `f` moves points of `s` by at most `M * ‖y - x‖ ^ (k + 1)`. -/
theorem norm_sub_le_pow_of_iteratedFDeriv_eq_zero {M : ℝ} {x y : E}
    (hf : ∀ z ∈ s, ContDiffAt ℝ (k + 1 : ℕ) f z) (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hM : ∀ z ∈ s, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M)
    (hzero : ∀ i, 1 ≤ i → i ≤ k → iteratedFDeriv ℝ i f x = 0) :
    ‖f y - f x‖ ≤ M * ‖y - x‖ ^ (k + 1) := by
  -- No factorials appear because the bound comes from applying the mean value inequality `k + 1`
  -- times rather than from integrating a Taylor remainder.
  have key := norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero hf hs hx hM hzero k le_rfl y hy
  rw [Nat.sub_self] at key
  rwa [iteratedFDeriv_zero_eq_comp, comp_apply, comp_apply, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map] at key

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : ℕ}

/-- The `n`-th derivative of a map `Cⁿ` at `x` is bounded near `x`. -/
theorem _root_.ContDiffAt.isBigO_iteratedFDeriv_one (hf : ContDiffAt 𝕜 n f x) :
    iteratedFDeriv 𝕜 n f =O[𝓝 x] fun _ ↦ (1 : ℝ) :=
  (hf.continuousAt_iteratedFDeriv le_rfl).tendsto.isBigO_one ℝ

/-- If the `n`-th derivative of a map `Cⁿ` at `x` vanishes on a set `A` near `x`, and `x` lies in
the closure of `A`, then the `n`-th derivative vanishes at `x`. -/
theorem iteratedFDeriv_eq_zero_of_mem_closure {A : Set E} (hf : ContDiffAt 𝕜 n f x)
    (hx : x ∈ closure A) (hzero : ∀ᶠ y in 𝓝 x, y ∈ A → iteratedFDeriv 𝕜 n f y = 0) :
    iteratedFDeriv 𝕜 n f x = 0 := by
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact tendsto_nhds_unique
    ((hf.continuousAt_iteratedFDeriv le_rfl).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_nhdsWithin_iff.2 hzero).mono fun _ h ↦ h.symm))

/-- If the `n`-th derivative of a map `Cⁿ` on an open set `U` vanishes at the points of `A` in `U`,
then it vanishes at the points of the closure of `A` in `U`. -/
theorem iteratedFDeriv_eq_zero_of_mem_inter_closure {A U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn 𝕜 n f U) (hzero : ∀ y ∈ U ∩ A, iteratedFDeriv 𝕜 n f y = 0)
    (hx : x ∈ U ∩ closure A) : iteratedFDeriv 𝕜 n f x = 0 :=
  iteratedFDeriv_eq_zero_of_mem_closure (hf.contDiffAt (hU.mem_nhds hx.1)) hx.2 <| by
    filter_upwards [hU.mem_nhds hx.1] with y hyU hyA using hzero y ⟨hyU, hyA⟩

end NontriviallyNormedField

/-- **Flat functions decay like powers of the distance.** If `f` is `C^{n+N}` at `x` and its
derivatives of order less than `n + N` vanish on a nonempty set `A` near `x`, then its `n`-th
derivative is `O(infDist y A ^ N)` as `y → x`. -/
theorem isBigO_iteratedFDeriv_infDist_pow {A : Set E} {x : E} {n N : ℕ} (hA : A.Nonempty)
    (hf : ContDiffAt ℝ (n + N : ℕ) f x)
    (hzero : ∀ᶠ y in 𝓝 x, y ∈ A → ∀ i < n + N, iteratedFDeriv ℝ i f y = 0) :
    iteratedFDeriv ℝ n f =O[𝓝 x] fun y ↦ infDist y A ^ N := by
  have hbdd {m : ℕ} (hm : m ≤ n + N) : iteratedFDeriv ℝ m f =O[𝓝 x] fun _ ↦ (1 : ℝ) :=
    (hf.of_le (by exact_mod_cast hm)).isBigO_iteratedFDeriv_one
  by_cases hx : x ∈ closure A
  · cases N with
    | zero => simpa using hbdd (Nat.le_add_right n 0)
    | succ M =>
      -- On a ball about `x` all hypotheses hold and the top derivative is bounded by `C`.
      obtain ⟨C, hC0, hC⟩ := (hbdd le_rfl).exists_pos
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
        ((hf.eventually (by exact_mod_cast ENat.natCast_ne_top _)).and (hzero.and hC.bound))
      refine IsBigO.of_bound C ?_
      filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
      have hyA : infDist y A < r / 2 := by
        rw [← infDist_closure]
        exact (infDist_le_dist_of_mem hx).trans_lt hy
      rw [Real.norm_of_nonneg (pow_nonneg infDist_nonneg _)]
      -- Compare `y` with points `a ∈ A` whose distance to `y` is less than `t`, and let `t`
      -- decrease to `infDist y A`.
      have hcont : Continuous fun t : ℝ ↦ C * t ^ (M + 1) := by fun_prop
      refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi (infDist y A))) ?_
      filter_upwards [Ioo_mem_nhdsGT hyA] with t ht
      obtain ⟨a, haA, hat⟩ := (infDist_lt_iff hA).1 ht.1
      have har : a ∈ ball x r := by
        rw [mem_ball] at hy ⊢
        linarith [dist_triangle_left a x y, ht.2]
      have key := norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (k := n + M) (M := C)
        (fun z hz ↦ (hball z hz).1) (convex_ball x r) har
        (fun z hz ↦ by rw [add_assoc]; simpa using (hball z hz).2.2)
        (fun i _ hi ↦ (hball a har).2.1 haA i (by omega)) M (by omega) y
        (ball_subset_ball (half_le_self hr.le) hy)
      rw [Nat.add_sub_cancel, (hball a har).2.1 haA n (by omega), sub_zero, ← dist_eq_norm] at key
      exact key.trans (by gcongr)
  · -- Away from the closure of `A` the distance to `A` is bounded below near `x`.
    have hpos : 0 < infDist x A := by
      rw [← infDist_closure]
      exact (isClosed_closure.notMem_iff_infDist_pos hA.closure).1 hx
    refine (hbdd (Nat.le_add_right n N)).trans
      ((isBigO_const_left_iff_pos_le_norm one_ne_zero).2 ⟨(infDist x A / 2) ^ N, by positivity, ?_⟩)
    filter_upwards [(continuous_infDist_pt A).continuousAt.eventually_const_lt
      (half_lt_self hpos)] with y hy
    rw [Real.norm_of_nonneg (pow_nonneg infDist_nonneg _)]
    gcongr

section InfDist

variable {X : Type*} [PseudoMetricSpace X] {A : Set X} {x : X}

/-- Near any point, off the closure of a nonempty set `A`, larger powers of the inverse distance to
`A` dominate smaller ones. -/
theorem isBigO_inv_infDist_pow (hA : A.Nonempty) {M N : ℕ} (h : M ≤ N) :
    (fun y ↦ (infDist y A)⁻¹ ^ M) =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  -- The quotient `infDist y A ^ k` is continuous, hence bounded near `x`.
  have hk : (fun y ↦ infDist y A ^ k) =O[𝓝[(closure A)ᶜ] x] fun _ ↦ (1 : ℝ) :=
    (((continuous_infDist_pt A).pow k).continuousAt.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
  refine (hk.mul (isBigO_refl (fun y ↦ (infDist y A)⁻¹ ^ (M + k)) _)).congr' ?_
    (.of_forall fun _ ↦ one_mul _)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [pow_add, mul_left_comm, ← mul_pow,
    mul_inv_cancel₀ ((infDist_pos_iff_notMem_closure hA).1 hy).ne', one_pow, mul_one]

/-- If the distance to a nonempty set `A` is at most a constant times `d` near `x`, off the closure
of `A`, then the powers of the inverse of `d` are bounded there by those of the inverse distance to
`A`. -/
theorem isBigO_inv_pow_of_infDist_le {d : X → ℝ} {c : ℝ} (hA : A.Nonempty)
    (h : ∀ᶠ y in 𝓝[(closure A)ᶜ] x, infDist y A ≤ c * d y) (N : ℕ) :
    (fun y ↦ (d y)⁻¹ ^ N) =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N := by
  have hd : (fun y ↦ infDist y A) =O[𝓝[(closure A)ᶜ] x] d := .of_bound |c| <| h.mono fun y hy ↦ by
    rw [Real.norm_of_nonneg infDist_nonneg, Real.norm_eq_abs, ← abs_mul]
    exact hy.trans (le_abs_self _)
  refine (hd.inv_rev ?_).pow N
  filter_upwards [self_mem_nhdsWithin] with y hy h0
  exact absurd h0 ((infDist_pos_iff_notMem_closure hA).1 hy).ne'

end InfDist

end TauCeti
