/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.FejerMonotone
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# The Krasnosel'skii–Mann iteration

Let `T` be a nonexpansive map of a closed convex subset `D` of a real Hilbert space into itself,
with a fixed point in `D`. The Krasnosel'skii–Mann iteration with relaxation parameters
`θ n ∈ [0, 1]` is `x (n + 1) = x n + θ n • (T (x n) - x n)`. If `∑ θ n * (1 - θ n)` diverges and
`x 0 ∈ D`, then the iterates are Fejér monotone with respect to the fixed points of `T` in `D`,
the residuals `T (x n) - x n` tend to zero, and `x n` converges weakly to a fixed point of `T`
in `D`. Weak convergence is convergence of `toWeakSpace ℝ E ∘ x` in Mathlib's weak topology
`WeakSpace ℝ E`.

The limit is identified by the demiclosedness principle: a weak limit `z ∈ D` of a sequence in
`D` along which the residual of a nonexpansive map tends to zero is a fixed point.

## Main results

* `LipschitzOnWith.apply_eq_self_of_tendsto_toWeakSpace`: the demiclosedness principle for a
  map that is nonexpansive on a set `D`, in a real or complex inner product space.
* `TauCeti.krasnoselskiiMann`: Fejér monotonicity, vanishing residuals and weak convergence to a
  fixed point of the Krasnosel'skii–Mann iteration.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Theorem 5.15, pp. 96–97.
* The proofs are adapted from B. Braams, `lean-NASC`,
  `NASC/Optimization/FirstOrderAndNewton.lean` (`exists_weakLimit_krasnoselskiiMann` and its
  helpers), <https://github.com/bjbraams/lean-NASC>.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

section Demiclosed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Demiclosedness principle.** Let `T` be nonexpansive on a set `D` of an inner product space,
`u` a sequence in `D` converging weakly to a point `z ∈ D`, and suppose the residuals
`T (u n) - u n` tend to zero in norm. Then `z` is a fixed point of `T`. -/
theorem LipschitzOnWith.apply_eq_self_of_tendsto_toWeakSpace {T : E → E} {D : Set E}
    (hT : LipschitzOnWith 1 T D) {u : ℕ → E} (hu : ∀ n, u n ∈ D) {z : E} (hz : z ∈ D)
    (hres : Tendsto (fun n ↦ T (u n) - u n) atTop (𝓝 0))
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E z))) :
    T z = z := by
  set d := z - T z
  -- Nonexpansiveness at `u n` and `z`, with `T (u n) - T z = (u n - z) + (T (u n) - u n + d)`.
  have hsq (n : ℕ) :
      ‖T (u n) - u n + d‖ ^ 2 + 2 * RCLike.re ⟪u n - z, T (u n) - u n + d⟫_𝕜 ≤ 0 := by
    have hle : ‖(u n - z) + (T (u n) - u n + d)‖ ≤ ‖u n - z‖ := by
      have h := hT.dist_le_mul (u n) (hu n) z hz
      rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        show T (u n) - T z = (u n - z) + (T (u n) - u n + d) by simp only [d]; abel] at h
    nlinarith [norm_add_sq (𝕜 := 𝕜) (u n - z) (T (u n) - u n + d), norm_nonneg (u n - z),
      norm_nonneg ((u n - z) + (T (u n) - u n + d))]
  -- The pairing of the bounded sequence `u n - z` with the null sequence of residuals vanishes.
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have hr0 : Tendsto (fun n ↦ RCLike.re ⟪u n - z, T (u n) - u n⟫_𝕜) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hres.norm.const_mul (C + ‖z‖))
    calc ‖RCLike.re ⟪u n - z, T (u n) - u n⟫_𝕜‖ ≤ ‖u n - z‖ * ‖T (u n) - u n‖ :=
          (RCLike.norm_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (C + ‖z‖) * ‖T (u n) - u n‖ := mul_le_mul_of_nonneg_right
          ((_root_.norm_sub_le _ _).trans (add_le_add_left (hC _ (mem_range_self n)) _))
          (norm_nonneg _)
  -- The pairing of `u n - z` with the fixed vector `d` vanishes by weak convergence.
  have hd0 : Tendsto (fun n ↦ RCLike.re ⟪u n - z, d⟫_𝕜) atTop (𝓝 0) := by
    have h := (TauCeti.tendsto_toWeakSpace_iff_forall_re_eval_tendsto.1 hweak
      (innerSL 𝕜 d)).sub_const (RCLike.re ⟪d, z⟫_𝕜)
    simp only [innerSL_apply_apply, sub_self] at h
    refine h.congr fun n ↦ ?_
    rw [← map_sub, ← inner_sub_right, inner_re_symm]
  have hlim := ((hres.add_const d).norm.pow 2).add ((hr0.add hd0).const_mul 2)
  simp only [zero_add, add_zero, mul_zero, ← map_add, ← inner_add_right] at hlim
  have hd : ‖d‖ ^ 2 ≤ 0 := le_of_tendsto' hlim hsq
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm hd (sq_nonneg _))))).symm

end Demiclosed

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One Krasnosel'skii–Mann step `x + t • (T x - x)` with `t ≥ 0` toward the image of a map that
does not increase the distance from `x` to `p` decreases the squared distance to `p` by
`t * (1 - t) * ‖T x - x‖ ^ 2`. -/
private theorem norm_kmStep_sub_sq_le {T : E → E} {x p : E} (h : ‖T x - p‖ ≤ ‖x - p‖) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖x + t • (T x - x) - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - t * (1 - t) * ‖T x - x‖ ^ 2 := by
  have h₁ : x + t • (T x - x) - p = (x - p) + t • (T x - x) := by abel
  have h₂ : T x - p = (x - p) + (T x - x) := by abel
  rw [h₂] at h
  rw [h₁, norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  have h₃ := norm_add_sq_real (x - p) (T x - x)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- The residual of a nonexpansive map does not increase along a Krasnosel'skii–Mann step with
`t ∈ [0, 1]` inside a convex set mapped into itself. -/
private theorem norm_kmStep_residual_le {T : E → E} {D : Set E} (hDc : Convex ℝ D)
    (hTD : MapsTo T D D) (hT : LipschitzOnWith 1 T D) {x : E} (hx : x ∈ D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖T (x + t • (T x - x)) - (x + t • (T x - x))‖ ≤ ‖T x - x‖ := by
  set y := x + t • (T x - x)
  have hy : y ∈ D := hDc.add_smul_sub_mem hx (hTD hx) ht
  have hTy : ‖T y - T x‖ ≤ t * ‖T x - x‖ := by
    have h := hT.dist_le_mul y hy x hx
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show y - x = t • (T x - x) by simp only [y]; abel, norm_smul, Real.norm_of_nonneg ht.1] at h
  calc ‖T y - y‖ = ‖(T y - T x) + (1 - t) • (T x - x)‖ := by congr 1; simp only [y]; module
    _ ≤ t * ‖T x - x‖ + (1 - t) * ‖T x - x‖ := by
        refine (norm_add_le _ _).trans (add_le_add hTy ?_)
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    _ = ‖T x - x‖ := by ring

/-- The Krasnosel'skii–Mann iterates stay in `D`, are Fejér monotone with respect to the fixed
points of `T` in `D`, and have residuals `T (x n) - x n` tending to zero. -/
private theorem krasnoselskiiMann_fejer_residual {D : Set E} (hDc : Convex ℝ D) {T : E → E}
    (hTD : MapsTo T D D) (hT : LipschitzOnWith 1 T D) (hfix : ∃ y ∈ D, T y = y) {θ : ℕ → ℝ}
    (hθ : ∀ n, θ n ∈ Icc (0 : ℝ) 1) (hdiv : ¬ Summable fun n ↦ θ n * (1 - θ n)) {x : ℕ → E}
    (hx0 : x 0 ∈ D) (hx : ∀ n, x (n + 1) = x n + θ n • (T (x n) - x n)) :
    (∀ n, x n ∈ D) ∧ (∀ y ∈ D, T y = y → ∀ n, ‖x (n + 1) - y‖ ≤ ‖x n - y‖) ∧
      Tendsto (fun n ↦ T (x n) - x n) atTop (𝓝 0) := by
  have hmem (n : ℕ) : x n ∈ D := by
    induction n with
    | zero => exact hx0
    | succ n ih => rw [hx n]; exact hDc.add_smul_sub_mem ih (hTD ih) (hθ n)
  -- The squared distance to a fixed point drops by `θ n * (1 - θ n) * ‖T (x n) - x n‖ ^ 2`.
  have hstep {y : E} (hy : y ∈ D) (hTy : T y = y) (n : ℕ) :
      ‖x (n + 1) - y‖ ^ 2 ≤ ‖x n - y‖ ^ 2 - θ n * (1 - θ n) * ‖T (x n) - x n‖ ^ 2 := by
    have h := hT.dist_le_mul (x n) (hmem n) y hy
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hTy] at h
    rw [hx n]
    exact norm_kmStep_sub_sq_le h (hθ n).1
  have hw (n : ℕ) : 0 ≤ θ n * (1 - θ n) := mul_nonneg (hθ n).1 (sub_nonneg.mpr (hθ n).2)
  refine ⟨hmem, fun y hy hTy n ↦ pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    two_ne_zero |>.mp <| (hstep hy hTy n).trans (sub_le_self _ (mul_nonneg (hw n) (sq_nonneg _))),
    ?_⟩
  -- The weighted squared residuals are summable, by telescoping at one fixed point.
  obtain ⟨p, hp, hTp⟩ := hfix
  have hsum : Summable fun n ↦ θ n * (1 - θ n) * ‖T (x n) - x n‖ ^ 2 := by
    refine summable_of_sum_range_le (c := ‖x 0 - p‖ ^ 2)
      (fun n ↦ mul_nonneg (hw n) (sq_nonneg _)) fun n ↦ ?_
    calc ∑ k ∈ Finset.range n, θ k * (1 - θ k) * ‖T (x k) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range n, (‖x k - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hstep hp hTp k]
      _ = ‖x 0 - p‖ ^ 2 - ‖x n - p‖ ^ 2 := Finset.sum_range_sub' (fun k ↦ ‖x k - p‖ ^ 2) n
      _ ≤ ‖x 0 - p‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  -- The squared residuals decrease, so they tend to zero.
  have hanti : Antitone fun n ↦ ‖T (x n) - x n‖ ^ 2 := antitone_nat_of_succ_le fun n ↦ by
    rw [hx n]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_kmStep_residual_le hDc hTD hT (hmem n) (hθ n)) 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using (hanti.tendsto_zero_of_summable_mul hsum hdiv).sqrt

variable [CompleteSpace E]

/-- **The Krasnosel'skii–Mann iteration.** Let `D` be a closed convex subset of a real Hilbert
space and `T` a map of `D` into itself, nonexpansive on `D`, with a fixed point in `D`. Let
`θ n ∈ [0, 1]` with `∑ θ n * (1 - θ n)` divergent, and let `x (n + 1) = x n + θ n • (T (x n) - x n)`
with `x 0 ∈ D`. Then `x` is Fejér monotone with respect to the fixed points of `T` in `D`, the
residuals `T (x n) - x n` tend to zero, and `x` converges weakly to a fixed point of `T` in `D`
(Bauschke–Combettes, Theorem 5.15). -/
theorem krasnoselskiiMann {D : Set E} (hD : IsClosed D) (hDc : Convex ℝ D) {T : E → E}
    (hTD : MapsTo T D D) (hT : LipschitzOnWith 1 T D) (hfix : ∃ y ∈ D, T y = y) {θ : ℕ → ℝ}
    (hθ : ∀ n, θ n ∈ Icc (0 : ℝ) 1) (hdiv : ¬ Summable fun n ↦ θ n * (1 - θ n)) {x : ℕ → E}
    (hx0 : x 0 ∈ D) (hx : ∀ n, x (n + 1) = x n + θ n • (T (x n) - x n)) :
    (∀ y ∈ D, T y = y → ∀ n, ‖x (n + 1) - y‖ ≤ ‖x n - y‖) ∧
      Tendsto (fun n ↦ T (x n) - x n) atTop (𝓝 0) ∧
      ∃ z ∈ D, T z = z ∧
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨hmem, hfej, hres⟩ :=
    krasnoselskiiMann_fejer_residual hDc hTD hT hfix hθ hdiv hx0 hx
  refine ⟨hfej, hres, ?_⟩
  -- Every weak sequential cluster point lies in `D` and is a fixed point.
  have hclosed := hDc.isClosed_toWeakSpace_image ℝ hD
  have hclu (φ : ℕ → ℕ) (z : E) (hφ : StrictMono φ)
      (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E z))) :
      z ∈ {y | y ∈ D ∧ T y = y} := by
    rw [Set.mem_ofPred_eq]
    obtain ⟨z', hz', heq⟩ := hclosed.mem_of_tendsto hz
      (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hmem (φ n)))
    have hzD : z ∈ D := (toWeakSpace ℝ E).injective heq ▸ hz'
    exact ⟨hzD, hT.apply_eq_self_of_tendsto_toWeakSpace (fun n ↦ hmem (φ n)) hzD
      (hres.comp hφ.tendsto_atTop) hz⟩
  obtain ⟨p, hp, hTp⟩ := hfix
  obtain ⟨z, hzC, hz⟩ := exists_weakTendsto_of_fejer (C := {y | y ∈ D ∧ T y = y})
    ⟨p, by rw [Set.mem_ofPred_eq]; exact ⟨hp, hTp⟩⟩
    (fun y hy ↦ by rw [Set.mem_ofPred_eq] at hy; exact hfej y hy.1 hy.2) hclu
  rw [Set.mem_ofPred_eq] at hzC
  exact ⟨z, hzC.1, hzC.2, hz⟩

end TauCeti
