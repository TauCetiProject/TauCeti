/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Section.Basic
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm

/-!
# Stopping heights for sections of convex functions

Let `S(y, k)` be the sections of a convex function `u` at a point `y`, and suppose that each section
`S(y, 2 h / 2 ^ j)` is normalized by an affine equivalence `T`, that is, `T` maps it onto a set
lying between two fixed balls. The number `a = (h / 2 ^ j) ‖T.linear‖²` measures the size of the
second derivatives of `u` on that section. This file compares it with the Hessian `A` of `u` at `y`:

* for small sections, `a` is at least a fixed multiple of `‖A‖`;
* from one height to the next, `a` grows by a bounded factor, because the smaller section contains
  the copy of the larger one with ratio `1 / 2`;
* at the heights comparable with `h`, `a` is controlled by the same number for a map that normalizes
  a fixed set inside `S(y, 2 θ h)`.

Hence for every `M < ‖A‖` above a threshold there is a first height at which `a` exceeds a multiple
of `M`, and there `a` is comparable with `M`. This replaces the Calderón–Zygmund decomposition in
the level-set estimate for the Hessian of a solution of the Monge–Ampère equation.

## Main statements

* `ContinuousLinearMap.IsPositive.eventually_mul_sq_le_mul_norm_sq_of_isLittleO`: the lower bound by
  `‖A‖` for the affine maps that normalize small sections;
* `ConvexOn.mul_norm_linear_le_of_subset_convexSection`: the comparison of the maps at two heights;
* `ConvexOn.div_two_pow_mul_norm_sq_le`: the comparison of `a` at two heights;
* `ConvexOn.exists_lt_div_two_pow_mul_norm_sq_of_isLittleO`: small sections at a point see the
  Hessian there;
* `ConvexOn.exists_lt_div_two_pow_mul_norm_sq_le`: the stopping height.

## References

* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, §2.
-/

public section

namespace TauCeti

open Set Filter Asymptotics Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {u : E → ℝ} {x y : E} {ℓ m : E →ₗ[ℝ] ℝ} {h r : ℝ}

/-- **Normalizing maps of small sections see the Hessian.** Suppose that
`u z = u y + ℓ (z - y) + ⟪A (z - y), z - y⟫ / 2 + o(‖z - y‖ ^ 2)` as `z → y` with `A` a positive
operator, and that the sections `S(y, k)` with slope `ℓ` shrink to `y` as `k → 0`. If `M < ‖A‖` and
`δ > 0`, then for all small heights `k > 0` every affine equivalence `T` such that `T '' S(y, k)`
contains the ball of radius `δ` about `T y` satisfies `M δ² / 16 ≤ k ‖T.linear‖²`. -/
theorem _root_.ContinuousLinearMap.IsPositive.eventually_mul_sq_le_mul_norm_sq_of_isLittleO
    {A : E →L[ℝ] E} (hA : A.IsPositive)
    (hexp : (fun z => u z - u y - ℓ (z - y) - inner ℝ (A (z - y)) (z - y) / 2)
      =o[𝓝 y] fun z => ‖z - y‖ ^ 2)
    (hshrink : ∀ η > 0, ∀ᶠ k in 𝓝[>] 0, convexSection Ω u y ℓ k ⊆ ball y η)
    {M δ : ℝ} (hM : M < ‖A‖) (hδ : 0 < δ) :
    ∀ᶠ k in 𝓝[>] 0, ∀ T : E ≃ᵃ[ℝ] E, ball (T y) δ ⊆ T '' convexSection Ω u y ℓ k →
      M * δ ^ 2 / 16 ≤ k * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 := by
  rcases le_or_gt M 0 with hM0 | hM0
  · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k) T _
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hM0 (by positivity))
      (by norm_num)).trans (by positivity)
  -- A unit vector in which the Hessian is larger than `M`.
  obtain ⟨f, hf1, hfM⟩ : ∃ f : E, ‖f‖ = 1 ∧ M < inner ℝ (A f) f := by
    by_contra! hcon
    refine hM.not_ge (A.norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le hA.isSymmetric
      hM0.le fun x hx => ?_)
    rw [RCLike.re_to_real, abs_of_nonneg (hA.inner_nonneg_left x)]
    exact hcon x hx
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hexp.def (show 0 < M / 4 by linarith))
  filter_upwards [hshrink η hη, self_mem_nhdsWithin] with k hk (hk0 : 0 < k) T hT
  set L : E →L[ℝ] E := (T.linear.toContinuousLinearEquiv : E →L[ℝ] E)
  have hLf : 0 < ‖L f‖ := norm_pos_iff.2 fun h0 => by
    rw [ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
      T.linear.map_eq_zero_iff] at h0
    simp [h0] at hf1
  -- The point of the section over `T y + (δ / 2) L f / ‖L f‖`.
  set s : ℝ := δ / 2 / ‖L f‖
  have hs0 : 0 < s := by positivity
  have hsL : s * ‖L f‖ = δ / 2 := div_mul_cancel₀ _ hLf.ne'
  have hmem : y + s • f ∈ convexSection Ω u y ℓ k := by
    have hTf : T (y + s • f) = s • L f + T y := by
      rw [add_comm, ← vadd_eq_add, T.map_vadd, vadd_eq_add, map_smul]
      simp [L]
    refine T.injective.mem_set_image.1 (hT ?_)
    rw [hTf, mem_ball_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs0.le, hsL]
    linarith
  have hlow := hball _ (hk hmem)
  have hup := (mem_convexSection_iff.1 hmem).2
  rw [add_sub_cancel_left] at hlow hup
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, hf1, Real.norm_of_nonneg hs0.le, mul_one,
    map_smul A, inner_smul_left, inner_smul_right] at hlow
  have hlow' := (abs_le.1 hlow).1
  simp only [conj_trivial] at hlow'
  have hsk : M / 4 * s ^ 2 < k := by nlinarith [sq_pos_of_pos hs0]
  calc M * δ ^ 2 / 16 = M / 4 * s ^ 2 * ‖L f‖ ^ 2 := by
        rw [mul_assoc, ← mul_pow, hsL]; ring
    _ ≤ k * ‖L‖ ^ 2 := by
        gcongr
        exact (L.le_opNorm f).trans_eq (by rw [hf1, mul_one])

/-- **Comparison of the maps at two heights.** Let `u` be convex on `Ω`, `y ∈ Ω` and `0 < H ≤ K`. If
`T₂` maps `S(y, H)` into the unit ball and `T₁` maps a subset of `S(y, K)` onto a set containing the
ball of radius `r > 0`, then `(H / K) r ‖T₂.linear‖ ≤ 2 ‖T₁.linear‖`. -/
theorem _root_.ConvexOn.mul_norm_linear_le_of_subset_convexSection (hu : ConvexOn ℝ Ω u)
    (hy : y ∈ Ω) {H K : ℝ} (hH : 0 < H) (hHK : H ≤ K) (hr : 0 < r) {S : Set E} {T₁ T₂ : E ≃ᵃ[ℝ] E}
    (hS : S ⊆ convexSection Ω u y m K) (h₁ : ball 0 r ⊆ T₁ '' S)
    (h₂ : T₂ '' convexSection Ω u y m H ⊆ ball 0 1) :
    H / K * r * ‖(T₂.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ≤
      2 * ‖(T₁.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ := by
  have hK : 0 < K := hH.trans_le hHK
  rw [← AffineEquiv.coe_toAffineMap] at h₂
  have key (w : E) : H / K * r * ‖T₂.linear w‖ ≤ 2 * 1 * ‖T₁.linear w‖ := by
    have h := T₁.mul_norm_linear_apply_le_of_forall_add_smul_sub_mem (x := y) hr
      (div_pos hH hK).le h₁ h₂ (fun z hz => by
        have := smul_sub_add_mem_convexSection hu hy (hS hz) (div_pos hH hK) ((div_le_one hK).2 hHK)
        rwa [div_mul_cancel₀ _ hK.ne', add_comm] at this) w
    rwa [AffineEquiv.linear_toAffineMap, LinearEquiv.coe_toLinearMap] at h
  have hc : 0 < H / K * r := by positivity
  rw [← le_div_iff₀' hc]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hc, ContinuousLinearEquiv.coe_coe,
    LinearEquiv.coe_toContinuousLinearEquiv']
  refine (key w).trans ?_
  rw [mul_one, mul_assoc]; gcongr
  simpa using (T₁.linear.toContinuousLinearEquiv : E →L[ℝ] E).le_opNorm w

/-- **Comparison of the sizes at two heights.** Let `u` be convex on `Ω`, `y ∈ Ω`, `h > 0` and
`θ ≥ 1`. The number `(h / 2 ^ j) ‖T.linear‖²` of a map `T` that sends `S(y, 2 h / 2 ^ j)` into the
unit ball is at most `4 θ² 2 ^ j` times `h ‖T₀.linear‖²`, if `T₀` maps a subset of `S(y, 2 θ h)`
onto a set containing the unit ball. The slope need not be supporting. -/
theorem _root_.ConvexOn.div_two_pow_mul_norm_sq_le (hu : ConvexOn ℝ Ω u) (hy : y ∈ Ω)
    (hh : 0 < h) {θ : ℝ} (hθ : 1 ≤ θ) (j : ℕ) {S : Set E} {T T₀ : E ≃ᵃ[ℝ] E}
    (hS : S ⊆ convexSection Ω u y m (2 * θ * h)) (hT₀ : ball 0 1 ⊆ T₀ '' S)
    (hT : T '' convexSection Ω u y m (2 * h / 2 ^ j) ⊆ ball 0 1) :
    h / 2 ^ j * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 ≤
      4 * θ ^ 2 * 2 ^ j * (h * ‖(T₀.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) := by
  set L := ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖
  set L₀ := ‖(T₀.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖
  have hH : 2 * h / 2 ^ j ≤ 2 * θ * h :=
    (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans (by nlinarith)
  have h1 := hu.mul_norm_linear_le_of_subset_convexSection hy (by positivity) hH one_pos hS hT₀ hT
  have h2 : L ≤ 2 * θ * 2 ^ j * L₀ := by
    have : 2 * h / 2 ^ j / (2 * θ * h) * 1 * L = L / (θ * 2 ^ j) := by field_simp
    rw [this, div_le_iff₀ (by positivity)] at h1
    linarith
  calc h / 2 ^ j * L ^ 2 ≤ h / 2 ^ j * (2 * θ * 2 ^ j * L₀) ^ 2 := by gcongr
    _ = 4 * θ ^ 2 * 2 ^ j * (h * L₀ ^ 2) := by field_simp; ring

/-- **Small sections see the Hessian.** Let `u` be convex on `Ω` and let `u z = u y + m (z - y) + ⟪A
(z - y), z - y⟫ / 2 + o(‖z - y‖ ^ 2)` as `z → y`, with `A` a positive operator. Suppose that the
sections `S(y, k)` with slope `m` shrink to `y` as `k → 0`, and that `y + t (y - z) ∈ S(y, k)` for
all `z ∈ S(y, k)` and `0 < k ≤ 2 h`, with a fixed `t > 0`. For every `j` let some affine equivalence
`T` satisfy `B(0, r) ⊆ T '' S(y, 2 h / 2 ^ j) ⊆ B(0, 1)`, with `r > 0` fixed. If `0 < M < ‖A‖`, then
for some `j` there is such a `T` with `(t r / (1 + t))² / 64 * M < (h / 2 ^ j) ‖T.linear‖²`. -/
theorem _root_.ConvexOn.exists_lt_div_two_pow_mul_norm_sq_of_isLittleO (hu : ConvexOn ℝ Ω u)
    (hh : 0 < h) (hr : 0 < r) {A : E →L[ℝ] E} (hA : A.IsPositive)
    (hexp : (fun z => u z - u y - m (z - y) - inner ℝ (A (z - y)) (z - y) / 2)
      =o[𝓝 y] fun z => ‖z - y‖ ^ 2)
    (hshrink : ∀ η > 0, ∀ᶠ k in 𝓝[>] 0, convexSection Ω u y m k ⊆ ball y η) {t : ℝ} (ht : 0 < t)
    (hdeep : ∀ k, 0 < k → k ≤ 2 * h → ∀ z ∈ convexSection Ω u y m k,
      y + t • (y - z) ∈ convexSection Ω u y m k)
    (hnorm : ∀ j : ℕ, ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' convexSection Ω u y m (2 * h / 2 ^ j) ∧
      T '' convexSection Ω u y m (2 * h / 2 ^ j) ⊆ ball 0 1) {M : ℝ} (hM0 : 0 < M) (hM : M < ‖A‖) :
    ∃ (j : ℕ) (T : E ≃ᵃ[ℝ] E), ball 0 r ⊆ T '' convexSection Ω u y m (2 * h / 2 ^ j) ∧
      T '' convexSection Ω u y m (2 * h / 2 ^ j) ⊆ ball 0 1 ∧
      (t * r / (1 + t)) ^ 2 / 64 * M <
        h / 2 ^ j * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 := by
  have hδ : 0 < t * r / (1 + t) := by positivity
  have hlim : Tendsto (fun j : ℕ => 2 * h / 2 ^ j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      one_lt_two), Eventually.of_forall fun j => mem_Ioi.2 (by positivity)⟩
  obtain ⟨j, hj⟩ :=
    (hlim.eventually (hA.eventually_mul_sq_le_mul_norm_sq_of_isLittleO hexp hshrink hM hδ)).exists
  obtain ⟨T, hrT, hT1⟩ := hnorm j
  refine ⟨j, T, hrT, hT1, ?_⟩
  have hball := (convex_convexSection hu).ball_subset_image_affineMap_of_forall_add_smul_sub_mem
    (T := T.toAffineMap) hr ht.le (by rwa [AffineEquiv.coe_toAffineMap]) (hdeep _ (by positivity)
      (div_le_self (by positivity) (one_le_pow₀ one_le_two)))
  rw [AffineEquiv.coe_toAffineMap] at hball
  have h1 := hj T hball
  rw [mul_div_assoc 2 h, mul_assoc 2] at h1
  nlinarith [mul_pos hM0 (sq_pos_of_pos hδ)]

/-- **The stopping height.** Let `u` be convex on `Ω`, `y ∈ Ω` and `h, r > 0`. For every `j` let
some affine equivalence `T` satisfy `B(0, r) ⊆ T '' S(y, 2 h / 2 ^ j) ⊆ B(0, 1)`, and for some `j`
let such a `T` satisfy `c M < (h / 2 ^ j) ‖T.linear‖²`. Suppose that `S(y, 2 θ h)` contains a set
`S` with `B(0, 1) ⊆ T₀ '' S`, and that `4 θ² (N / d) ^ γ h ‖T₀.linear‖² ≤ c M`, where `t > 0`,
`γ ≥ 0`, `(1 + t) ^ γ = 2`, `N > 1 ≥ d > 0` and `θ ≥ 1`. Then for some `j` with
`N ≤ d (1 + t) ^ j` there is such a `T` with `c M < (h / 2 ^ j) ‖T.linear‖² ≤ (8 / r²) c M`. -/
theorem _root_.ConvexOn.exists_lt_div_two_pow_mul_norm_sq_le (hu : ConvexOn ℝ Ω u) (hy : y ∈ Ω)
    (hh : 0 < h) (hr : 0 < r) {θ t γ d N c M : ℝ} (hθ : 1 ≤ θ) (ht : 0 < t) (hγ : 0 ≤ γ)
    (htγ : (1 + t) ^ γ = 2) (hd : 0 < d) (hd1 : d ≤ 1) (hN : 1 < N)
    (hnorm : ∀ j : ℕ, ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' convexSection Ω u y m (2 * h / 2 ^ j) ∧
      T '' convexSection Ω u y m (2 * h / 2 ^ j) ⊆ ball 0 1)
    (hex : ∃ (j : ℕ) (T : E ≃ᵃ[ℝ] E), ball 0 r ⊆ T '' convexSection Ω u y m (2 * h / 2 ^ j) ∧
      T '' convexSection Ω u y m (2 * h / 2 ^ j) ⊆ ball 0 1 ∧
      c * M < h / 2 ^ j * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2)
    {S : Set E} {T₀ : E ≃ᵃ[ℝ] E} (hS : S ⊆ convexSection Ω u y m (2 * θ * h))
    (hT₀ : ball 0 1 ⊆ T₀ '' S)
    (hM : 4 * θ ^ 2 * (N / d) ^ γ * (h * ‖(T₀.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) ≤
      c * M) :
    ∃ (j : ℕ) (T : E ≃ᵃ[ℝ] E), N ≤ d * (1 + t) ^ j ∧
      ball 0 r ⊆ T '' convexSection Ω u y m (2 * h / 2 ^ j) ∧
      T '' convexSection Ω u y m (2 * h / 2 ^ j) ⊆ ball 0 1 ∧
      c * M < h / 2 ^ j * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 ∧
      h / 2 ^ j * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 ≤ 8 / r ^ 2 * (c * M) := by
  classical
  obtain ⟨T, hrT, hT1, hT⟩ := Nat.find_spec hex
  set j := Nat.find hex with hj
  set L := ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖
  -- At the first heights the numbers `(h / 2 ^ j) ‖T.linear‖²` are still small.
  have hNj : N ≤ d * (1 + t) ^ j := by
    by_contra! hlt
    have h2j : (2 : ℝ) ^ j ≤ (N / d) ^ γ := by
      rw [← htγ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm γ,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀' hd).2 hlt.le) hγ
    refine hT.not_ge ((hu.div_two_pow_mul_norm_sq_le hy hh hθ j hS hT₀ hT1).trans (le_trans ?_ hM))
    gcongr
  have hj0 : j ≠ 0 := fun h0 => by
    rw [h0, pow_zero, mul_one] at hNj
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  obtain ⟨T', hrT', hT1'⟩ := hnorm i
  set L' := ‖(T'.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖
  have hT' : h / 2 ^ i * L' ^ 2 ≤ c * M := by
    by_contra! hlt
    exact Nat.find_min hex (hj ▸ hi ▸ i.lt_succ_self) ⟨T', hrT', hT1', hlt⟩
  refine ⟨j, T, hNj, hrT, hT1, hT, ?_⟩
  have hij : 2 * h / 2 ^ j ≤ 2 * h / 2 ^ i := by
    rw [hi]
    gcongr
    exacts [one_le_two, i.le_succ]
  have h1 := hu.mul_norm_linear_le_of_subset_convexSection hy (by positivity) hij hr subset_rfl hrT'
    hT1
  have h2 : L ≤ 4 / r * L' := by
    have : 2 * h / 2 ^ j / (2 * h / 2 ^ i) * r * L = r * L / 2 := by
      rw [hi, Nat.succ_eq_add_one, pow_succ]
      field_simp
    rw [this] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  calc h / 2 ^ j * L ^ 2 ≤ h / 2 ^ j * (4 / r * L') ^ 2 := by gcongr
    _ = 8 / r ^ 2 * (h / 2 ^ i * L' ^ 2) := by
        rw [hi, Nat.succ_eq_add_one, pow_succ]
        field_simp
        ring
    _ ≤ 8 / r ^ 2 * (c * M) := by gcongr

end TauCeti
