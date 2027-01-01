/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.Sets.KuratowskiLimit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Persistence of intersections with converging sets under a maximum principle

Let closed sets `C n` in a locally compact metric space `X` converge to `Z` in the sense of
Kuratowski, and let `u : ℂ → X` be continuous on a compact set `D ⊆ ℂ`, meeting `Z` only at interior
points of `D`. In general `u` may miss every `C n`. This file shows that it eventually meets `C n`
if the distance from `u z` to `C n` obeys a maximum principle near the points that `u` sends into
`Z`, formulated through a comparable function `F`, a *closest point penalty*
(`TauCeti.IsClosestPointPenaltyAt`). For pseudoholomorphic curves in an almost complex
four-manifold, such a function comes from `TauCeti.exists_forall_not_eventually_le`.

## The argument

Suppose that `u` misses `C n` on `D` for arbitrarily large `n`, and let `m n > 0` be the least
distance from `u z` to `C n` over `z ∈ D`; it tends to `0`. Call a point of `D` fast if near it the
distance is, on a logarithmic scale, as small as the minimum: no bound `m n ^ (1 - δ)` with `δ > 0`
holds from some index on. Fast points exist, they form a compact set, and `u` sends them into `Z`,
so they are interior. At a fast point `z₀` of largest real part the distance decays slowly to the
right of `z₀`. Compare the logarithm of the penalty on a small disc about `z₀` with `log (m n)`
times a multiple of the quadratic function `s + B s² - t²` of `z - z₀ = s + i t`, which is negative
at the remaining points of the boundary circle. The comparison function has a large Laplacian, so
the minimum of the difference is on the boundary, and the distance decays slowly at `z₀` as well, a
contradiction.

On the logarithmic scale a bounded factor disappears in the limit. So the penalty need only be
comparable to the squared distance, and can be chosen separately near each point.

## Main definitions

* `TauCeti.IsClosestPointPenaltyAt`: a function comparable to the squared distance from `u z` to
  points of the sets `C n`, with a maximum principle.

## Main results

* `TauCeti.eventually_exists_mem_of_isClosestPointPenaltyAt`: `u` eventually meets the sets
  `C n`.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

/-! ### The quadratic weight -/

/-- The quadratic weight `s + B s² - t²` for `z - c = s + i t`. Its Laplacian is `2 B - 2`, and on a
small circle about `c` it is negative where `s ≤ 0`. -/
private noncomputable def weight (B : ℝ) (c z : ℂ) : ℝ :=
  (z - c).re + B * (z - c).re ^ 2 - (z - c).im ^ 2

private theorem contDiff_weight (B : ℝ) (c : ℂ) : ContDiff ℝ 2 (weight B c) := by
  have h1 : ContDiff ℝ 2 fun z : ℂ ↦ (z - c).re :=
    Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ 2 fun z : ℂ ↦ (z - c).im :=
    Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (h1.add (contDiff_const.mul (h1.pow 2))).sub (h2.pow 2)

private theorem hasFDerivAt_weight (B : ℝ) (c z : ℂ) :
    HasFDerivAt (weight B c) ((1 + 2 * B * (z - c).re) • Complex.reCLM -
      (2 * (z - c).im) • Complex.imCLM) z := by
  have h1 : HasFDerivAt (fun z : ℂ ↦ (z - c).re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  have h2 : HasFDerivAt (fun z : ℂ ↦ (z - c).im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  refine ((h1.add ((h1.pow 2).const_mul B)).sub (h2.pow 2)).congr_fderiv ?_
  ext w
  simp
  ring

private theorem fderiv_smul_weight (a B : ℝ) (c : ℂ) :
    fderiv ℝ (fun z ↦ a * weight B c z) = fun z ↦ a • ((1 + 2 * B * (z - c).re) • Complex.reCLM -
      (2 * (z - c).im) • Complex.imCLM) :=
  funext fun z ↦ ((hasFDerivAt_weight B c z).const_mul a).fderiv

/-- The Laplacian of `a` times the weight is `a (2 B - 2)`. -/
private theorem laplacian_smul_weight (a B : ℝ) (c z : ℂ) :
    fderiv ℝ (fderiv ℝ fun z ↦ a * weight B c z) z 1 1 +
      fderiv ℝ (fderiv ℝ fun z ↦ a * weight B c z) z Complex.I Complex.I = a * (2 * B - 2) := by
  have h1 : HasFDerivAt (fun z : ℂ ↦ 1 + 2 * B * (z - c).re) ((2 * B) • Complex.reCLM) z :=
    ((Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)).const_mul _).const_add _
  have h2 : HasFDerivAt (fun z : ℂ ↦ 2 * (z - c).im) ((2 : ℝ) • Complex.imCLM) z :=
    (Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)).const_mul _
  have h3 : HasFDerivAt (fun z : ℂ ↦ a • ((1 + 2 * B * (z - c).re) • Complex.reCLM -
      (2 * (z - c).im) • Complex.imCLM)) _ z :=
    ((h1.smul_const Complex.reCLM).sub (h2.smul_const Complex.imCLM)).const_smul a
  rw [fderiv_smul_weight, h3.fderiv]
  simp
  ring

/-- On the disc of radius `r ≤ 1 / (2 B)` the gradient of `a` times the weight is at most `3 a`. -/
private theorem norm_fderiv_smul_weight_le {a B : ℝ} (ha : 0 ≤ a) {c z : ℂ} {r : ℝ} (hB : 1 ≤ B)
    (hr : 2 * B * r ≤ 1) (hz : ‖z - c‖ ≤ r) :
    ‖fderiv ℝ (fun z ↦ a * weight B c z) z‖ ≤ 3 * a := by
  have hs := (Complex.abs_re_le_norm (z - c)).trans hz
  have ht := (Complex.abs_im_le_norm (z - c)).trans hz
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hz
  rw [fderiv_smul_weight]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw1 := Complex.abs_re_le_norm w
  have hw2 := Complex.abs_im_le_norm w
  have e : (a • ((1 + 2 * B * (z - c).re) • Complex.reCLM - (2 * (z - c).im) • Complex.imCLM)) w
      = a * ((1 + 2 * B * (z - c).re) * w.re - (2 * (z - c).im) * w.im) := by simp
  rw [e, norm_mul, Real.norm_of_nonneg ha, mul_comm 3 a, mul_assoc a 3, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ ha
  have k1 : |1 + 2 * B * (z - c).re| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * B)]
    nlinarith
  have k2 : |2 * (z - c).im| ≤ 1 := by
    rw [abs_mul, abs_two]
    nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [mul_le_mul k1 hw1 (abs_nonneg _) zero_le_two,
    mul_le_mul k2 hw2 (abs_nonneg _) zero_le_one]

/-- On the disc of radius `r ≤ 1 / (2 B)` the weight is at most `1` in absolute value. -/
private theorem abs_weight_le_one {B : ℝ} {c z : ℂ} {r : ℝ} (hB : 1 ≤ B)
    (hr : 2 * B * r ≤ 1) (hz : ‖z - c‖ ≤ r) : |weight B c z| ≤ 1 := by
  have hs := abs_le.1 ((Complex.abs_re_le_norm (z - c)).trans hz)
  have ht := abs_le.1 ((Complex.abs_im_le_norm (z - c)).trans hz)
  have hr2 : r ≤ 1 / 2 := by nlinarith
  have h1 : (z - c).re ^ 2 ≤ r ^ 2 := sq_le_sq' hs.1 hs.2
  have h2 : (z - c).im ^ 2 ≤ r ^ 2 := sq_le_sq' ht.1 ht.2
  have h3 : B * (z - c).re ^ 2 ≤ r / 2 := by nlinarith
  rw [weight, abs_le]
  constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ B) (sq_nonneg (z - c).re),
    sq_nonneg (z - c).im]

/-- On the circle of radius `r ≤ 1 / (2 B)` about `c`, the points where the weight is at least
`-r² / 4` lie strictly to the right of `c`. -/
private theorem re_lt_of_lt_weight {B : ℝ} {c z : ℂ} {r : ℝ} (hB : 1 ≤ B) (hr0 : 0 < r)
    (hr : 2 * B * r ≤ 1) (hz : ‖z - c‖ = r) (h : -(r ^ 2 / 4) ≤ weight B c z) : c.re < z.re := by
  by_contra hcz
  have hs : (z - c).re ≤ 0 := by rw [Complex.sub_re]; linarith
  have hs' := abs_le.1 ((Complex.abs_re_le_norm (z - c)).trans hz.le)
  have hsq : (z - c).re ^ 2 + (z - c).im ^ 2 = r ^ 2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]; ring
  have hr2 : r ≤ 1 / 2 := by nlinarith
  have h1 : B * (z - c).re ^ 2 ≤ -(z - c).re / 2 := by nlinarith
  rw [weight] at h
  nlinarith

/-! ### Comparison on a small disc -/

variable {ι X : Type*} [PseudoMetricSpace X]

/-- `F` is a **closest point penalty** near `z₀` for a map `u : ℂ → X` to a metric space and sets
`C n`, with constant `K`: near `(z₀, u z₀)` the function `F (z, p)` is continuous and comparable to
the squared distance from `u z` to `p`, and it obeys a maximum principle. Namely, if `p ∈ C n` and
`u z ∉ C n`, and if the Laplacian of a `C²` weight `ψ` at `z` is large compared with its gradient,
which in turn is small compared with the inverse distance, then `F (x, q) e^{-ψ(x)}`, for `q ∈ C n`,
has no local minimum at `(z, p)`. The same `K` serves all `n`. -/
structure IsClosestPointPenaltyAt (C : ι → Set X) (u : ℂ → X) (z₀ : ℂ) (K : ℝ) (F : ℂ × X → ℝ) :
    Prop where
  /-- The constant is at least `1`. -/
  one_le : 1 ≤ K
  /-- The penalty is continuous near `(z₀, u z₀)`. -/
  eventually_continuousAt : ∀ᶠ y in 𝓝 (z₀, u z₀), ContinuousAt F y
  /-- The squared distance is at most `K` times the penalty. -/
  eventually_sq_le : ∀ᶠ y in 𝓝 (z₀, u z₀), dist (u y.1) y.2 ^ 2 ≤ K * F y
  /-- The penalty is at most `K` times the squared distance. -/
  eventually_le_sq : ∀ᶠ y in 𝓝 (z₀, u z₀), F y ≤ K * dist (u y.1) y.2 ^ 2
  /-- The weighted penalty has no local minimum where the Laplacian of the weight is large. -/
  eventually_not_min : ∀ᶠ y in 𝓝 (z₀, u z₀), ∀ n, y.2 ∈ C n → u y.1 ∉ C n →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → K * F y * (1 + ‖fderiv ℝ ψ y.1‖) ^ 2 < 1 →
      K * (1 + ‖fderiv ℝ ψ y.1‖) <
        fderiv ℝ (fderiv ℝ ψ) y.1 1 1 + fderiv ℝ (fderiv ℝ ψ) y.1 Complex.I Complex.I →
      ¬ ∀ᶠ x in 𝓝 y.1 ×ˢ 𝓝[C n] y.2, F y * Real.exp (ψ x.1 - ψ y.1) ≤ F x

/-- The smallness conditions imposed on the minimal distance `m`. -/
private theorem eventually_small {K κ δ η : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ m in 𝓝[>] (0 : ℝ), m < 1 ∧ 4 * K ^ 2 * m ^ (κ / 2) < 1 ∧
      4 * K ^ 2 * m ^ (1 / 2 : ℝ) * (1 + 3 * (-(δ * Real.log m))) ^ 2 < 1 ∧
      1 < -(δ * Real.log m) ∧ 4 * K ^ 2 * m ^ (1 / 2 : ℝ) < η ^ 2 ∧
      2 * m ^ (1 / 2 : ℝ) < η := by
  have hpow {e : ℝ} (he : 0 < e) : Tendsto (fun m : ℝ ↦ m ^ e) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const he.le).tendsto 0
    rw [Real.zero_rpow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun m : ℝ ↦ Real.log m * m ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h3 : Tendsto (fun m : ℝ ↦ 4 * K ^ 2 * m ^ (1 / 2 : ℝ) *
      (1 + 3 * (-(δ * Real.log m))) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (((hpow (e := 1 / 4) (by norm_num)).sub (hlog.const_mul (3 * δ))).pow 2).const_mul
      (4 * K ^ 2)
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    have e : m ^ (1 / 2 : ℝ) = (m ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm)]; norm_num
    rw [e]; ring
  have h4 : Tendsto (fun m ↦ -(δ * Real.log m)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hδ)
  have h2 := (hpow (half_pos hκ)).const_mul (4 * K ^ 2)
  have h5 := (hpow (e := 1 / 2) (by norm_num)).const_mul (4 * K ^ 2)
  have h6 := (hpow (e := 1 / 2) (by norm_num)).const_mul 2
  rw [mul_zero] at h2 h5 h6
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos), h2.eventually_lt_const one_pos,
    h3.eventually_lt_const one_pos, h4.eventually_gt_atTop 1,
    h5.eventually_lt_const (pow_pos hη 2), h6.eventually_lt_const hη] with m a b c d e f
  exact ⟨a, b, c, d, e, f⟩

/-- A lower bound for the distance, as a power of `m`, gives one for the weighted penalty. -/
private theorem rpow_le_penalty {K d f m e : ℝ} (hm : 0 < m) {s t : ℝ}
    (hd : m ^ s ≤ d) (hf : d ^ 2 ≤ K * f) (hst : 2 * s + t ≤ e) (hm1 : m < 1) :
    m ^ e ≤ K * (f * m ^ t) := by
  have h1 : m ^ e ≤ m ^ (2 * s + t) := Real.rpow_le_rpow_of_exponent_ge hm hm1.le hst
  have h2 : m ^ (2 * s + t) = (m ^ s) ^ 2 * m ^ t := by
    rw [Real.rpow_add hm, mul_comm 2 s, Real.rpow_mul hm.le, Real.rpow_ofNat]
  have h3 : (m ^ s) ^ 2 ≤ K * f := (pow_le_pow_left₀ (Real.rpow_nonneg hm.le _) hd 2).trans hf
  calc m ^ e ≤ (m ^ s) ^ 2 * m ^ t := h1.trans h2.le
    _ ≤ K * f * m ^ t := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hm.le _)
    _ = _ := mul_assoc _ _ _

/-- An upper bound for the distance, as a power of `m`, gives one for the weighted penalty. -/
private theorem penalty_le_rpow {K d f m e : ℝ} (hK : 1 ≤ K) (hm : 0 < m) {s t : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ 2 * m ^ s) (hf : f ≤ K * d ^ 2) (hst : e ≤ 2 * s + t) (hm1 : m < 1) :
    f * m ^ t ≤ 4 * K * m ^ e := by
  have h1 : m ^ (2 * s + t) ≤ m ^ e := Real.rpow_le_rpow_of_exponent_ge hm hm1.le hst
  have h2 : m ^ (2 * s + t) = (m ^ s) ^ 2 * m ^ t := by
    rw [Real.rpow_add hm, mul_comm 2 s, Real.rpow_mul hm.le, Real.rpow_ofNat]
  have h3 : d ^ 2 ≤ (2 * m ^ s) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  calc f * m ^ t ≤ K * (2 * m ^ s) ^ 2 * m ^ t := by
        refine mul_le_mul_of_nonneg_right (hf.trans ?_) (Real.rpow_nonneg hm.le _)
        exact mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = 4 * K * m ^ (2 * s + t) := by rw [h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

/-- The weighted penalty attains its minimum over a closed disc and the part of a closed set in a
compact set, and the minimum is at most the value at any given point. -/
private theorem exists_penalty_le {S A : Set X} (hS : IsClosed S) (hA : IsCompact A) {z₀ : ℂ}
    {r : ℝ} {F : ℂ × X → ℝ} (hF : ∀ z ∈ closedBall z₀ r, ∀ p ∈ A, ContinuousAt F (z, p))
    {g : ℂ → ℝ} (hg : Continuous g) {z' : ℂ} {p' : X} (hz' : z' ∈ closedBall z₀ r)
    (hp' : p' ∈ S ∩ A) :
    ∃ z ∈ closedBall z₀ r, ∃ p ∈ S ∩ A, F (z, p) * g z ≤ F (z', p') * g z' ∧
      ∀ w ∈ closedBall z₀ r, ∀ q ∈ S ∩ A, F (z, p) * g z ≤ F (w, q) * g w := by
  obtain ⟨⟨z, p⟩, ⟨hz, hp⟩, hmin⟩ := ((isCompact_closedBall z₀ r).prod
    (hA.inter_left hS)).exists_isMinOn ⟨(z', p'), hz', hp'⟩
    (f := fun y : ℂ × X ↦ F y * g y.1) (ContinuousOn.mul
      (fun y hy ↦ (hF y.1 hy.1 y.2 hy.2.2).continuousWithinAt)
      (hg.comp continuous_fst).continuousOn)
  exact ⟨z, hz, p, hp, hmin ⟨hz', hp'⟩, fun w hw q hq ↦ hmin (a := (w, q)) ⟨hw, hq⟩⟩

/-- The weighted penalty has no minimum at a point `z` of the open disc where it is as small as the
competitor of `lt_infDist_of_penalty` forces it to be. Here `ψ = -δ log m · w` with `w` the
quadratic weight. -/
private theorem not_forall_penalty_le {S A : Set X} {u : ℂ → X} {z₀ z : ℂ} {p : X}
    {K r η δ κ m : ℝ} {F : ℂ × X → ℝ} (hK : 1 ≤ K) (hr : 2 * (2 * K + 1) * r ≤ 1)
    (hz : z ∈ ball z₀ r) (hF1 : dist (u z) p ^ 2 ≤ K * F (z, p))
    (htest : ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → K * F (z, p) * (1 + ‖fderiv ℝ ψ z‖) ^ 2 < 1 →
      K * (1 + ‖fderiv ℝ ψ z‖) <
        fderiv ℝ (fderiv ℝ ψ) z 1 1 + fderiv ℝ (fderiv ℝ ψ) z Complex.I Complex.I →
      ¬ ∀ᶠ x in 𝓝 z ×ˢ 𝓝[S] p, F (z, p) * Real.exp (ψ x.1 - ψ z) ≤ F x)
    (hη : 0 < η) (hm0 : 0 < m) (hm1 : m < 1)
    (hm3 : 4 * K ^ 2 * m ^ (1 / 2 : ℝ) * (1 + 3 * (-(δ * Real.log m))) ^ 2 < 1)
    (hm4 : 1 < -(δ * Real.log m)) (hm5 : 4 * K ^ 2 * m ^ (1 / 2 : ℝ) < η ^ 2)
    (hAη : dist (u z) p < η → A ∈ 𝓝 p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ1 : κ ≤ 1 / 4)
    (hval : F (z, p) * m ^ (δ * weight (2 * K + 1) z₀ z) ≤ 4 * K * m ^ (2 - κ / 2)) :
    ¬ ∀ w ∈ closedBall z₀ r, ∀ q ∈ S ∩ A,
      F (z, p) * Real.exp (-(-(δ * Real.log m) * weight (2 * K + 1) z₀ z)) ≤
        F (w, q) * Real.exp (-(-(δ * Real.log m) * weight (2 * K + 1) z₀ w)) := by
  intro hmin
  set a := -(δ * Real.log m)
  set B := 2 * K + 1
  have hB1 : 1 ≤ B := by linarith
  have hzr : ‖z - z₀‖ ≤ r := (mem_ball_iff_norm.1 hz).le
  have hF0 : 0 ≤ F (z, p) := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hF1) (by linarith)
  have hFs : K * F (z, p) ≤ 4 * K ^ 2 * m ^ (1 / 2 : ℝ) := by
    have h1 : m ≤ m ^ (δ * weight B z₀ z) := by
      have h := (abs_le.1 (abs_weight_le_one hB1 hr hzr)).2
      calc m = m ^ (1 : ℝ) := (Real.rpow_one m).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (by nlinarith)
    have h2 : m ^ (2 - κ / 2) ≤ m ^ (1 / 2 : ℝ) * m := by
      rw [← Real.rpow_add_one hm0.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (by linarith)
    have h3 : F (z, p) * m ≤ 4 * K * m ^ (1 / 2 : ℝ) * m := by
      rw [mul_assoc _ _ m]
      exact (mul_le_mul_of_nonneg_left h1 hF0).trans (hval.trans
        (mul_le_mul_of_nonneg_left h2 (by linarith)))
    have h4 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h3 hm0) (by linarith : 0 ≤ K)
    linarith
  have hpη : A ∈ 𝓝 p := by
    exact hAη (lt_of_pow_lt_pow_left₀ 2 hη.le (hF1.trans_lt (hFs.trans_lt hm5)))
  have hgrad : ‖fderiv ℝ (fun z ↦ a * weight B z₀ z) z‖ ≤ 3 * a :=
    norm_fderiv_smul_weight_le (by linarith) hB1 hr hzr
  refine htest (fun z ↦ a * weight B z₀ z) (contDiff_const.mul (contDiff_weight B z₀)) ?_ ?_ ?_
  · refine lt_of_le_of_lt (mul_le_mul hFs (pow_le_pow_left₀ (by positivity)
      (add_le_add_right hgrad 1) 2) (by positivity) (by positivity)) hm3
  · rw [laplacian_smul_weight]
    nlinarith [mul_le_mul_of_nonneg_left hgrad (by linarith : 0 ≤ K)]
  · filter_upwards [prod_mem_prod (isOpen_ball.mem_nhds hz)
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hpη))] with x hx
    have h := hmin x.1 (ball_subset_closedBall hx.1) x.2 hx.2
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (a * weight B z₀ x.1))
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at h'
    rwa [sub_eq_neg_add]

/-- On the boundary circle the weighted penalty is at least `m ^ (2 - δ r² / 4)`, up to the
constant. -/
private theorem rpow_le_penalty_of_mem_sphere {K d f m r δ : ℝ} {z z₀ : ℂ} (hK : 1 ≤ K)
    (hm0 : 0 < m) (hm1 : m < 1) (hr : 2 * (2 * K + 1) * r ≤ 1) (hδ : 0 < δ) (hr2 : r ^ 2 ≤ 1)
    (hz : ‖z - z₀‖ ≤ r) (hd : m ≤ d)
    (hd' : -(r ^ 2 / 4) ≤ weight (2 * K + 1) z₀ z → m ^ (1 - δ) ≤ d) (hf : d ^ 2 ≤ K * f) :
    m ^ (2 - δ * r ^ 2 / 4) ≤ K * (f * m ^ (δ * weight (2 * K + 1) z₀ z)) := by
  by_cases hwz : -(r ^ 2 / 4) ≤ weight (2 * K + 1) z₀ z
  · refine rpow_le_penalty hm0 (hd' hwz) hf ?_ hm1
    have h1 := (abs_le.1 (abs_weight_le_one (by linarith) hr hz)).2
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    nlinarith
  · refine rpow_le_penalty (s := 1) hm0 (by rwa [Real.rpow_one]) hf ?_ hm1
    have := mul_le_mul_of_nonneg_left (not_le.1 hwz).le hδ.le
    linarith

/-- **The comparison step for one set.** Let `m` be a small lower bound for the distance from `u z`
to `S` on the disc of radius `r` about `z₀`, and suppose that the distance is at least `m ^ (1 - δ)`
on the part of the boundary circle where the quadratic weight is not very negative. Then near `z₀`
the distance is larger than `m ^ (1 - δ r² / 32)`. -/
private theorem lt_infDist_of_penalty {S A : Set X} (hS : IsClosed S) (hA : IsCompact A)
    {u : ℂ → X} {z₀ : ℂ} {K r η δ m : ℝ} {F : ℂ × X → ℝ} (hK : 1 ≤ K) (hr0 : 0 < r)
    (hr : 2 * (2 * K + 1) * r ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : ∀ z ∈ closedBall z₀ r, ∀ p ∈ A, ContinuousAt F (z, p))
    (hF1 : ∀ z ∈ closedBall z₀ r, ∀ p ∈ A, dist (u z) p ^ 2 ≤ K * F (z, p))
    (hF2 : ∀ z ∈ closedBall z₀ r, ∀ p ∈ A, F (z, p) ≤ K * dist (u z) p ^ 2)
    (htest : ∀ z ∈ closedBall z₀ r, ∀ p ∈ A, p ∈ S → u z ∉ S →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → K * F (z, p) * (1 + ‖fderiv ℝ ψ z‖) ^ 2 < 1 →
      K * (1 + ‖fderiv ℝ ψ z‖) <
        fderiv ℝ (fderiv ℝ ψ) z 1 1 + fderiv ℝ (fderiv ℝ ψ) z Complex.I Complex.I →
      ¬ ∀ᶠ x in 𝓝 z ×ˢ 𝓝[S] p, F (z, p) * Real.exp (ψ x.1 - ψ z) ≤ F x)
    (hAη : ∀ z ∈ closedBall z₀ r, ∀ p, dist (u z) p < η → A ∈ 𝓝 p)
    (hm0 : 0 < m) (hm1 : m < 1) (hm2 : 4 * K ^ 2 * m ^ (δ * r ^ 2 / 4 / 2) < 1)
    (hm3 : 4 * K ^ 2 * m ^ (1 / 2 : ℝ) * (1 + 3 * (-(δ * Real.log m))) ^ 2 < 1)
    (hm4 : 1 < -(δ * Real.log m)) (hm5 : 4 * K ^ 2 * m ^ (1 / 2 : ℝ) < η ^ 2)
    (hm6 : 2 * m ^ (1 / 2 : ℝ) < η) (hlow : ∀ z ∈ closedBall z₀ r, m ≤ infDist (u z) S)
    (hT : ∀ z ∈ sphere z₀ r, -(r ^ 2 / 4) ≤ weight (2 * K + 1) z₀ z →
      m ^ (1 - δ) ≤ infDist (u z) S)
    {z' : ℂ} (hz' : z' ∈ closedBall z₀ r)
    (hw' : |weight (2 * K + 1) z₀ z'| ≤ r ^ 2 / 16) :
    m ^ (1 - δ * r ^ 2 / 32) < infDist (u z') S := by
  by_contra! hcon
  set a := -(δ * Real.log m) with ha
  set B := 2 * K + 1
  have hr1 : r ≤ 1 := by nlinarith
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
  set κ := δ * r ^ 2 / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 4 := by rw [hκ]; nlinarith
  have hexp (z : ℂ) : Real.exp (-(a * weight B z₀ z)) = m ^ (δ * weight B z₀ z) := by
    rw [Real.rpow_def_of_pos hm0]; congr 1; rw [ha]; ring
  have hηpos : 0 < η := lt_of_le_of_lt (by positivity) hm6
  -- a competitor close to the centre
  have hD0 : 0 < infDist (u z') S := hm0.trans_le (hlow z' hz')
  have hD1 : m ^ (1 - δ * r ^ 2 / 32) ≤ m ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (by nlinarith)
  have hSne : S.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by simp [h] at hD0
  obtain ⟨p', hp'S, hp'⟩ := (infDist_lt_iff hSne).1
    (show infDist (u z') S < 2 * infDist (u z') S by linarith)
  have hp'A : p' ∈ A := mem_of_mem_nhds (hAη z' hz' p' (by linarith))
  have hd' : dist (u z') p' ≤ 2 * m ^ (1 - δ * r ^ 2 / 32) := by linarith
  obtain ⟨z, hz, p, ⟨hpS, hpA⟩, hle, hmin⟩ := exists_penalty_le (F := F) hS hA hF
    (g := fun z ↦ Real.exp (-(a * weight B z₀ z)))
    (Real.continuous_exp.comp (continuous_const.mul (contDiff_weight B z₀).continuous).neg)
    hz' ⟨hp'S, hp'A⟩
  simp only [hexp] at hle
  have hval : F (z, p) * m ^ (δ * weight B z₀ z) ≤ 4 * K * m ^ (2 - κ / 2) := by
    refine hle.trans (penalty_le_rpow hK hm0 dist_nonneg hd' (hF2 z' hz' p' hp'A) ?_ hm1)
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hw') hδ.le
    rw [hκ]; linarith
  have hDz : infDist (u z) S ≤ dist (u z) p :=
    infDist_le_dist_of_mem hpS
  have hzS : u z ∉ S := fun hmem ↦ by
    have := hlow z hz
    rw [infDist_zero_of_mem hmem] at this
    linarith
  -- the minimiser is interior
  have hzi : z ∈ ball z₀ r := by
    refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hz) fun hzr ↦ ?_)
    have hlowz := rpow_le_penalty_of_mem_sphere hK hm0 hm1 hr hδ hr2 (mem_closedBall_iff_norm.1 hz)
      ((hlow z hz).trans hDz) (fun h ↦ (hT z hzr h).trans hDz) (hF1 z hz p hpA)
    rw [← hκ] at hlowz
    have h2 : m ^ (2 - κ / 2) = m ^ (2 - κ) * m ^ (κ / 2) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    have h3 : 0 < m ^ (2 - κ) := Real.rpow_pos_of_pos hm0 _
    have h4 := hlowz.trans (mul_le_mul_of_nonneg_left hval (by linarith : 0 ≤ K))
    rw [h2] at h4
    nlinarith
  exact not_forall_penalty_le hK hr hzi (hF1 z hz p hpA) (htest z hz p hpA hpS hzS) hηpos hm0 hm1
    hm3 hm4 hm5 (hAη z hz p) hδ hδ1 hκ1 hval hmin

/-- **The comparison step, uniformly in the sets.** There is a disc about `z₀`, and a compact part
`T` of its boundary lying strictly to the right of `z₀`, such that a lower bound `m ^ (1 - δ)` for
the distance on `T` improves the trivial lower bound `m` near `z₀` to a smaller power of `m`, for
all small `m`. -/
private theorem IsClosestPointPenaltyAt.exists_radius [LocallyCompactSpace X] {C : ι → Set X}
    (hC : ∀ n, IsClosed (C n)) {u : ℂ → X} {z₀ : ℂ} {K : ℝ} {F : ℂ × X → ℝ}
    (h : IsClosestPointPenaltyAt C u z₀ K F) {N : Set ℂ} (hN : N ∈ 𝓝 z₀) (hu : ContinuousAt u z₀) :
    ∃ r > 0, closedBall z₀ r ⊆ N ∧ ∃ T ⊆ closedBall z₀ r, IsCompact T ∧ (∀ z ∈ T, z₀.re < z.re) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ μ : ℝ, 0 < μ ∧ ∃ W ∈ 𝓝 z₀, ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ n,
        (∀ z ∈ closedBall z₀ r, m ≤ infDist (u z) (C n)) →
        (∀ z ∈ T, m ^ (1 - δ) ≤ infDist (u z) (C n)) →
        ∀ z ∈ W, m ^ (1 - μ) < infDist (u z) (C n) := by
  have hK := h.one_le
  -- a product neighbourhood on which every local property holds
  obtain ⟨U, hU, A₀, hA₀, hUA⟩ := mem_nhds_prod_iff.1 (h.eventually_continuousAt.and
    (h.eventually_sq_le.and (h.eventually_le_sq.and h.eventually_not_min)))
  obtain ⟨A, hA, hAA₀, hAc⟩ := local_compact_nhds hA₀
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hA)
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hN hU)
    (hu (ball_mem_nhds (u z₀) (half_pos hε))))
  set r := min (r₁ / 2) (1 / (2 * (2 * K + 1)))
  have hr0 : 0 < r := lt_min (half_pos hr₁) (by positivity)
  have hr2 : 2 * (2 * K + 1) * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (r₁ / 2) (1 / (2 * (2 * K + 1))))
      (by positivity : 0 ≤ 2 * (2 * K + 1))
    rwa [mul_one_div_cancel (by positivity)] at this
  have hsub : closedBall z₀ r ⊆ ball z₀ r₁ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))
  have hgood (z) (hz : z ∈ closedBall z₀ r) (p) (hp : p ∈ A) := hUA
    (mk_mem_prod (hr₁U (hsub hz)).1.2 (hAA₀ hp))
  have hclose (z) (hz : z ∈ closedBall z₀ r) : dist (u z) (u z₀) < ε / 2 :=
    (hr₁U (hsub hz)).2
  set w := weight (2 * K + 1) z₀ with hw
  have hwc : Continuous w := (contDiff_weight _ _).continuous
  refine ⟨r, hr0, fun z hz ↦ (hr₁U (hsub hz)).1.1, {z ∈ sphere z₀ r | -(r ^ 2 / 4) ≤ w z},
    fun z hz ↦ sphere_subset_closedBall hz.1, (isCompact_sphere z₀ r).inter_right
      (isClosed_le continuous_const hwc), fun z hz ↦ re_lt_of_lt_weight (by linarith) hr0 hr2
      (mem_sphere_iff_norm.1 hz.1) hz.2, fun δ hδ hδ1 ↦ ?_⟩
  refine ⟨δ * r ^ 2 / 32, by positivity, closedBall z₀ r ∩ {z | |w z| ≤ r ^ 2 / 16},
    inter_mem (closedBall_mem_nhds _ hr0) ?_, ?_⟩
  · refine (hwc.abs.tendsto z₀).eventually_le_const ?_
    simp only [hw, weight, sub_self, Complex.zero_re, Complex.zero_im]
    norm_num
    exact pow_pos hr0 2
  · filter_upwards [eventually_small (K := K) (show 0 < δ * r ^ 2 / 4 by positivity) hδ
      (half_pos hε),
      self_mem_nhdsWithin] with m ⟨h1, h2, h3, h4, h5, h6⟩ hm0 n hlow hT z hz
    refine lt_infDist_of_penalty (hC n) hAc hK hr0 hr2 hδ hδ1 (fun z hz p hp ↦ (hgood z hz p hp).1)
      (fun z hz p hp ↦ (hgood z hz p hp).2.1) (fun z hz p hp ↦ (hgood z hz p hp).2.2.1)
      (fun z hz p hp ↦ (hgood z hz p hp).2.2.2 n) (fun z hz p hp ↦ ?_)
      hm0 h1 h2 h3 h4 h5 h6 hlow (fun z hz hwz ↦ hT z ⟨hz, hwz⟩) hz.1 hz.2
    refine mem_interior_iff_mem_nhds.1 (hεA ?_)
    have h7 := dist_triangle_left p (u z₀) (u z)
    have h8 := hclose z hz
    rw [mem_ball]
    linarith

/-! ### The limit -/

/-- The distances from a point of a Kuratowski limit to the sets tend to `0`. -/
private theorem tendsto_infDist_nhds_zero {l : Filter ι} {C : ι → Set X} {Z : Set X}
    (hZ : IsKuratowskiLimit l C Z) {x : X} (hx : x ∈ Z) :
    Tendsto (fun n ↦ infDist x (C n)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le infDist_nonneg,
    fun a ha ↦ ?_⟩
  filter_upwards [hZ.eventually_inter_nonempty x hx (ball x a) (ball_mem_nhds x ha)]
    with n ⟨p, hp, hpx⟩
  exact (infDist_le_dist_of_mem hp).trans_lt (mem_ball'.1 hpx)

/-- The distances from the points near a point outside a Kuratowski limit to the sets are eventually
bounded below. -/
private theorem exists_pos_eventually_le_infDist {l : Filter ι} {C : ι → Set X} {Z : Set X}
    (hZ : IsKuratowskiLimit l C Z) (hne : ∀ᶠ n in l, (C n).Nonempty) {x : X} (hx : x ∉ Z) :
    ∃ c > 0, ∀ᶠ y : ι × X in l ×ˢ 𝓝 x, c ≤ infDist y.2 (C y.1) := by
  obtain ⟨U, hU, hCU⟩ := hZ.exists_mem_nhds_eventually_disjoint x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [prod_mem_prod (inter_mem hCU hne) (ball_mem_nhds x (half_pos hε))]
    with y ⟨⟨h1, h2⟩, h3⟩
  refine (le_infDist h2).2 fun p hp ↦ not_lt.1 fun hlt ↦ disjoint_left.1 h1 hp (hεU ?_)
  have h4 := dist_triangle_left p x y.2
  rw [mem_ball] at h3 ⊢
  linarith

/-- Near `z`, the distance from `u` to the sets `C n` is eventually at least `m n ^ (1 - δ)` for
some `δ > 0`: it is of a larger order than the minimal distance `m n` over `D`. -/
private def IsSlow (l : Filter ι) (C : ι → Set X) (u : ℂ → X) (D : Set ℂ)
    (m : ι → ℝ) (z : ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ᶠ y : ι × ℂ in l ×ˢ 𝓝[D] z, m y.1 ^ (1 - δ) ≤ infDist (u y.2) (C y.1)

/-- The points where the distance decays as fast as `m n` form a closed set. -/
private theorem isClosed_not_isSlow {l : Filter ι} {C : ι → Set X} {u : ℂ → X} {D : Set ℂ}
    (hD : IsClosed D) {m : ι → ℝ} : IsClosed {z ∈ D | ¬ IsSlow l C u D m z} := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  have hzD : z ∈ D := closure_minimal (fun w (hw : w ∈ {z ∈ D | _}) ↦ hw.1) hD hz
  refine ⟨hzD, fun ⟨δ, hδ, hδ1, h⟩ ↦ ?_⟩
  obtain ⟨a, ha, V, hV, haV⟩ := mem_prod_iff.1 h
  obtain ⟨O, hO, hzO, hOV⟩ := mem_nhdsWithin.1 hV
  obtain ⟨w, hwO, _, hw⟩ := mem_closure_iff.1 hz O hO hzO
  refine hw ⟨δ, hδ, hδ1, mem_of_superset (prod_mem_prod ha
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hwO)) self_mem_nhdsWithin)) ?_⟩
  exact fun y hy ↦ haV ⟨hy.1, hOV hy.2⟩

/-- On a compact set of points where the distance is of a larger order than `m n`, one exponent
works. -/
private theorem exists_forall_rate {l : Filter ι} {C : ι → Set X} {u : ℂ → X} {D T : Set ℂ}
    {m : ι → ℝ} (hm : ∀ᶠ n in l, 0 < m n ∧ m n < 1) (hT : IsCompact T) (hTD : T ⊆ D)
    (h : ∀ z ∈ T, IsSlow l C u D m z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ n in l, ∀ z ∈ T, m n ^ (1 - δ) ≤ infDist (u z) (C n) := by
  have hmono {δ δ' : ℝ} (hδ : δ' ≤ δ) {n : ι} (hn : 0 < m n ∧ m n < 1) :
      m n ^ (1 - δ') ≤ m n ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_ge hn.1 hn.2.le (by linarith)
  refine hT.induction_on (p := fun S ↦ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ n in l, ∀ z ∈ S, m n ^ (1 - δ) ≤ infDist (u z) (C n))
    ⟨1, one_pos, le_rfl, by simp⟩ (fun S S' hS ⟨δ, h1, h2, h3⟩ ↦ ⟨δ, h1, h2,
      h3.mono fun n hn z hz ↦ hn z (hS hz)⟩) ?_ ?_
  · rintro S S' ⟨δ, h1, h2, h3⟩ ⟨δ', h1', _, h3'⟩
    refine ⟨min δ δ', lt_min h1 h1', (min_le_left _ _).trans h2, ?_⟩
    filter_upwards [hm, h3, h3'] with n hn h3 h3'
    rintro z (hz | hz)
    · exact (hmono (min_le_left _ _) hn).trans (h3 z hz)
    · exact (hmono (min_le_right _ _) hn).trans (h3' z hz)
  · intro z hz
    obtain ⟨δ, hδ, hδ1, hz'⟩ := h z hz
    obtain ⟨a, ha, V, hV, haV⟩ := mem_prod_iff.1 hz'
    exact ⟨V, nhdsWithin_mono z hTD hV, δ, hδ, hδ1, mem_of_superset ha fun n hn w hw ↦
      haV (mk_mem_prod hn hw)⟩

/-- The distance decays as fast as its minimum `m n` near a cluster point of the minimising
points. -/
private theorem exists_not_isSlow {l : Filter ι} [l.NeBot] {C : ι → Set X} {u : ℂ → X} {D : Set ℂ}
    (hD : IsCompact D) {ζ : ι → ℂ} (hζD : ∀ n, ζ n ∈ D)
    (hm1 : ∀ᶠ n in l, 0 < infDist (u (ζ n)) (C n) ∧ infDist (u (ζ n)) (C n) < 1) :
    ∃ z ∈ D, ¬ IsSlow l C u D (fun n ↦ infDist (u (ζ n)) (C n)) z := by
  set m : ι → ℝ := fun n ↦ infDist (u (ζ n)) (C n)
  obtain ⟨z₂, hz₂, hcl⟩ := hD.exists_mapClusterPt (f := l) (u := ζ)
    (tendsto_principal.2 (.of_forall hζD))
  have hfast : ¬ IsSlow l C u D m z₂ := fun ⟨δ, hδ, _, h⟩ ↦ by
    obtain ⟨a, ha, V, hV, haV⟩ := mem_prod_iff.1 h
    obtain ⟨O, hO, hOV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
    obtain ⟨n, hnO, hna, h0, h1⟩ := ((hcl.frequently hO).and_eventually
      ((eventually_mem_set.2 ha).and hm1)).exists
    have hle : m n ^ (1 - δ) ≤ m n := haV (mk_mem_prod hna (hOV ⟨hnO, hζD n⟩))
    refine hle.not_gt ?_
    calc m n = m n ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_gt h0 h1 (by linarith)
  exact ⟨z₂, hz₂, hfast⟩

/-- **Maps close to a limit of sets meet the sets, when the distance obeys a maximum principle.**
Let closed sets `C n` of a locally compact metric space converge to `Z` in the sense of Kuratowski,
let `u : ℂ → X` be continuous on a compact set `D`, and suppose that `u` meets `Z` on `D`, but only
at interior points of `D`. If at each of these points the distance to the sets `C n` admits a
closest point penalty (`TauCeti.IsClosestPointPenaltyAt`), then eventually `u` meets `C n` on
`D`. -/
theorem eventually_exists_mem_of_isClosestPointPenaltyAt [LocallyCompactSpace X] {l : Filter ι}
    {C : ι → Set X} {Z : Set X} (hZ : IsKuratowskiLimit l C Z) (hC : ∀ n, IsClosed (C n))
    {u : ℂ → X} {D : Set ℂ} (hD : IsCompact D) (hu : ContinuousOn u D) (hmeet : ∃ z ∈ D, u z ∈ Z)
    (hint : ∀ z ∈ D, u z ∈ Z → z ∈ interior D)
    (hpen : ∀ z ∈ D, u z ∈ Z → ∃ K F, IsClosestPointPenaltyAt C u z K F) :
    ∀ᶠ n in l, ∃ z ∈ D, u z ∈ C n := by
  by_contra hcon
  obtain ⟨z₁, hz₁, hz₁Z⟩ := hmeet
  -- restrict to the indices for which `u` misses `C n`
  set l' := l ⊓ 𝓟 {n | ¬ ∃ z ∈ D, u z ∈ C n}
  have : l'.NeBot := frequently_mem_iff_neBot.1 (not_eventually.1 hcon)
  have hmiss : ∀ᶠ n in l', ∀ z ∈ D, u z ∉ C n :=
    mem_inf_of_right (mem_principal.2 fun n hn z hz hz' ↦ hn ⟨z, hz, hz'⟩)
  have hZ' : IsKuratowskiLimit l' C Z := hZ.comp (φ := id) inf_le_left
  have hne : ∀ᶠ n in l', (C n).Nonempty :=
    (hZ'.eventually_inter_nonempty _ hz₁Z univ univ_mem).mono fun n hn ↦ hn.left
  choose ζ hζD hζ using fun n ↦ hD.exists_isMinOn ⟨z₁, hz₁⟩
    ((continuous_infDist_pt (C n)).comp_continuousOn hu)
  set m : ι → ℝ := fun n ↦ infDist (u (ζ n)) (C n)
  have hmle (n) (z) (hz : z ∈ D) : m n ≤ infDist (u z) (C n) := hζ n hz
  have hm0 : ∀ᶠ n in l', 0 < m n :=
    (hmiss.and hne).mono fun n hn ↦ ((hC n).notMem_iff_infDist_pos hn.2).1 (hn.1 _ (hζD n))
  have hmlim : Tendsto m l' (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨squeeze_zero (fun n ↦ infDist_nonneg) (fun n ↦ hmle n z₁ hz₁)
      (tendsto_infDist_nhds_zero hZ' hz₁Z), hm0⟩
  have hm1 : ∀ᶠ n in l', 0 < m n ∧ m n < 1 :=
    hm0.and ((tendsto_nhds_of_tendsto_nhdsWithin hmlim).eventually_lt_const one_pos)
  -- away from `Z` the distances decay slowly
  have hslow (z) (hz : z ∈ D) (hzZ : u z ∉ Z) : IsSlow l' C u D m z := by
    obtain ⟨c, hc, h⟩ := exists_pos_eventually_le_infDist hZ' hne hzZ
    have hsmall : Tendsto (fun n ↦ m n ^ (1 - 1 / 2 : ℝ)) l' (𝓝 0) := by
      have h := ((Real.continuous_rpow_const (q := 1 - 1 / 2) (by norm_num)).tendsto 0).comp
        (tendsto_nhds_of_tendsto_nhdsWithin hmlim)
      rwa [Real.zero_rpow (by norm_num)] at h
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    filter_upwards [(tendsto_id.prodMap (hu z hz)).eventually h,
      tendsto_fst.eventually (hsmall.eventually_le_const hc)] with y h1 h2 using h2.trans h1
  -- the points with the fastest decay form a nonempty compact set
  obtain ⟨z₂, hz₂, hfast⟩ := exists_not_isSlow hD hζD hm1
  -- take one with the largest real part
  have hKc : IsCompact {z ∈ D | ¬ IsSlow l' C u D m z} :=
    hD.of_isClosed_subset (isClosed_not_isSlow hD.isClosed) fun z hz ↦ hz.1
  obtain ⟨z₀, ⟨hz₀, hz₀f⟩, hmax⟩ := hKc.exists_isMaxOn ⟨z₂, hz₂, hfast⟩
    Complex.continuous_re.continuousOn
  have hz₀Z : u z₀ ∈ Z := by_contra fun h ↦ hz₀f (hslow z₀ hz₀ h)
  have hDz₀ : D ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.1 (hint z₀ hz₀ hz₀Z)
  obtain ⟨K, F, hF⟩ := hpen z₀ hz₀ hz₀Z
  obtain ⟨r, _, hrD, T, hTr, hTc, hTre, hrad⟩ := hF.exists_radius hC hDz₀ (hu.continuousAt hDz₀)
  obtain ⟨δ, hδ, hδ1, hδT⟩ := exists_forall_rate hm1 hTc (hTr.trans hrD) fun z hz ↦
    by_contra fun h ↦ (hmax ⟨hrD (hTr hz), h⟩).not_gt (hTre z hz)
  obtain ⟨μ, hμ, W, hW, hev⟩ := hrad δ hδ hδ1
  refine hz₀f ⟨min μ 1, lt_min hμ one_pos, min_le_right _ _, ?_⟩
  filter_upwards [prod_mem_prod (inter_mem (inter_mem (hmlim.eventually hev) hδT) hm1)
    (mem_nhdsWithin_of_mem_nhds hW)] with y ⟨⟨⟨h1, h2⟩, h3, h4⟩, hy⟩
  refine le_trans ?_ (h1 y.1 (fun z hz ↦ hmle _ z (hrD hz)) h2 y.2 hy).le
  exact Real.rpow_le_rpow_of_exponent_ge h3 h4.le (by linarith [min_le_left μ 1])

end TauCeti
