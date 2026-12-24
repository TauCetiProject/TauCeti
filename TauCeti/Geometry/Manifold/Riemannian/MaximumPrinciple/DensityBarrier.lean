/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Sum
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.MeasureTheory.Covering.NetMultiplicity

/-!
# Barriers from density bounds, and uniform bounds through thin sets

Let `M` be a compact Riemannian manifold of dimension `n ≥ 3`, let `h > 0` be a small scale, and let
`q` satisfy

`-Δ q + V q ≤ K / h²`, with `V ≥ 0`.

Where `V ≥ lam / h²` the maximum principle bounds `q` by `K / lam`. This file bounds `q`, uniformly
in `h`, when the potential `V` is allowed to vanish on a set `Z` that looks at most `k`-dimensional
at the scales between `h` and a fixed `σ₀`, where `k < n`. The dimension hypothesis is that some
measure `μ` satisfies

* `μ (closedBall x h) ≥ a h ^ k` at the points `x ∈ Z`;
* `μ (closedBall x σ) ≤ b σ ^ k` for all `x` and all `h ≤ σ ≤ σ₀`.

Some such hypothesis is needed: when `Z` contains a fixed ball, `q` can be of size `h⁻²`.

## The barrier

The density bounds give a finite set of centres in `Z` whose balls of radius `2 h` cover `Z`, and at
most a constant times `(σ / h) ^ k` of which lie in any ball of radius `σ`
(`TauCeti.exists_finset_cover_forall_card_filter_dist_le`). For each centre `c`
take a truncation, at distance of order `R h`, of the function `(1 + d(c, ·)² / h²) ^ (1 - m)`, with
`max 1 (k / 2) < m < n / 2`. Since `Δ d(c, ·)²` is close to `2 n` near `c`, this function is
superharmonic, with `h² Δ ≤ -c₀ < 0` on the ball of radius `h`; the truncation costs an error of
order `R ^ (-2 m)`. At any point at most of order `R ^ k` centres contribute, so the total error is
of order `R ^ (k - 2 m)`, which is small once `R` is large. The sum over the centres is therefore a
bounded function `u` with `h² Δ u ≤ -1` on the balls of radius `h` about the centres and
`h² Δ u ≤ 1` everywhere.

## Main results

* `TauCeti.Manifold.exists_forall_contMDiff_barrier_of_card_le`: the barrier for a finite set of
  centres of which any ball of radius `σ` contains at most `A (σ / h) ^ k`.
* `TauCeti.Manifold.exists_forall_le_of_neg_laplaceBeltrami_add_mul_le_of_density`: the resulting
  bound for `q`, uniform in the scale, in the measure and in the potential.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §3, Lemmas 3.5–3.6 and Proposition 3.4, where such a
  barrier is built for `n = 4` and `k = 2`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### The radial profile -/

/-- The error made by cutting off the radial profile at scale `R²`. -/
private theorem cutoff_error_le {m R t L₁ L₂ s₁ s₂ : ℝ} (hm : 1 < m) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (h₁ : |s₁| ≤ L₁) (h₂ : |s₂| ≤ L₂) (hs₁ : t < R ^ 2 → s₁ = 0) (hs₂ : t < R ^ 2 → s₂ = 0)
    (hs₁' : 2 * R ^ 2 < t → s₁ = 0) (hs₂' : 2 * R ^ 2 < t → s₂ = 0) :
    8 * t * (1 + t) ^ (-m) * (s₁ / R ^ 2) + 4 * t * ((1 + t) ^ (1 - m) / (m - 1)) * (s₂ / R ^ 4) ≤
      (16 * L₁ + 24 * L₂ / (m - 1)) * R ^ (-(2 * m)) := by
  have : 0 < m - 1 := sub_pos.2 hm
  have hL₁ : 0 ≤ L₁ := (abs_nonneg _).trans h₁
  have hL₂ : 0 ≤ L₂ := (abs_nonneg _).trans h₂
  have hR0 : 0 < R := by linarith
  have hrhs : 0 ≤ (16 * L₁ + 24 * L₂ / (m - 1)) * R ^ (-(2 * m)) := by positivity
  rcases lt_or_ge t (R ^ 2) with h | h
  · simpa [hs₁ h, hs₂ h] using hrhs
  rcases lt_or_ge (2 * R ^ 2) t with h' | h'
  · simpa [hs₁' h', hs₂' h'] using hrhs
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have ha : 0 < 1 + t := by linarith
  -- On the support of the error, `(1 + t) ^ (-m)` is at most `R ^ (-2 m)`.
  have hpow : (1 + t) ^ (-m) ≤ R ^ (-(2 * m)) := by
    rw [show -(2 * m) = ((2 : ℕ) : ℝ) * -m by push_cast; ring, Real.rpow_mul hR0.le,
      Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hpow' : (1 + t) ^ (1 - m) = (1 + t) * (1 + t) ^ (-m) := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
  have ha3 : 1 + t ≤ 3 * R ^ 2 := by linarith
  calc 8 * t * (1 + t) ^ (-m) * (s₁ / R ^ 2) +
        4 * t * ((1 + t) ^ (1 - m) / (m - 1)) * (s₂ / R ^ 4)
      ≤ 8 * t * (1 + t) ^ (-m) * (|s₁| / R ^ 2) +
        4 * t * ((1 + t) ^ (1 - m) / (m - 1)) * (|s₂| / R ^ 4) := by
        gcongr <;> exact le_abs_self _
    _ ≤ 8 * (2 * R ^ 2) * R ^ (-(2 * m)) * (L₁ / R ^ 2) +
        4 * (2 * R ^ 2) * ((3 * R ^ 2) * R ^ (-(2 * m)) / (m - 1)) * (L₂ / R ^ 4) := by
        rw [hpow']
        gcongr
    _ = _ := by field_simp; ring

/-- The radial profile `(1 + t) ^ (1 - m) / (m - 1)`, cut off between `t = R²` and `t = 2 R²`. -/
private def profile (m R t : ℝ) : ℝ :=
  (1 + t) ^ (1 - m) / (m - 1) * Real.smoothTransition (2 - t / R ^ 2)

/-- The derivative of `profile m R`. -/
private def profile' (m R t : ℝ) : ℝ :=
  -(1 + t) ^ (-m) * Real.smoothTransition (2 - t / R ^ 2) -
    (1 + t) ^ (1 - m) / (m - 1) * (deriv Real.smoothTransition (2 - t / R ^ 2) / R ^ 2)

/-- The second derivative of `profile m R`. -/
private def profile'' (m R t : ℝ) : ℝ :=
  m * (1 + t) ^ (-m - 1) * Real.smoothTransition (2 - t / R ^ 2) +
    2 * (1 + t) ^ (-m) * (deriv Real.smoothTransition (2 - t / R ^ 2) / R ^ 2) +
      (1 + t) ^ (1 - m) / (m - 1) *
        (deriv (deriv Real.smoothTransition) (2 - t / R ^ 2) / R ^ 4)

private theorem hasDerivAt_profile {m R t : ℝ} (hm : 1 < m) (ht : -1 < t) :
    HasDerivAt (profile m R) (profile' m R t) t ∧
      HasDerivAt (profile' m R) (profile'' m R t) t := by
  have : 0 < m - 1 := sub_pos.2 hm
  have hτ : HasDerivAt (fun t : ℝ ↦ 2 - t / R ^ 2) (-(1 / R ^ 2)) t :=
    ((hasDerivAt_id t).div_const (R ^ 2)).const_sub 2
  have hS := (Real.smoothTransition.contDiff.differentiable
    one_ne_zero).differentiableAt.hasDerivAt.comp t hτ
  have hS₁ := (Real.smoothTransition.differentiable_deriv.differentiableAt.hasDerivAt.comp
    t hτ).div_const (R ^ 2)
  have hrpow (p : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) (p * (1 + t) ^ (p - 1)) t :=
    (((hasDerivAt_id t).const_add 1).rpow_const (.inl (by simp; linarith))).congr_deriv
      (by simp)
  have hdiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (1 - m) / (m - 1)) (-(1 + t) ^ (-m)) t :=
    ((hrpow (1 - m)).div_const (m - 1)).congr_deriv (by
      rw [show 1 - m - 1 = -m by ring]; field_simp; ring)
  exact ⟨(hdiv.mul hS).congr_deriv (by simp only [profile', Function.comp_apply]; ring),
    (((hrpow (-m)).neg.mul hS).sub (hdiv.mul hS₁)).congr_deriv (by
      simp only [profile'', Pi.neg_apply, Function.comp_apply]; ring)⟩

private theorem deriv_profile {m R t : ℝ} (hm : 1 < m) (ht : -1 < t) :
    deriv (profile m R) t = profile' m R t ∧ deriv (deriv (profile m R)) t = profile'' m R t := by
  refine ⟨(hasDerivAt_profile hm ht).1.deriv, ?_⟩
  have h : deriv (profile m R) =ᶠ[𝓝 t] profile' m R :=
    (lt_mem_nhds ht).mono fun _ hs ↦ (hasDerivAt_profile hm hs).1.deriv
  rw [h.deriv_eq, (hasDerivAt_profile hm ht).2.deriv]

/-- The differential inequality for the profile, keeping the main term. -/
private theorem profile_le {m ℓ R t L L₁ L₂ : ℝ} (hm : 1 < m) (hℓ : 4 * m < ℓ) (hR : 1 ≤ R)
    (ht : 0 ≤ t) (hL : ℓ ≤ L) (hL₁ : ∀ τ, |deriv Real.smoothTransition τ| ≤ L₁)
    (hL₂ : ∀ τ, |deriv (deriv Real.smoothTransition) τ| ≤ L₂) :
    deriv (profile m R) t * L + 4 * t * deriv (deriv (profile m R)) t ≤
      -((ℓ - 4 * m) * (1 + t) ^ (-m) * Real.smoothTransition (2 - t / R ^ 2)) +
        (16 * L₁ + 24 * L₂ / (m - 1)) * R ^ (-(2 * m)) := by
  have : 0 < m - 1 := sub_pos.2 hm
  have : 0 < R := by linarith
  have ha : 0 < 1 + t := by linarith
  obtain ⟨hd₁, hd₂⟩ := deriv_profile (R := R) hm (show -1 < t by linarith)
  rw [hd₁, hd₂, profile', profile'']
  set τ := 2 - t / R ^ 2
  have hS0 : 0 ≤ Real.smoothTransition τ := Real.smoothTransition.nonneg _
  have hS₁0 : 0 ≤ deriv Real.smoothTransition τ := Real.smoothTransition.monotone.deriv_nonneg
  have hτ1 (h : t < R ^ 2) : 1 < τ := by
    have : t / R ^ 2 < 1 := (div_lt_one (by positivity)).2 h
    linarith
  have hτ0 (h : 2 * R ^ 2 < t) : τ < 0 := by
    have : 2 < t / R ^ 2 := (lt_div_iff₀ (by positivity)).2 h
    linarith
  have hS₂ (h : 1 < τ) : deriv (deriv Real.smoothTransition) τ = 0 := by
    have h : deriv Real.smoothTransition =ᶠ[𝓝 τ] fun _ ↦ 0 :=
      (lt_mem_nhds h).mono fun _ hy ↦ Real.smoothTransition.deriv_of_one_le hy.le
    rw [h.deriv_eq, deriv_const]
  have herr := cutoff_error_le hm hR ht (hL₁ τ) (hL₂ τ)
    (fun h ↦ Real.smoothTransition.deriv_of_one_le (hτ1 h).le) (fun h ↦ hS₂ (hτ1 h))
    (fun h ↦ Real.smoothTransition.deriv_of_nonpos (hτ0 h).le)
    (fun h ↦ Real.smoothTransition.deriv_deriv_of_neg (hτ0 h))
  have hpow : t * (1 + t) ^ (-m - 1) ≤ (1 + t) ^ (-m) := by
    rw [Real.rpow_sub ha, Real.rpow_one, mul_div_assoc', div_le_iff₀ ha, mul_comm]
    gcongr
    linarith
  have hmain := mul_le_mul_of_nonneg_right hpow (mul_nonneg (by linarith : 0 ≤ 4 * m) hS0)
  have hL0 : 0 ≤ L := by linarith
  have hneg : 0 ≤ (1 + t) ^ (1 - m) / (m - 1) * (deriv Real.smoothTransition τ / R ^ 2) * L := by
    positivity
  have hLℓ : 0 ≤ (L - ℓ) * ((1 + t) ^ (-m) * Real.smoothTransition τ) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private theorem contDiffAt_profile {m R t : ℝ} (ht : 0 ≤ t) : ContDiffAt ℝ ∞ (profile m R) t :=
  (((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by simp; linarith)).div_const _).mul
    (Real.smoothTransition.contDiff.contDiffAt.comp t
      (contDiffAt_const.sub (contDiffAt_id.div_const _)))

private theorem profile_mem_Icc {m t : ℝ} (R : ℝ) (hm : 1 < m) (ht : 0 ≤ t) :
    profile m R t ∈ Icc 0 (1 / (m - 1)) := by
  have : 0 < m - 1 := sub_pos.2 hm
  have h0 := Real.smoothTransition.nonneg (2 - t / R ^ 2)
  have h1 : (1 + t) ^ (1 - m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h2 : Real.smoothTransition (2 - t / R ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨mul_nonneg (by positivity) h0, ?_⟩
  calc profile m R t ≤ 1 / (m - 1) * 1 := by unfold profile; gcongr
    _ = _ := mul_one _

/-- **The radial profile.** For `1 < m` and `4 m < ℓ` there are smooth functions `G` on `[0, ∞)`,
one for each `R ≥ 1`, bounded independently of `R`, vanishing on `[2 R², ∞)`, and satisfying
`G'(t) L + 4 t G''(t) ≤ B R ^ (-2 m)` for `t ≥ 0` and `L ≥ ℓ`, with a definite negative
contribution `-c` when `t ≤ 1`. -/
private theorem exists_radialProfile {m ℓ : ℝ} (hm : 1 < m) (hℓ : 4 * m < ℓ) :
    ∃ B > 0, ∃ c > 0, ∀ R : ℝ, 1 ≤ R → ∃ G : ℝ → ℝ,
      (∀ t, 0 ≤ t → ContDiffAt ℝ ∞ G t) ∧ (∀ t, 0 ≤ t → G t ∈ Icc 0 B) ∧
      (∀ t, 2 * R ^ 2 ≤ t → G t = 0) ∧
      (∀ t, 0 ≤ t → ∀ L, ℓ ≤ L →
        deriv G t * L + 4 * t * deriv (deriv G) t ≤ B * R ^ (-(2 * m))) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ∀ L, ℓ ≤ L →
        deriv G t * L + 4 * t * deriv (deriv G) t ≤ -c + B * R ^ (-(2 * m)) := by
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, hL₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hL₁0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  have hL₂0 : 0 ≤ L₂ := (norm_nonneg _).trans (hL₂ 0)
  have : 0 < m - 1 := sub_pos.2 hm
  set B := 1 / (m - 1) + (16 * L₁ + 24 * L₂ / (m - 1))
  have hB : 16 * L₁ + 24 * L₂ / (m - 1) ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨B, by positivity, (ℓ - 4 * m) * 2 ^ (-m), mul_pos (by linarith) (by positivity),
    fun R hR ↦ ?_⟩
  have : 0 < R := by linarith
  have hBR : (16 * L₁ + 24 * L₂ / (m - 1)) * R ^ (-(2 * m)) ≤ B * R ^ (-(2 * m)) := by gcongr
  refine ⟨profile m R, fun t ht ↦ contDiffAt_profile ht, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht L hL ↦ ?_, fun t ht ht1 L hL ↦ ?_⟩
  · exact Icc_subset_Icc_right (le_add_of_nonneg_right (by positivity)) (profile_mem_Icc R hm ht)
  · have : 2 ≤ t / R ^ 2 := (le_div_iff₀ (by positivity)).2 ht
    rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · refine (profile_le hm hℓ hR ht hL hL₁ hL₂).trans
      ((add_le_of_nonpos_left (neg_nonpos.2 ?_)).trans hBR)
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.smoothTransition.nonneg _)
  · refine (profile_le hm hℓ hR ht hL hL₁ hL₂).trans (add_le_add (neg_le_neg ?_) hBR)
    have hle : t / R ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (ht1.trans (one_le_pow₀ hR))
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have h2 : 1 + t ≤ 2 := by linarith
    have hpow : (2 : ℝ) ^ (-m) ≤ (1 + t) ^ (-m) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
    exact mul_le_mul_of_nonneg_left hpow (by linarith)

/-! ### The barrier about one centre -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The rescaled Laplacian of a radial function `G(d(p, ·)² / h²)` on a normal ball. -/
private theorem sq_mul_laplaceBeltrami_radial {p q : M} {ρ h : ℝ} {G : ℝ → ℝ} (hh : 0 < h)
    (hn : IsNormalDomain I M p (Metric.ball 0 ρ)) (hq : q ∈ Metric.ball p ρ)
    (hG : ContDiffAt ℝ 2 G (dist p q ^ 2 / h ^ 2)) :
    h ^ 2 * laplaceBeltrami I (fun y ↦ G (dist p y ^ 2 / h ^ 2)) q =
      deriv G (dist p q ^ 2 / h ^ 2) * laplaceBeltrami I (fun y ↦ dist p y ^ 2) q +
        4 * (dist p q ^ 2 / h ^ 2) * deriv (deriv G) (dist p q ^ 2 / h ^ 2) := by
  have hd : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ dist p y ^ 2) q :=
    ((hn.contMDiffOn_dist_sq subset_rfl).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
  set k : ℝ → ℝ := fun s ↦ G ((h ^ 2)⁻¹ * s)
  have hk : ContDiffAt ℝ 2 k (dist p q ^ 2) :=
    ContDiffAt.comp (dist p q ^ 2) (by simpa only [div_eq_inv_mul] using hG)
      (contDiffAt_const.mul contDiffAt_id)
  have hk₁ : deriv k = fun s ↦ (h ^ 2)⁻¹ * deriv G ((h ^ 2)⁻¹ * s) :=
    funext fun s ↦ deriv_comp_mul_left (h ^ 2)⁻¹ G s
  have hk₂ (s : ℝ) : deriv (deriv k) s =
      (h ^ 2)⁻¹ * ((h ^ 2)⁻¹ * deriv (deriv G) ((h ^ 2)⁻¹ * s)) := by
    rw [hk₁, deriv_const_mul_field]
    exact congrArg _ (deriv_comp_mul_left (h ^ 2)⁻¹ (deriv G) s)
  have hcomp : (fun y ↦ G (dist p y ^ 2 / h ^ 2)) = k ∘ fun y ↦ dist p y ^ 2 := by
    funext y
    simp only [k, Function.comp_apply, div_eq_inv_mul]
  rw [hcomp, laplaceBeltrami_comp_of_contMDiffAt (f := fun y ↦ dist p y ^ 2) hk hd,
    hn.norm_mgradient_dist_sq subset_rfl hq, hk₂, hk₁]
  simp only [div_eq_inv_mul]
  field_simp
  ring

/-- A radial profile `G` which vanishes on `[2 R², ∞)`, rescaled to a normal ball of radius
larger than `2 R h`, is a globally smooth function. -/
private theorem contMDiff_radial {p : M} {ρ h R : ℝ} {G : ℝ → ℝ} (hh : 0 < h) (hR : 0 < R)
    (hρ : 2 * R * h < ρ) (hn : IsNormalDomain I M p (Metric.ball 0 ρ))
    (hG : ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ G t) (hG0 : ∀ t, 2 * R ^ 2 ≤ t → G t = 0) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ G (dist p y ^ 2 / h ^ 2)) ∧
      ∀ y, 2 * R * h < dist p y →
        (fun y ↦ G (dist p y ^ 2 / h ^ 2)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
  have hzero : ∀ y, 2 * R * h < dist p y →
      (fun y ↦ G (dist p y ^ 2 / h ^ 2)) =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦ by
    have hopen : IsOpen {y | 2 * R * h < dist p y} :=
      isOpen_lt continuous_const (continuous_const.dist continuous_id)
    filter_upwards [hopen.mem_nhds hy] with z (hz : 2 * R * h < dist p z)
    refine hG0 _ ((le_div_iff₀ (by positivity)).2 ?_)
    have := pow_le_pow_left₀ (by positivity) hz.le 2
    nlinarith [sq_nonneg (R * h)]
  refine ⟨fun y ↦ ?_, hzero⟩
  rcases lt_or_ge (dist p y) ρ with hy | hy
  · have hd := (hn.contMDiffOn_dist_sq subset_rfl).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.2 hy))
    have hGd : ContDiffAt ℝ ∞ (fun s ↦ G (s / h ^ 2)) (dist p y ^ 2) :=
      ContDiffAt.comp (dist p y ^ 2) (hG (dist p y ^ 2 / h ^ 2) (by positivity))
        (contDiffAt_id.div_const (h ^ 2))
    exact ContMDiffAt.comp (f := fun y ↦ dist p y ^ 2) y hGd.contMDiffAt hd
  · exact contMDiffAt_const.congr_of_eventuallyEq (hzero y (hρ.trans_le hy))

/-- The barrier about one centre `p`, at scale `h` and truncated at distance `2 R h`, with constants
uniform in `p`, `h` and `R`. -/
private theorem exists_localBarrier [CompactSpace M] {m : ℝ} (hm : 1 < m)
    (hmn : m < finrank ℝ E / 2) :
    ∃ B > 0, ∃ c > 0, ∃ ρ > 0, ∀ R h : ℝ, 1 ≤ R → 0 < h → 2 * R * h < ρ → ∃ v : M → M → ℝ,
      (∀ p, ContMDiff I 𝓘(ℝ) ∞ (v p)) ∧ (∀ p x, v p x ∈ Icc 0 B) ∧
      (∀ p x, 2 * R * h < dist p x → v p x = 0 ∧ laplaceBeltrami I (v p) x = 0) ∧
      (∀ p x, h ^ 2 * laplaceBeltrami I (v p) x ≤ B * R ^ (-(2 * m))) ∧
      ∀ p x, dist p x ≤ h → h ^ 2 * laplaceBeltrami I (v p) x ≤ -c + B * R ^ (-(2 * m)) := by
  obtain ⟨ℓ, hℓ, hℓn⟩ : ∃ ℓ, 4 * m < ℓ ∧ ℓ < 2 * (finrank ℝ E : ℝ) :=
    exists_between (by linarith)
  obtain ⟨ρ, hρ, hball⟩ :=
    (isCompact_univ (X := M)).exists_pos_isNormalDomain_ball_le_laplaceBeltrami_dist_sq (I := I) hℓn
  obtain ⟨B, hB, c, hc, hprofile⟩ := exists_radialProfile hm hℓ
  refine ⟨B, hB, c, hc, ρ, hρ, fun R h hR1 hh hhρ ↦ ?_⟩
  obtain ⟨G, hGs, hGb, hG0, hGle, hGlt⟩ := hprofile R hR1
  have hR0 : 0 < R := by linarith
  let v : M → M → ℝ := fun p y ↦ G (dist p y ^ 2 / h ^ 2)
  have hv (p : M) := contMDiff_radial hh hR0 hhρ (hball p (mem_univ p)).1 hGs hG0
  have hv0 (p x : M) (hx : 2 * R * h < dist p x) : v p x = 0 ∧ laplaceBeltrami I (v p) x = 0 := by
    refine ⟨((hv p).2 x hx).eq_of_nhds, ?_⟩
    rw [← laplaceBeltrami_congr_of_eventuallyEq I contMDiffAt_const ((hv p).2 x hx).symm,
      laplaceBeltrami_const]
  have hmem (p x : M) (hx : dist p x ≤ 2 * R * h) : x ∈ Metric.ball p ρ :=
    Metric.mem_ball'.2 (hx.trans_lt hhρ)
  have hΔ (p x : M) (hx : dist p x ≤ 2 * R * h) :=
    sq_mul_laplaceBeltrami_radial hh (hball p (mem_univ p)).1 (hmem p x hx)
      ((hGs (dist p x ^ 2 / h ^ 2) (by positivity)).of_le (by simp))
  refine ⟨v, fun p ↦ (hv p).1, fun p x ↦ hGb _ (by positivity), hv0, fun p x ↦ ?_,
    fun p x hx ↦ ?_⟩
  · rcases lt_or_ge (2 * R * h) (dist p x) with hx | hx
    · rw [(hv0 p x hx).2, mul_zero]
      positivity
    · exact (hΔ p x hx).trans_le
        (hGle _ (by positivity) _ ((hball p (mem_univ p)).2 x (hmem p x hx)))
  · have hx' : dist p x ≤ 2 * R * h := hx.trans (by nlinarith)
    refine (hΔ p x hx').trans_le (hGlt _ (by positivity) ((div_le_one (by positivity)).2 ?_) _
      ((hball p (mem_univ p)).2 x (hmem p x hx')))
    gcongr

/-! ### The barrier for a finite set of centres -/

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Summing barriers about single centres: if at most `N` centres of `S` lie within distance `r` of
any point, and the errors `e` satisfy `N e ≤ c / 2`, then the errors are absorbed. -/
private theorem exists_barrier_of_localBarrier {v : M → M → ℝ} {B c e r h N : ℝ} (hB : 0 ≤ B)
    (hc : 0 < c) (he : 0 ≤ e) (hr : h ≤ r) (hNe : N * e ≤ c / 2)
    (hv : ∀ p, ContMDiff I 𝓘(ℝ) ∞ (v p)) (hvB : ∀ p x, v p x ∈ Icc 0 B)
    (hv0 : ∀ p x, r < dist p x → v p x = 0 ∧ laplaceBeltrami I (v p) x = 0)
    (hle : ∀ p x, h ^ 2 * laplaceBeltrami I (v p) x ≤ e)
    (hlt : ∀ p x, dist p x ≤ h → h ^ 2 * laplaceBeltrami I (v p) x ≤ -c + e) (S : Finset M)
    (hN : ∀ x, ((S.filter (dist · x ≤ r)).card : ℝ) ≤ N) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, u x ∈ Icc 0 (2 / c * (N * B))) ∧
      (∀ x, h ^ 2 * laplaceBeltrami I u x ≤ 1) ∧
      ∀ p ∈ S, ∀ x, dist p x ≤ h → h ^ 2 * laplaceBeltrami I u x ≤ -1 := by
  classical
  -- Only the centres within distance `r` of `x` contribute at `x`.
  have hsum (F : M → ℝ) (x : M) (hF : ∀ p, r < dist p x → F p = 0) :
      ∑ p ∈ S, F p = ∑ p ∈ S.filter (dist · x ≤ r), F p :=
    (Finset.sum_filter_of_ne fun p _ hp ↦ not_lt.1 fun h' ↦ hp (hF p h')).symm
  have hv2 (p x : M) : ContMDiffAt I 𝓘(ℝ) 2 (v p) x := (hv p x).of_le (by simp)
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ∑ p ∈ S, v p y) := contMDiff_finsetSum fun p _ ↦ hv p
  have hΔu (x : M) : h ^ 2 * laplaceBeltrami I ((2 / c) • fun y ↦ ∑ p ∈ S, v p y) x =
      2 / c * ∑ p ∈ S.filter (dist · x ≤ r), h ^ 2 * laplaceBeltrami I (v p) x := by
    rw [laplaceBeltrami_smul_of_contMDiffAt I _ ((hu x).of_le (by simp)),
      laplaceBeltrami_fun_sum_of_contMDiffAt I S fun p _ ↦ hv2 p x, ← Finset.mul_sum,
      hsum _ x fun p hp ↦ (hv0 p x hp).2]
    ring
  have herr (x : M) : ((S.filter (dist · x ≤ r)).card : ℝ) * e ≤ c / 2 :=
    (mul_le_mul_of_nonneg_right (hN x) he).trans hNe
  have hcard (T : Finset M) (x : M) :
      ∑ p ∈ T, h ^ 2 * laplaceBeltrami I (v p) x ≤ (T.card : ℝ) * e := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul T _ _ fun p _ ↦ hle p x
  refine ⟨(2 / c) • fun y ↦ ∑ p ∈ S, v p y, ?_, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_, fun p hp x hx ↦ ?_⟩
  · simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using
      (contMDiff_const (c := 2 / c)).mul hu
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ (hvB p x).1)
  · change 2 / c * ∑ p ∈ S, v p x ≤ _
    rw [hsum _ x fun p hp ↦ (hv0 p x hp).1]
    have h1 := Finset.sum_le_card_nsmul (S.filter (dist · x ≤ r)) _ _ fun p _ ↦ (hvB p x).2
    rw [nsmul_eq_mul] at h1
    gcongr
    exact h1.trans (mul_le_mul_of_nonneg_right (hN x) hB)
  · rw [hΔu]
    calc _ ≤ 2 / c * (c / 2) :=
          mul_le_mul_of_nonneg_left ((hcard _ x).trans (herr x)) (by positivity)
      _ = 1 := by field_simp
  · have hmem : p ∈ S.filter (dist · x ≤ r) := Finset.mem_filter.2 ⟨hp, hx.trans hr⟩
    have h3 : (((S.filter (dist · x ≤ r)).erase p).card : ℝ) + 1 =
        (S.filter (dist · x ≤ r)).card := by exact_mod_cast Finset.card_erase_add_one hmem
    have h4 := herr x
    have h2 := hcard ((S.filter (dist · x ≤ r)).erase p) x
    rw [← h3] at h4
    rw [hΔu, ← Finset.add_sum_erase _ _ hmem]
    calc _ ≤ 2 / c * (-c + c / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hlt p x hx]) (by positivity)
      _ = -1 := by field_simp; norm_num

/-- **A superharmonic barrier for a union of small balls.** Let `M` be a compact Riemannian manifold
of dimension `n ≥ 3`, and let `k < n`. Let `S` be a finite set of centres and `h > 0` a small scale,
and suppose that every ball of radius `σ`, for `h ≤ σ ≤ σ₀`, contains at most `A (σ / h) ^ k` of the
centres. Then there is a smooth function `u` with `0 ≤ u ≤ C` and `h² Δ u ≤ 1` everywhere, and
`h² Δ u ≤ -1` on the balls of radius `h` about the centres. The bound `C` and the smallness of `h`
depend only on `M`, `k`, `A` and `σ₀`. -/
theorem exists_forall_contMDiff_barrier_of_card_le [CompactSpace M] {k : ℕ}
    (hn : 3 ≤ finrank ℝ E) (hk : k < finrank ℝ E) (A : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∃ C > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∀ S : Finset M,
      (∀ x σ, h ≤ σ → σ ≤ σ₀ → ((S.filter (dist · x ≤ σ)).card : ℝ) ≤ A * (σ / h) ^ k) →
      ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, u x ∈ Icc 0 C) ∧
        (∀ x, h ^ 2 * laplaceBeltrami I u x ≤ 1) ∧
        ∀ c ∈ S, ∀ x, dist c x ≤ h → h ^ 2 * laplaceBeltrami I u x ≤ -1 := by
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hk' : (k : ℝ) < finrank ℝ E := by exact_mod_cast hk
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℝ, max 1 ((k : ℝ) / 2) < m ∧ m < finrank ℝ E / 2 :=
    exists_between (max_lt (by linarith) (by linarith))
  obtain ⟨hm1, hmk⟩ := max_lt_iff.1 hm
  obtain ⟨B, hB, c, hc, ρ, hρ, hlocal⟩ := exists_localBarrier (I := I) (M := M) hm1 hmn
  -- Replace `A` by a positive constant, and choose the truncation scale `R`.
  set A' := max A 1
  have : 0 < A' := one_pos.trans_le (le_max_right _ _)
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ A' * (2 * R) ^ k * (B * R ^ (-(2 * m))) ≤ c / 2 := by
    have hlim : Tendsto (fun R : ℝ ↦ A' * 2 ^ k * B * R ^ (-(2 * m - k))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * m - k)).const_mul (A' * 2 ^ k * B)
    obtain ⟨R, hR, hR1⟩ :=
      ((hlim.eventually (ge_mem_nhds (half_pos hc))).and (eventually_ge_atTop 1)).exists
    refine ⟨R, hR1, le_trans (le_of_eq ?_) hR⟩
    have hR0 : 0 < R := by linarith
    rw [show -(2 * m - k) = (k : ℝ) + -(2 * m) by ring, Real.rpow_add hR0, Real.rpow_natCast]
    ring
  have : 0 < R := by linarith
  refine ⟨2 / c * (A' * (2 * R) ^ k * B), by positivity, min (ρ / (4 * R)) (σ₀ / (2 * R)),
    by positivity, fun h hh hh₀ S hS ↦ ?_⟩
  have hhρ := (le_div_iff₀ (by positivity)).1 (hh₀.trans (min_le_left _ _))
  have hhσ := (le_div_iff₀ (by positivity)).1 (hh₀.trans (min_le_right _ _))
  obtain ⟨v, hv, hvB, hv0, hle, hlt⟩ := hlocal R h hR1 hh (by nlinarith)
  have hhR : h ≤ 2 * R * h := by nlinarith
  refine exists_barrier_of_localBarrier hB.le hc (by positivity) hhR hR hv hvB hv0 hle hlt S
    fun x ↦ (hS x _ hhR (by linarith)).trans ?_
  rw [mul_div_cancel_right₀ _ hh.ne']
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### Bounds for subsolutions -/

omit [IsRiemannianManifold I M] in
/-- The comparison of a subsolution with a barrier: off `Z` the potential controls `q`,
and on `Z` the barrier does. -/
private theorem le_of_barrier [CompactSpace M] {h lam K D B : ℝ} {Z : Set M} {V q u : M → ℝ}
    (hh : 0 < h) (hlam : 0 < lam) (hK : 0 ≤ K) (hKD : K < D) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (huB : ∀ x, u x ∈ Icc 0 B) (hΔ : ∀ x, h ^ 2 * laplaceBeltrami I u x ≤ 1)
    (hΔZ : ∀ x ∈ Z, h ^ 2 * laplaceBeltrami I u x ≤ -1) (hV : ∀ x, 0 ≤ V x)
    (hVZ : ∀ x ∉ Z, lam / h ^ 2 ≤ V x) (hq : Continuous q)
    (hq2 : ∀ x, 0 < q x → ContMDiffAt I 𝓘(ℝ) 2 q x)
    (hqle : ∀ x, 0 < q x → -laplaceBeltrami I q x + V x * q x ≤ K / h ^ 2) (x : M) :
    q x ≤ (K + D) / lam + D * B := by
  have hD : 0 < D := hK.trans_lt hKD
  have : Nonempty M := ⟨x⟩
  -- Compare at a maximum point `y` of `q - D u`.
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hq.add (continuous_const.mul hu.continuous) : Continuous fun y ↦ q y + -D * u y).continuousOn
  have hxy : q x + -D * u x ≤ q y + -D * u y := hy (mem_univ x)
  have hDx : D * u x ≤ D * B := by gcongr; exact (huB x).2
  have hDy : 0 ≤ D * u y := mul_nonneg hD.le (huB y).1
  suffices hqy : q y ≤ (K + D) / lam by linarith
  rcases le_or_gt (q y) 0 with hqy | hqy
  · exact hqy.trans (by positivity)
  have hmax := laplaceBeltrami_add_mul_nonpos_of_isLocalMax (hq2 y hqy)
    ((hu y).of_le (by simp)) BoundarylessManifold.isInteriorPoint (hy.isLocalMax univ_mem)
  have hh2 : 0 < h ^ 2 := by positivity
  have hle := (le_div_iff₀ hh2).1 (hqle y hqy)
  have hcmp := mul_le_mul_of_nonneg_left hmax hh2.le
  by_cases hyZ : y ∈ Z
  · -- On `Z` the barrier beats the source.
    have hb1 := mul_le_mul_of_nonneg_left (hΔZ y hyZ) hD.le
    have hVq : 0 ≤ V y * q y * h ^ 2 := mul_nonneg (mul_nonneg (hV y) hqy.le) hh2.le
    linarith
  · -- Off `Z` the potential beats the source and the error of the barrier.
    have hb1 := mul_le_mul_of_nonneg_left (hΔ y) hD.le
    have hVq := mul_le_mul_of_nonneg_right ((div_le_iff₀ hh2).1 (hVZ y hyZ)) hqy.le
    exact (le_div_iff₀ hlam).2 (by linarith)

/-- **Bounds through a set of dimension less than `n`.** Let `M` be a compact Riemannian
manifold of dimension `n ≥ 3`, and let `k < n`. Let `μ` be a measure on `M` and `Z ⊆ M` a set such
that, at the small scale `h`, balls about points of `Z` have measure at least `a h ^ k`, while every
ball of radius `σ`, `h ≤ σ ≤ σ₀`, has measure at most `b σ ^ k`. Let `V ≥ 0` satisfy
`V ≥ lam / h²` off `Z`. Then every continuous `q` such that, wherever `q > 0`, `q` is `C²` and
`-Δ q + V q ≤ K / h²`, is bounded above by a constant `C`, which depends on `M`, `k`, `a`, `b`,
`σ₀`, `lam` and `K` but on none of `h`, `μ`, `Z`, `V` and `q`.

Where `V` is large the maximum principle bounds `q` directly. On `Z` the potential may vanish while
the source is of size `h⁻²`; the density bounds provide a bounded barrier absorbing it. -/
theorem exists_forall_le_of_neg_laplaceBeltrami_add_mul_le_of_density [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {k : ℕ} (hn : 3 ≤ finrank ℝ E)
    (hk : k < finrank ℝ E) {a b σ₀ lam K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hσ₀ : 0 < σ₀)
    (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ C > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∀ (μ : Measure M) (Z : Set M),
      (∀ x ∈ Z, ENNReal.ofReal (a * h ^ k) ≤ μ (closedBall x h)) →
      (∀ x σ, h ≤ σ → σ ≤ σ₀ → μ (closedBall x σ) ≤ ENNReal.ofReal (b * σ ^ k)) →
      ∀ V q : M → ℝ, (∀ x, 0 ≤ V x) → (∀ x ∉ Z, lam / h ^ 2 ≤ V x) → Continuous q →
        (∀ x, 0 < q x → ContMDiffAt I 𝓘(ℝ) 2 q x) →
        (∀ x, 0 < q x → -laplaceBeltrami I q x + V x * q x ≤ K / h ^ 2) → ∀ x, q x ≤ C := by
  obtain ⟨B, hB, h₁, hh₁, hbarrier⟩ :=
    exists_forall_contMDiff_barrier_of_card_le (I := I) (M := M) hn hk (b / a * 4 ^ k)
      (half_pos hσ₀)
  -- The barrier is used at the scale `2 h` of the net.
  refine ⟨(4 * K + (4 * K + 1)) / (4 * lam) + (4 * K + 1) * B, by positivity, min (h₁ / 2) σ₀,
    by positivity, fun h hh hh₀ μ Z hlower hupper V q hV hVZ hq hq2 hqle ↦ ?_⟩
  have hhσ : h ≤ σ₀ := hh₀.trans (min_le_right _ _)
  have hfin : μ univ ≠ ⊤ := (isCompact_univ.measure_lt_top_of_nhdsWithin fun x _ ↦
    ⟨closedBall x σ₀, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hσ₀),
      (hupper x σ₀ hhσ le_rfl).trans_lt ENNReal.ofReal_lt_top⟩).ne
  obtain ⟨S, -, hcover, hcard⟩ :=
    exists_finset_cover_forall_card_filter_dist_le (A := Z) ha hb hh
      (measure_ne_top_of_subset (subset_univ _) hfin) hlower hupper
  obtain ⟨u, hu, huB, hΔ, hΔZ⟩ := hbarrier (2 * h) (by positivity)
    (by linarith [hh₀.trans (min_le_left _ _)]) S fun x σ hσ hσ' ↦ by
      refine (hcard x σ (by linarith) (by linarith)).trans_eq ?_
      rw [mul_assoc, ← mul_pow]
      congr 2
      field_simp
      ring
  have hscale (s : ℝ) : 4 * s / (2 * h) ^ 2 = s / h ^ 2 := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_mul_left _ _ four_ne_zero]
  refine le_of_barrier (h := 2 * h) (Z := Z) (V := V) (by positivity) (by positivity)
    (by positivity) (by linarith) hu huB hΔ (fun y hy ↦ ?_) hV (by simpa only [hscale] using hVZ)
    hq hq2 (by simpa only [hscale] using hqle)
  obtain ⟨c, hcS, hc⟩ := mem_iUnion₂.1 (hcover hy)
  exact hΔZ c hcS y (mem_closedBall'.1 hc)

end TauCeti.Manifold
