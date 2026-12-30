/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ClosedManifold
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import Mathlib.Tactic
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ZeroLocalization
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Localization
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.ExponentialDecay
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.LogNorm

/-!
# Exponential decay away from the zeros on a closed symplectic four-manifold

Let `M` be a closed symplectic four-manifold with a compatible almost complex structure `J` and the
metric they define, and let `(V, J_V)` be a Hermitian line over `M`. At a large parameter `r`, a
solution of the Seiberg–Witten equations perturbed by `r ω` gives a unitary connection `∇` on the
twisting line `V`, a section `α` of `V` and a component `β` off the canonical line. The *vacuum
defect* of the solution is `w₊ = max (1 - |α|²) 0`. This file proves that the defect decays
exponentially away from the zeros of `α`, on the scale `r^(-1/2)`: if the open ball of radius `R`
about `z` contains no zero of `α`, then

`w₊(z) ≤ C / r + C exp (-c √r R)`

(`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner`). The
radius `R` is arbitrary, and `C`, `c` do not depend on `r`, on the solution, on `z` or on `R`. There
are two consequences.

* **Localization for every threshold.** For every `σ < 1` there is `L` such that every point `z`
  with `|α(z)|² ≤ σ` has a zero of `α` at distance at most `L / √r`
  (`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_of_norm_sq_le`). For small
  thresholds this is `TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_lt_of_norm_le`,
  which is used in the proof. The threshold `σ = 1 / 2` is the one for the support of Taubes's
  cutoff current.
* **Sections without zeros.** If `α` has no zeros then `1 - |α|² ≤ C / r` everywhere
  (`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_of_forall_ne_zero`).

**Hypotheses.** On the solution the following is used, with a constant `K`: Taubes's coarse
estimates (`TauCeti.SeibergWitten.IsCoarselyBounded`), the gradient bound
`|∇α|² ≤ K (r w₊ + 1)`, the bound `|∂bar_∇ α| ≤ K`, a bound `m` on the total defect energy, and the
inequality

`(r / 4) (1 - |α|² - |β|²) |α|² - K |α| ≤ ⟪∇*∇α, α⟫`,

which is the Weitzenböck equation `∇*∇α + (r / 4) (|α|² + |β|² - 1) α = 𝔞` with `|𝔞| ≤ K`, paired
with `α`.

**The argument.** By the localization for a small threshold `θ`, `|α| > θ` at distance at least
`1 / √r` from the zeros. There `U = -log |α|²` is defined and bounded, and since `α` is nearly
holomorphic, the gradient terms in `ΔU` cancel up to `|∇α| |∂bar_∇ α|`
(`CovariantDerivative.IsHermitianLine.sub_le_laplaceBeltrami_neg_log_norm_sq`). The gradient bound
absorbs this error in the main term `(r / 2) (1 - |α|²)`, which leaves `ΔU ≥ (θ² r / 4) U - C'`
where `U > 0`. A subsolution of this kind decays exponentially inwards, on a ball of any radius
(`TauCeti.Manifold.exists_forall_le_mul_exp_neg_add_of_le_sq_mul_laplaceBeltrami`), and
`1 - |α|² ≤ U`. This is the vortex decay argument of Jaffe and Taubes, and the manifold version of
the flat-chart proof of `TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.4).
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III (exponential decay of vortices through `log |α|²`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Metric Module Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The differential inequality at a point -/

/-- The inhomogeneous constant in the differential inequality for `-log |α|²` where `|α| ≥ θ`. -/
private def decayConst (K θ : ℝ) : ℝ :=
  K / 2 + 2 * K / θ + 1 / 4 + (32 * K / θ ^ 2) ^ 2 * (1 + K)

/-- The exponential factor is bounded below at distance at most `1 / √r` from the zeros. -/
private theorem one_le_mul_exp {C c x : ℝ} (hc : 0 ≤ c) (hC : Real.exp c ≤ C) (hx : x ≤ 1) :
    1 ≤ C * Real.exp (-(c * x)) := by
  have hC0 : 0 ≤ C := (Real.exp_pos c).le.trans hC
  calc (1 : ℝ) = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add]; simp
    _ ≤ C * Real.exp (-(c * x)) := by
      gcongr
      nlinarith

/-- For large `r` the length scale `2 / (θ √r)` is below any given `h₀`. -/
private theorem two_div_mul_sqrt_le {r θ h₀ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hh₀ : 0 < h₀)
    (h : (2 / (θ * h₀)) ^ 2 ≤ r) : 2 / (θ * √r) ≤ h₀ := by
  have h₁ : 2 / (θ * h₀) ≤ √r := Real.le_sqrt_of_sq_le h
  rw [div_le_iff₀ (by positivity)] at h₁ ⊢
  linarith

/-- The gradient bound at a point, in the form `|∇α| ≤ (1 + K) √r`. -/
private theorem le_mul_sqrt_of_sq_le {r K a g : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hgK : g ^ 2 ≤ K * (r * max (1 - a ^ 2) 0 + 1)) : g ≤ (1 + K) * √r := by
  have hr0 : 0 < r := by linarith
  refine le_of_sq_le_sq (hgK.trans ?_) (by positivity)
  have h₁ : max (1 - a ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg a]) zero_le_one
  rw [mul_pow, Real.sq_sqrt hr0.le]
  calc K * (r * max (1 - a ^ 2) 0 + 1) ≤ K * (r * 1 + r) := by gcongr
    _ ≤ (1 + K) ^ 2 * r := by nlinarith [mul_nonneg (sq_nonneg K) hr0.le]

private theorem decayConst_nonneg {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) : 0 ≤ decayConst K θ := by
  unfold decayConst
  positivity

/-- The error term in `Δ (-log |α|²)` is absorbed by the gradient bound. Here `a = |α|`, `g = |∇α|`
and `d = |∂bar α|`. -/
private theorem error_le_of_sq_le {r K θ a g d : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hθ : 0 < θ)
    (ha : θ ≤ a) (hg : 0 ≤ g) (hgK : g ^ 2 ≤ K * (r * max (1 - a ^ 2) 0 + 1)) (hd : d ≤ K)
    (ha1 : a ^ 2 ≤ 1) :
    32 * (g * d) / a ^ 2 ≤ r / 4 * (1 - a ^ 2) + 1 / 4 + (32 * K / θ ^ 2) ^ 2 * (1 + K) := by
  rw [max_eq_left (by linarith)] at hgK
  set A := 32 * K / θ ^ 2
  have h₁ : 32 * (g * d) / a ^ 2 ≤ A * g := by
    calc 32 * (g * d) / a ^ 2 ≤ 32 * (g * K) / θ ^ 2 := by gcongr
      _ = A * g := by simp only [A]; ring
  have h₂ : g ^ 2 / (1 + K) ≤ r * (1 - a ^ 2) + 1 := by
    rw [div_le_iff₀' (by positivity)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 ha1)]
  have h₃ : g ^ 2 / (1 + K) / 4 + A ^ 2 * (1 + K) - A * g =
      (g / 2 - A * (1 + K)) ^ 2 / (1 + K) := by field_simp; ring
  have h₄ : 0 ≤ (g / 2 - A * (1 + K)) ^ 2 / (1 + K) := by positivity
  linarith

/-- The real inequality behind the decay. Here `a = |α|`, `b = |β|`, `g = |∇α|`, `d = |∂bar α|`,
`p = ⟪∇*∇α, α⟫` and `Λ = Δ (-log |α|²)`. -/
private theorem neg_log_sq_le {r K θ a b g d p Λ : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hθ : 0 < θ)
    (ha : θ ≤ a) (hg : 0 ≤ g) (hb : r * b ^ 2 ≤ K)
    (hgK : g ^ 2 ≤ K * (r * max (1 - a ^ 2) 0 + 1)) (hd : d ≤ K)
    (hp : r / 4 * (1 - a ^ 2 - b ^ 2) * a ^ 2 - K * a ≤ p)
    (hΛ : 2 * p / a ^ 2 - 32 * (g * d) / a ^ 2 ≤ Λ) (hlog : 0 < -Real.log (a ^ 2)) :
    -Real.log (a ^ 2) ≤ (2 / (θ * √r)) ^ 2 * Λ + 4 / θ ^ 2 * decayConst K θ / r := by
  have ha0 : 0 < a := hθ.trans_le ha
  have hq : 0 < a ^ 2 := by positivity
  have hθq : θ ^ 2 ≤ a ^ 2 := by gcongr
  have hq1 : a ^ 2 < 1 := by
    by_contra! h
    linarith [Real.log_nonneg h]
  -- `θ² U ≤ |α|² U ≤ 1 - |α|²` for `U = -log |α|²`.
  have hU : θ ^ 2 * -Real.log (a ^ 2) ≤ 1 - a ^ 2 := by
    have h₁ := Real.log_le_sub_one_of_pos (inv_pos.2 hq)
    rw [Real.log_inv] at h₁
    calc θ ^ 2 * -Real.log (a ^ 2) ≤ a ^ 2 * -Real.log (a ^ 2) := by gcongr
      _ ≤ a ^ 2 * ((a ^ 2)⁻¹ - 1) := by gcongr
      _ = 1 - a ^ 2 := by field_simp
  -- The main term.
  have h₁ : r / 2 * (1 - a ^ 2) - K / 2 - 2 * K / θ ≤ 2 * p / a ^ 2 := by
    have h₂ : 2 * (r / 4 * (1 - a ^ 2 - b ^ 2) * a ^ 2 - K * a) / a ^ 2 =
        r / 2 * (1 - a ^ 2) - r * b ^ 2 / 2 - 2 * K / a := by field_simp; ring
    have h₃ : 2 * K / a ≤ 2 * K / θ := by gcongr
    have h₄ : 2 * (r / 4 * (1 - a ^ 2 - b ^ 2) * a ^ 2 - K * a) / a ^ 2 ≤ 2 * p / a ^ 2 := by
      gcongr
    linarith
  have h₂ := error_le_of_sq_le hr hK hθ ha hg hgK hd hq1.le
  have h₃ : r / 4 * (θ ^ 2 * -Real.log (a ^ 2)) ≤ Λ + decayConst K θ := by
    have h₄ : r / 4 * (θ ^ 2 * -Real.log (a ^ 2)) ≤ r / 4 * (1 - a ^ 2) := by gcongr
    unfold decayConst
    linarith
  have hs : √r ^ 2 = r := Real.sq_sqrt hr.le
  calc -Real.log (a ^ 2) = 4 / (θ ^ 2 * r) * (r / 4 * (θ ^ 2 * -Real.log (a ^ 2))) := by
        field_simp
    _ ≤ 4 / (θ ^ 2 * r) * (Λ + decayConst K θ) := by gcongr
    _ = _ := by rw [div_pow, mul_pow, hs]; field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {J : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {G : Type*} [NormedAddCommGroup G]

/-! ### Decay on a ball where the section is bounded below -/

variable (I M) in
/-- On a ball of radius `R` where `|α| > θ`, the vacuum defect at the centre is exponentially small
in `θ √r R`, up to `O(1 / r)`. The rate `c` depends only on `M`. -/
private theorem exists_forall_one_sub_norm_sq_le_mul_exp_add_of_forall_lt_norm
    (hE : finrank ℝ E = 4) :
    ∃ c > 0, ∃ h₀ > 0, ∀ {r K θ : ℝ}, 0 < r → 0 ≤ K → 0 < θ → θ ≤ 1 → 2 / (θ * √r) ≤ h₀ →
      ∀ {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
        {JV : Π x : M, V x →L[ℝ] V x} {α : Π x : M, V x} {β : M → G},
      cov.IsHermitianLine JV → (∀ x (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) →
      CMDiff ∞ (T% α) → (∀ y, r * ‖β y‖ ^ 2 ≤ K) →
      (∀ y, ‖cov α y‖ ^ 2 ≤ K * (r * max (1 - ‖α y‖ ^ 2) 0 + 1)) →
      (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      (∀ y, r / 4 * (1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2) * ‖α y‖ ^ 2 - K * ‖α y‖ ≤
        ⟪cov.roughLaplacian (leviCivitaConnection I M) α y, α y⟫) →
      ∀ {z R}, 0 ≤ R → (∀ y ∈ closedBall z R, θ < ‖α y‖) →
        1 - ‖α z‖ ^ 2 ≤ 2 * -Real.log (θ ^ 2) * Real.exp (-(c * θ / 2 * √r * R)) +
          2 * (4 / θ ^ 2 * decayConst K θ / r) := by
  obtain ⟨c, hc, h₀, hh₀, hdecay⟩ :=
    Manifold.exists_forall_le_mul_exp_neg_add_of_le_sq_mul_laplaceBeltrami I M
  refine ⟨c, hc, h₀, hh₀, fun {r K θ} hr hK hθ hθ1 hh cov _ JV α β hL hJ hα hβ hdα hdbar hW z R hR
    hlow ↦ ?_⟩
  have : 0 < √r := Real.sqrt_pos.2 hr
  have hne (y : M) (hy : y ∈ closedBall z R) : α y ≠ 0 := norm_pos_iff.1 (hθ.trans (hlow y hy))
  have hsq : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖α y‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (hα.inner_bundle hα).of_le (by simp)
  have hz := hdecay (fun y ↦ -Real.log (‖α y‖ ^ 2)) z (2 / (θ * √r)) R (-Real.log (θ ^ 2))
    (4 / θ ^ 2 * decayConst K θ / r) (by positivity) hh hR
    (neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ hθ.le hθ1)))
    (div_nonneg (mul_nonneg (by positivity) (decayConst_nonneg hK hθ)) hr.le)
    (fun y hy ↦ ((Real.contDiffAt_log.2 (pow_ne_zero 2 (norm_ne_zero_iff.2
      (hne y hy)))).contMDiffAt.comp y (hsq y)).neg)
    (fun y hy ↦ by
      have := (hlow y hy).le
      exact neg_le_neg (Real.log_le_log (by positivity) (by gcongr)))
    (fun y hy hpos ↦ by
      have hΛ := hL.sub_le_laplaceBeltrami_neg_log_norm_sq (j := J) hJ hα (hne y hy)
      rw [hE, show (8 : ℝ) * (4 : ℕ) = 32 by norm_num] at hΛ
      exact neg_log_sq_le hr hK hθ (hlow y hy).le (ContinuousLinearMap.opNorm_nonneg _) (hβ y)
        (hdα y) (hdbar y) (hW y) hΛ hpos)
  have hexp : c * R / (2 / (θ * √r)) = c * θ / 2 * √r * R := by field_simp
  rw [hexp] at hz
  have hzne := hne z (mem_closedBall_self hR)
  linarith [Real.log_le_sub_one_of_pos (show 0 < ‖α z‖ ^ 2 by positivity)]

/-! ### Decay away from the zeros, and localization -/

variable [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation I M (Fin (2 + 2))}
  (hJo : J.IsCompatibleOrientation o) (hω : (J.kahlerTwoForm hJo.inner_apply_apply).IsClosed)
  (JV : Π x : M, V x →L[ℝ] V x)

include hω

/-- **Exponential decay of the vacuum defect away from the zeros.** Let `(V, J_V)` be a Hermitian
line over a closed four-manifold `M` with closed Kähler form, and fix `K, m ≥ 0`. There are
`C, c > 0` and `r₀ ≥ 1` such that for every `r ≥ r₀`, every unitary connection `∇` on `V` with
curvature form `F = i F_∇` and every smooth section `α` of `V` with

* Taubes's coarse estimates for `F`, `|α|` and `β` with constant `K`,
* `|∇α|² ≤ K (r max (1 - |α|²) 0 + 1)` and `|∂bar_∇ α| ≤ K`,
* `(r / 4) (1 - |α|² - |β|²) |α|² - K |α| ≤ ⟪∇*∇α, α⟫`,
* total defect energy at most `m`,

every point `z` at distance at least `R` from the zeros of `α` satisfies
`max (1 - |α(z)|²) 0 ≤ C / r + C exp (-c √r R)`. If `α` has no zeros, every `R` is allowed. -/
theorem exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner {K m : ℝ} (hK : 0 ≤ K)
    (hm : 0 ≤ m) :
    ∃ C > 0, ∃ c > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ Φ : SmoothForm I M ℝ 2,
      (∀ y, Φ.val y = -cov.lineCurvatureForm JV y) →
      ∀ (α : Π x : M, V x) (β : M → G), CMDiff ∞ (T% α) →
      IsCoarselyBounded hJo Φ (fun y ↦ ‖α y‖) β r K →
      (∀ y, ‖cov α y‖ ^ 2 ≤ K * (r * max (1 - ‖α y‖ ^ 2) 0 + 1)) →
      (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      (∀ y, r / 4 * (1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2) * ‖α y‖ ^ 2 - K * ‖α y‖ ≤
        ⟪cov.roughLaplacian (leviCivitaConnection I M) α y, α y⟫) →
      defectMeasure (riemannianVolume I M) r (fun y ↦ ‖α y‖) β univ ≤ ENNReal.ofReal m →
      ∀ z R, (∀ y, α y = 0 → R ≤ dist z y) →
        max (1 - ‖α z‖ ^ 2) 0 ≤ C / r + C * Real.exp (-(c * √r * R)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 1, one_pos, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z ↦ isEmptyElim z⟩
  have hE : finrank ℝ E = 4 := (o.fact_finrank_tangentSpace x₀).out
  obtain ⟨θ₀, hθ₀, r₁, hr₁, hloc⟩ := exists_forall_exists_eq_zero_dist_lt_of_norm_le (F := F)
    (G := G) hJo hω JV (add_nonneg zero_le_one hK) hm one_pos
  obtain ⟨c₀, hc₀, h₀, hh₀, hdecay⟩ :=
    exists_forall_one_sub_norm_sq_le_mul_exp_add_of_forall_lt_norm I M (J := J) (F := F) (V := V)
      (G := G) hE
  set θ := min θ₀ 1
  have hθ : 0 < θ := lt_min hθ₀ one_pos
  set A := -Real.log (θ ^ 2)
  have hA : 0 ≤ A := neg_nonneg.2 (Real.log_nonpos (by positivity)
    (pow_le_one₀ hθ.le (min_le_right _ _)))
  set B := 4 / θ ^ 2 * decayConst K θ
  have hB : 0 ≤ B := mul_nonneg (by positivity) (decayConst_nonneg hK hθ)
  set c := c₀ * θ / 2
  have hc : 0 < c := by positivity
  set C := (2 * A + 1) * Real.exp c + 2 * B
  refine ⟨C, by positivity, c, hc, max r₁ ((2 / (θ * h₀)) ^ 2), hr₁.trans (le_max_left _ _),
    fun r hr cov _ hL Φ hΦ α β hα hF hdα hdbar hW hmass z R hzR ↦ ?_⟩
  have hr1 : 1 ≤ r := hr₁.trans ((le_max_left _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hs : 0 < √r := Real.sqrt_pos.2 hr0
  rcases le_or_gt (√r * R) 1 with hR | hR
  · -- Within `1 / √r` of the zeros the exponential is bounded below.
    have h₁ := one_le_mul_exp (C := C) hc.le (by nlinarith [Real.exp_pos c]) hR
    rw [← mul_assoc] at h₁
    have h₂ : max (1 - ‖α z‖ ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg ‖α z‖]) zero_le_one
    exact h₂.trans (h₁.trans (le_add_of_nonneg_left (by positivity)))
  -- On the ball of radius `R - 1 / √r` about `z` the section is bounded below by `θ`.
  have hlow (y : M) (hy : y ∈ closedBall z (R - 1 / √r)) : θ < ‖α y‖ := by
    by_contra! h
    obtain ⟨w, hw, hwy⟩ := hloc r ((le_max_left _ _).trans hr) cov hL Φ hΦ α β hα
      (hF.mono hr0.le (by linarith)) (fun x ↦ le_mul_sqrt_of_sq_le hr1 hK (hdα x))
      (fun x ↦ (hdbar x).trans (by linarith)) hmass y (h.trans (min_le_left _ _))
    linarith [hzR w hw, dist_triangle_right z w y, mem_closedBall'.1 hy]
  have hz := hdecay hr0 hK hθ (min_le_right _ _)
    (two_div_mul_sqrt_le hr0 hθ hh₀ ((le_max_right _ _).trans hr)) hL hJo.inner_apply_apply hα
    hF.mul_norm_sq_le hdα hdbar hW (sub_nonneg.2 ((div_le_iff₀' hs).2 hR.le)) hlow
  have hexp : Real.exp (-(c * √r * (R - 1 / √r))) = Real.exp c * Real.exp (-(c * √r * R)) := by
    rw [← Real.exp_add]
    congr 1; field_simp; ring
  rw [hexp] at hz
  refine max_le (hz.trans ?_) (by positivity)
  calc _ = 2 * B / r + 2 * A * Real.exp c * Real.exp (-(c * √r * R)) := by ring
    _ ≤ _ := by
      gcongr
      · exact le_add_of_nonneg_left (by positivity)
      · nlinarith [Real.exp_pos c]

/-- **Taubes's zero localization, for every threshold below one.** Under the hypotheses of
`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner`, for every
`σ < 1` there are `L` and `r₀ ≥ 1`, independent of the solution, such that for `r ≥ r₀` every point
`z` with `|α(z)|² ≤ σ` has a zero of `α` at distance at most `L / √r`. In particular `|α|² > σ`
everywhere if `α` has no zeros. -/
theorem exists_forall_exists_eq_zero_dist_le_of_norm_sq_le {K m σ : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hσ : σ < 1) :
    ∃ L, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ Φ : SmoothForm I M ℝ 2,
      (∀ y, Φ.val y = -cov.lineCurvatureForm JV y) →
      ∀ (α : Π x : M, V x) (β : M → G), CMDiff ∞ (T% α) →
      IsCoarselyBounded hJo Φ (fun y ↦ ‖α y‖) β r K →
      (∀ y, ‖cov α y‖ ^ 2 ≤ K * (r * max (1 - ‖α y‖ ^ 2) 0 + 1)) →
      (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      (∀ y, r / 4 * (1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2) * ‖α y‖ ^ 2 - K * ‖α y‖ ≤
        ⟪cov.roughLaplacian (leviCivitaConnection I M) α y, α y⟫) →
      defectMeasure (riemannianVolume I M) r (fun y ↦ ‖α y‖) β univ ≤ ENNReal.ofReal m →
      ∀ z, ‖α z‖ ^ 2 ≤ σ → ∃ y, α y = 0 ∧ dist z y ≤ L / √r := by
  obtain ⟨C, hC, c, hc, r₁, hr₁, hdecay⟩ :=
    exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner (F := F) (G := G) hJo hω JV
      hK hm
  obtain ⟨L, r₂, -, hloc⟩ := exists_forall_exists_dist_le_of_le C c 0 hc hσ
  refine ⟨L, max r₁ r₂, hr₁.trans (le_max_left _ _),
    fun r hr cov _ hL Φ hΦ α β hα hF hdα hdbar hW hmass z hz ↦ ?_⟩
  have hr0 : 0 < r := by linarith [(le_max_left r₁ r₂).trans hr]
  have : 0 < √r := Real.sqrt_pos.2 hr0
  have hoff (R : ℝ) (hR : ∀ y ∈ {y | α y = 0}, R ≤ dist z y) : max (1 - ‖α z‖ ^ 2) 0 ≤
      C / r * max (1 - ‖α z‖ ^ 2) 0 + C / r + C * Real.exp (-(c * R / (1 / √r))) := by
    have h := hdecay r ((le_max_left _ _).trans hr) cov hL Φ hΦ α β hα hF hdα hdbar hW hmass z R hR
    have h₀ : 0 ≤ C / r * max (1 - ‖α z‖ ^ 2) 0 := by positivity
    have h₁ : c * R / (1 / √r) = c * √r * R := by field_simp
    rw [h₁]
    linarith
  obtain ⟨y, hy, hzy⟩ := hloc (fun y ↦ ‖α y‖ ^ 2) {y | α y = 0} r (1 / √r)
    ((le_max_right _ _).trans hr) (by positivity) z (fun R _ hR ↦ hoff R hR) hz
  exact ⟨y, hy, by simpa only [mul_one_div] using hzy⟩

/-- **A section without zeros is close to the vacuum.** Under the hypotheses of
`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner`, there are
`C > 0` and `r₀ ≥ 1`, independent of the solution, such that for `r ≥ r₀` a section `α` with no
zeros satisfies `max (1 - |α|²) 0 ≤ C / r` everywhere. -/
theorem exists_forall_max_one_sub_norm_sq_le_div_of_forall_ne_zero {K m : ℝ} (hK : 0 ≤ K)
    (hm : 0 ≤ m) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ Φ : SmoothForm I M ℝ 2,
      (∀ y, Φ.val y = -cov.lineCurvatureForm JV y) →
      ∀ (α : Π x : M, V x) (β : M → G), CMDiff ∞ (T% α) →
      IsCoarselyBounded hJo Φ (fun y ↦ ‖α y‖) β r K →
      (∀ y, ‖cov α y‖ ^ 2 ≤ K * (r * max (1 - ‖α y‖ ^ 2) 0 + 1)) →
      (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      (∀ y, r / 4 * (1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2) * ‖α y‖ ^ 2 - K * ‖α y‖ ≤
        ⟪cov.roughLaplacian (leviCivitaConnection I M) α y, α y⟫) →
      defectMeasure (riemannianVolume I M) r (fun y ↦ ‖α y‖) β univ ≤ ENNReal.ofReal m →
      (∀ y, α y ≠ 0) → ∀ z, max (1 - ‖α z‖ ^ 2) 0 ≤ C / r := by
  obtain ⟨C, hC, c, hc, r₀, hr₀, hdecay⟩ :=
    exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner (F := F) (G := G) hJo hω JV
      hK hm
  refine ⟨C, hC, r₀, hr₀, fun r hr cov _ hL Φ hΦ α β hα hF hdα hdbar hW hmass hne z ↦ ?_⟩
  have hs : 0 < √r := Real.sqrt_pos.2 (by linarith)
  -- Every radius is allowed, and the exponential tends to zero with the radius.
  have hlim : Tendsto (fun R : ℝ ↦ C / r + C * Real.exp (-(c * √r * R))) atTop
      (𝓝 (C / r + C * 0)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < c * √r))).const_mul C).const_add _
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun R ↦ hdecay r hr cov hL Φ hΦ α β hα hF hdα hdbar hW hmass z R
    fun y hy ↦ absurd hy (hne y)

end TauCeti.SeibergWitten
