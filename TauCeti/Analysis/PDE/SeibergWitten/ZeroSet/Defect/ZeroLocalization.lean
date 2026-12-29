/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ClosedManifold
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DiscSlicing

/-!
# Localization of the zeros on a closed symplectic four-manifold

Let `M` be a closed symplectic four-manifold with a compatible almost complex structure `J` and the
metric they define, and let `(V, J_V)` be a Hermitian line over `M`. At a large parameter `r`, a
solution of the Seiberg–Witten equations perturbed by `r ω` gives a unitary connection `∇` on the
twisting line `V`, with real curvature form `F = i F_∇`, a section `α` of `V` and a component `β`
off the canonical line. This file proves that `α` can only be small near its zeros, on the scale
`r^(-1/2)`: for every `ρ > 0` there are `θ > 0` and `r₀` such that, for `r ≥ r₀`,

`|α(z)| ≤ θ` implies that `α` has a zero at distance less than `ρ / √r` from `z`

(`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_lt_of_norm_le`). The constants do not
depend on `r`, on the solution or on `z`. In particular `|α| > θ` everywhere if `α` has no zeros
(`TauCeti.SeibergWitten.exists_forall_lt_norm_of_forall_ne_zero`).

**Hypotheses.** On the solution only Taubes's first-order estimates are used, with a constant `K`:
the coarse estimates (`TauCeti.SeibergWitten.IsCoarselyBounded`), the bounds `|∇α| ≤ K √r` and
`|∂bar_∇ α| ≤ K`, and a bound `m` on the total defect energy
`E_r(M) = (r / 4) ∫ |1 - |α|² - |β|²|`. No bounds on higher derivatives or on the derivatives of the
curvature enter.

For solutions in a flat chart whose blow-ups are bounded in every order,
`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le` allows every
threshold `|α|² ≤ σ` with `σ < 1`, with a zero at distance `O(r^(-1/2))`. Here the metric is curved
and only small thresholds are allowed, but the distance is an arbitrarily small multiple of
`r^(-1/2)`.

**The argument.** If `α` is very small at `z` but has no zero in the ball of radius `ρ / √r`, then
`|α| ≤ 1 / 2` on the ball of radius `R / √r`, for `R` as large as we like
(`TauCeti.SeibergWitten.exists_forall_norm_le_of_forall_mem_ball_ne_zero`, by Hurwitz's theorem
along nearly pseudoholomorphic discs). The energy density is then at least `r / 8` on that ball,
whose volume is of order `R⁴ / r²`, so its energy is at least of order `R⁴ / r`. This contradicts
Taubes's quadratic upper bound `E_r(B_σ) ≤ b σ²`, which is `b R² / r` at this radius
(`TauCeti.SeibergWitten.exists_forall_defectMeasure_closedBall_le`), once `R` is large.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.4).
-/

public section

noncomputable section

open Bundle CovariantDerivative Metric Module Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {J : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}
  (hJo : J.IsCompatibleOrientation o) (hω : (J.kahlerTwoForm hJo.inner_apply_apply).IsClosed)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  (JV : Π x : M, V x →L[ℝ] V x)
  {G : Type*} [NormedAddCommGroup G]

omit [I.Boundaryless] [CompactSpace M] [IsRiemannianManifold I M] [MeasurableSpace M]
  [BorelSpace M] in
/-- Under Taubes's coarse estimates at `r ≥ 1` the curvature is bounded by a multiple of `r`. -/
private theorem IsCoarselyBounded.abs_apply_le_mul {hJo : J.IsCompatibleOrientation o}
    {Φ : SmoothForm I M ℝ 2} {a : M → ℝ} {β : M → G} {r K : ℝ}
    (h : IsCoarselyBounded hJo Φ a β r K) (hr : 1 ≤ r) (hK : 0 ≤ K) (y : M)
    (u v : TangentSpace I y) :
    |Φ.val y ![u, v]| ≤ ((2 + K) * (1 + K) + K * (K + 4)) * r * ‖u‖ * ‖v‖ := by
  refine ((h.isCurvatureDensity hr hK).abs_apply_le y u v).trans ?_
  have h₁ : |1 - ‖a y‖ ^ 2 - ‖β y‖ ^ 2| ≤ 1 + K := by
    have h₂ := h.norm_sq_add_norm_sq_le y
    have h₃ : K / r ≤ K := div_le_self hK hr
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖a y‖, sq_nonneg ‖β y‖]
  have h₄ : (2 + K) * (r / 4 * |1 - ‖a y‖ ^ 2 - ‖β y‖ ^ 2|) + K * (K + 4) ≤
      ((2 + K) * (1 + K) + K * (K + 4)) * r := by
    have h₅ : K * (K + 4) ≤ K * (K + 4) * r := le_mul_of_one_le_right (by positivity) hr
    calc _ ≤ (2 + K) * (r * (1 + K)) + K * (K + 4) * r :=
          add_le_add (by gcongr; linarith) h₅
      _ = _ := by ring
  gcongr

/-- Comparison of a quartic lower bound and a quadratic upper bound at the radius `R / √r`. -/
private theorem mul_sq_le_of_mul_pow_four_le {κ b r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : κ * r * (1 / 2) * (R / √r) ^ 4 ≤ b * (R / √r) ^ 2) : κ * R ^ 2 ≤ 2 * b := by
  have h4 : √r ^ 4 = r ^ 2 := by rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr.le]
  rw [div_pow, div_pow, h4, Real.sq_sqrt hr.le] at h
  refine le_of_mul_le_mul_right (a := R ^ 2 / r) ?_ (by positivity)
  calc _ = 2 * (κ * r * (1 / 2) * (R ^ 4 / r ^ 2)) := by field_simp
    _ ≤ 2 * (b * (R ^ 2 / r)) := by gcongr
    _ = _ := by ring

include hω

/-- **Taubes's zero localization on a closed symplectic four-manifold.** Let `(V, J_V)` be a
Hermitian line over a closed four-manifold `M` with closed Kähler form, and fix `K, m ≥ 0` and
`ρ > 0`. There are `θ > 0` and `r₀ ≥ 1` such that for every `r ≥ r₀`, every unitary connection `∇`
on `V` with curvature form `F = i F_∇` and every smooth section `α` of `V` with

* Taubes's coarse estimates for `F`, `|α|` and `β` with constant `K`,
* `|∇α| ≤ K √r` and `|∂bar_∇ α| ≤ K`,
* total defect energy at most `m`,

every point `z` with `|α(z)| ≤ θ` has a zero of `α` at distance less than `ρ / √r`.

The radius `ρ` may be as small as desired, at the cost of a smaller threshold `θ`. -/
theorem exists_forall_exists_eq_zero_dist_lt_of_norm_le {K m ρ : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hρ : 0 < ρ) :
    ∃ θ > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ Φ : SmoothForm I M ℝ 2,
      (∀ y, Φ.val y = -cov.lineCurvatureForm JV y) →
      ∀ (α : Π x : M, V x) (β : M → G), CMDiff ∞ (T% α) →
      IsCoarselyBounded hJo Φ (fun y ↦ ‖α y‖) β r K →
      (∀ y, ‖cov α y‖ ≤ K * √r) → (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      defectMeasure (riemannianVolume I M) r (fun y ↦ ‖α y‖) β univ ≤ ENNReal.ofReal m →
      ∀ z, ‖α z‖ ≤ θ → ∃ y, α y = 0 ∧ dist y z < ρ / √r := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ z ↦ isEmptyElim z⟩
  have hE : finrank ℝ E = 4 := (o.fact_finrank_tangentSpace x₀).out
  obtain ⟨b, hb, hup⟩ := exists_forall_defectMeasure_closedBall_le (G := ℝ) (G' := G) hJo hω hK hm
    one_pos
  obtain ⟨κ, hκ, R₀, hR₀, hlow⟩ :=
    exists_forall_ofReal_mul_le_defectMeasure_closedBall I M (G := ℝ) (G' := G) hE
  -- At the radius `R / √r` the lower bound `κ R⁴ / (2 r)` exceeds the upper bound `b R² / r`.
  set R : ℝ := 2 * b / κ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  have hκR : 2 * b < κ * R ^ 2 := by
    have h₁ : κ * R = 2 * b + κ := by simp only [R]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ κ * R)]
  set K' : ℝ := (2 + K) * (1 + K) + K * (K + 4)
  have hKK' : K ≤ K' := by simp only [K']; nlinarith
  obtain ⟨θ, hθ, r₁, hr₁, hball⟩ := exists_forall_norm_le_of_forall_mem_ball_ne_zero (F := F)
    hJo.inner_apply_apply hω hE JV (1 + K) (hK.trans hKK') hρ (zero_le_one.trans hR)
    (one_half_pos (α := ℝ))
  refine ⟨θ, hθ, max r₁ (max (4 * K) ((R / R₀) ^ 2)), hr₁.trans (le_max_left _ _),
    fun r hr cov _ hL Φ hΦ α β hα hF hdα hdbar hmass z hz ↦ ?_⟩
  have hr1 : 1 ≤ r := hr₁.trans ((le_max_left _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hs : 0 < √r := Real.sqrt_pos.2 hr0
  by_contra! hne
  -- Without a zero near `z`, `|α| ≤ 1 / 2` on the ball of radius `R / √r`.
  have hsmall := hball r ((le_max_left _ _).trans hr) cov hL α hα
    (fun y u v ↦ by simpa [hΦ] using hF.abs_apply_le_mul hr1 hK y u v)
    (fun y ↦ by
      have h₁ := hF.norm_sq_add_norm_sq_le y
      have h₂ : K / r ≤ K := div_le_self hK hr1
      rw [norm_norm] at h₁
      nlinarith [sq_nonneg ‖β y‖, norm_nonneg (α y)])
    (fun y ↦ (hdα y).trans (by gcongr)) (fun y ↦ (hdbar y).trans hKK') z
    (fun y hy h ↦ (hne y h).not_gt hy) hz
  have hdens (y : M) (hy : y ∈ closedBall z (R / √r)) :
      1 / 2 ≤ |1 - ‖‖α y‖‖ ^ 2 - ‖β y‖ ^ 2| := by
    have h₁ : ‖α y‖ ^ 2 ≤ 1 / 4 := by nlinarith [hsmall y hy, norm_nonneg (α y)]
    have h₂ : ‖β y‖ ^ 2 ≤ 1 / 4 := by
      have h₃ : 4 * K ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
      nlinarith [hF.mul_norm_sq_le y]
    rw [norm_norm]
    exact le_trans (by linarith) (le_abs_self _)
  have hRr : R / √r ≤ R₀ := (div_le_comm₀ hs hR₀).2 (Real.le_sqrt_of_sq_le
    ((le_max_right _ _).trans ((le_max_right _ _).trans hr)))
  have h := (hlow r (1 / 2) hr0.le (by norm_num) (fun y ↦ ‖α y‖) β z (R / √r) (by positivity) hRr
    hdens).trans (hup r hr1 Φ _ β hF hmass z (R / √r) (by gcongr))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact (mul_sq_le_of_mul_pow_four_le hr0 (by positivity) h).not_gt hκR

/-- **A section without zeros is bounded below.** Under the hypotheses of
`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_lt_of_norm_le`, there are `θ > 0` and
`r₀ ≥ 1`, independent of the solution, such that for `r ≥ r₀` a section `α` with no zeros satisfies
`|α| > θ` everywhere. -/
theorem exists_forall_lt_norm_of_forall_ne_zero {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) :
    ∃ θ > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ Φ : SmoothForm I M ℝ 2,
      (∀ y, Φ.val y = -cov.lineCurvatureForm JV y) →
      ∀ (α : Π x : M, V x) (β : M → G), CMDiff ∞ (T% α) →
      IsCoarselyBounded hJo Φ (fun y ↦ ‖α y‖) β r K →
      (∀ y, ‖cov α y‖ ≤ K * √r) → (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      defectMeasure (riemannianVolume I M) r (fun y ↦ ‖α y‖) β univ ≤ ENNReal.ofReal m →
      (∀ y, α y ≠ 0) → ∀ z, θ < ‖α z‖ := by
  obtain ⟨θ, hθ, r₀, hr₀, h⟩ :=
    exists_forall_exists_eq_zero_dist_lt_of_norm_le (F := F) (G := G) hJo hω JV hK hm one_pos
  refine ⟨θ, hθ, r₀, hr₀, fun r hr cov _ hL Φ hΦ α β hα hF hdα hdbar hmass hne z ↦ ?_⟩
  by_contra! hz
  obtain ⟨y, hy, -⟩ := h r hr cov hL Φ hΦ α β hα hF hdα hdbar hmass z hz
  exact hne y hy

end TauCeti.SeibergWitten
