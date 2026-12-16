/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
public import TauCeti.Analysis.Convex.TangentGrowth
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Hölder gradients from contained sections and Monge–Ampère bounds

Let `Ω` be an open set and `u : E → ℝ` satisfy two-sided Aleksandrov Monge–Ampère bounds
`λ μ ≤ MA_u ≤ Λ μ`, `0 < λ` (which forces `Ω` to be convex and `u` to be convex on it), and let
`H > 0` be a common height of sections, centred at points of an open `U ⊆ Ω` with any supporting
slope, that are bounded with closure inside `Ω`. Then `u` is differentiable on every compact
`K ⊆ U` and its gradient is Hölder there with the exponent `(1 + C Λ / λ)⁻¹`, where the
engulfing constant `C` depends only on the space and the Haar measure. Neither differentiability
of `u` nor a Lipschitz bound outside `Ω` is assumed: the supporting slopes near `K` are bounded
because `u` is bounded on a compact neighbourhood of `K`.
Engulfing gives a comparison of tangent errors for all supporting slopes, and the tangent-growth
estimate converts this comparison into differentiability and the standard `HolderOnWith`
conclusion.

This is a conditional section estimate in Caffarelli's interior regularity argument. The
engulfing theorem and its sources are in `TauCeti.Analysis.Convex.MongeAmpere.Engulfing`; the
analytic tangent-growth argument and its sources are in `TauCeti.Analysis.Convex.TangentGrowth`.
-/

public section

open MeasureTheory Measure Set Metric
open scoped Gradient NNReal ENNReal RealInnerProductSpace

namespace TauCeti

private lemma reverse_gap_le_of_convexSection
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Ω : Set E} {u : E → ℝ} {x y : E} {ℓ m : E →ₗ[ℝ] ℝ} {θ H : ℝ}
    (hx : x ∈ Ω) (hθ : 1 ≤ θ)
    (hD : 0 ≤ u y - u x - ℓ (y - x))
    (hH : 2 * (u y - u x - ℓ (y - x)) < H)
    (heng : ∀ h : ℝ, u y - u x - ℓ (y - x) < h → 2 * h ≤ H →
      convexSection Ω u x ℓ h ⊆ convexSection Ω u y m (θ * h)) :
    u x - u y - m (x - y) ≤ θ * (u y - u x - ℓ (y - x)) := by
  let D := u y - u x - ℓ (y - x)
  have hθ1 : 0 < θ + 1 := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min (ε / (θ + 1)) ((H - 2 * D) / 2)
  have hδ : 0 < δ := lt_min (div_pos hε hθ1) (by dsimp only [D]; linarith)
  have hδH : 2 * (D + δ) ≤ H := by
    have h := min_le_right (ε / (θ + 1)) ((H - 2 * D) / 2)
    dsimp only [δ]
    linarith
  have hxS : x ∈ convexSection Ω u x ℓ (D + δ) := by
    refine mem_convexSection_iff.2 ⟨hx, ?_⟩
    simp only [sub_self, map_zero]
    dsimp only [D] at hδ ⊢
    linarith
  have hs := mem_convexSection_iff.1
    (heng (D + δ) (by dsimp only [D]; linarith) hδH hxS)
  have hδε : θ * δ ≤ ε := by
    calc
      θ * δ ≤ (θ + 1) * δ := by nlinarith
      _ ≤ (θ + 1) * (ε / (θ + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hθ1.le
      _ = ε := mul_div_cancel₀ _ hθ1.ne'
  dsimp only [D] at hs hδε ⊢
  nlinarith only [hs.2, hδε]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The slopes supporting a function convex on an open set `Ω` are bounded on a closed
thickening of a compact set `K ⊆ U`, where `U ⊆ Ω` is open, and that thickening lies in `U`. -/
private lemma exists_cthickening_subset_and_norm_le {Ω U K : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hK : IsCompact K) (hKU : K ⊆ U) (hu : ConvexOn ℝ Ω u) :
    ∃ ρ > 0, cthickening ρ K ⊆ U ∧ ∃ L : ℝ, ∀ z ∈ cthickening ρ K, ∀ q : E,
      (∀ y ∈ Ω, u z + ⟪y - z, q⟫ ≤ u y) → ‖q‖ ≤ L := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨M, hM⟩ := hK.cthickening.exists_bound_of_continuousOn
    ((hu.continuousOn hΩ).mono (hρU.trans hUΩ))
  have hρ' : 0 < ρ / 2 := half_pos hρ
  have hball (z : E) (hz : z ∈ cthickening (ρ / 2) K) : closedBall z (ρ / 2) ⊆ cthickening ρ K :=
    (closedBall_subset_cthickening hz _).trans
      ((cthickening_cthickening_subset hρ'.le hρ'.le K).trans_eq (by rw [add_halves]))
  refine ⟨ρ / 2, hρ', (cthickening_mono (half_le_self hρ.le) K).trans hρU, 2 * M / (ρ / 2),
    fun z hz q hq => (le_div_iff₀ hρ').2 ?_⟩
  rw [mul_comm]
  exact mul_norm_le_of_forall_add_inner_le hρ'.le ((hball z hz).trans (hρU.trans hUΩ))
    (fun y hy => (Real.norm_eq_abs (u y)) ▸ hM y (hball z hz hy)) hq

omit [FiniteDimensional ℝ E] in
/-- A slope `p` supporting `u` relative to `Ω` at `x` gives a linear functional supporting it. -/
private lemma add_innerₗ_sub_le {Ω : Set E} {u : E → ℝ} {x p : E}
    (hp : ∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) : ∀ y ∈ Ω, u x + (innerₗ E p y - innerₗ E p x) ≤ u y :=
  fun y hy => by
    rw [← map_sub, innerₗ_apply_apply, real_inner_comm]
    exact hp y hy

variable [MeasurableSpace E] [BorelSpace E]

/-- A positive lower bound `λ μ ≤ MA_u` on an open set `Ω` forces `u` to be convex on `Ω`:
otherwise the Monge–Ampère measure of its extension by `⊤` vanishes. -/
private lemma convexOn_of_smul_restrict_le_mongeAmpereMeasure_ite (μ : Measure E)
    [μ.IsAddHaarMeasure] {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {lam : ℝ≥0}
    (hΩ : IsOpen Ω) (hlam : 0 < lam)
    (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤)) :
    ConvexOn ℝ Ω u := by
  by_contra h
  rw [mongeAmpereMeasure_eq_zero_of_not_convex μ (mt convexOn_iff_convex_epigraph_ite.2 h)] at hlo
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact h ⟨convex_empty, fun x hx ↦ hx.elim⟩
  simpa [hlam.ne', (hΩ.measure_pos μ hne).ne'] using Measure.le_iff'.1 hlo Ω

/-- **Hölder gradients from contained sections and Monge–Ampère bounds.** For an additive Haar
measure `μ` there is a constant `C`, depending only on `E` and `μ`, with the following property.
Let `0 < λ`, let `Ω` be an open set and let `u : E → ℝ` satisfy `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for
the Monge–Ampère measure of `u` extended by `⊤` off `Ω` (which forces `Ω` to be convex and `u` to
be convex on it), let `U ⊆ Ω` be open, and let `H > 0` be a height such that every section of `u`
of height `H` centred at a point of `U`, with any slope supporting `u` there relative to `Ω`, is
bounded with closure in `Ω`. Then `u` is differentiable at every point of each compact `K ⊆ U`,
and its gradient is `α`-Hölder on `K` for `α = (1 + C Λ / λ)⁻¹ ∈ (0, 1]`, which depends only on
`E`, `μ` and `Λ / λ`. -/
theorem exists_holderOnWith_gradient_of_mongeAmpereMeasure_bounds
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ (lam Lam : ℝ≥0), 0 < lam →
      ∀ (Ω U K : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (H : ℝ),
      IsOpen Ω → IsOpen U → U ⊆ Ω → IsCompact K → K ⊆ U → 0 < H →
      (∀ x ∈ U, ∀ p : E, (∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) →
        Bornology.IsBounded (convexSection Ω u x (innerₗ E p) H) ∧
        closure (convexSection Ω u x (innerₗ E p) H) ⊆ Ω) →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤
        mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict Ω →
      (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
        ∃ A : ℝ≥0, HolderOnWith A (1 + C * Lam / lam)⁻¹ (gradient u) K := by
  obtain ⟨C, heng⟩ := exists_convexSection_subset_convexSection μ (E := E)
  refine ⟨C, fun lam Lam hlam Ω U K _ u H hΩ hU hUΩ hK hKU hH hsections hlo hhi => ?_⟩
  set θ : ℝ≥0 := 1 + C * Lam / lam
  have hθ : 1 ≤ θ := le_add_of_nonneg_right zero_le
  have hu := convexOn_of_smul_restrict_le_mongeAmpereMeasure_ite μ hΩ hlam hlo
  obtain ⟨ρ, hρ, hρU, L, hL⟩ := exists_cthickening_subset_and_norm_le hΩ hU hUΩ hK hKU hu
  -- The radius `r` keeps the tangent errors below `H / 2` and the balls inside `U`.
  set r := min ρ (H / (8 * (|L| + 1)))
  have hr : 0 < r := lt_min hρ (by positivity)
  have hrK (x : E) (hx : x ∈ K) : closedBall x r ⊆ cthickening ρ K :=
    (closedBall_subset_cthickening hx r).trans (cthickening_mono (min_le_left _ _) K)
  have hrU (x : E) (hx : x ∈ K) : closedBall x r ⊆ U := (hrK x hx).trans hρU
  have hrH : 8 * (|L| + 1) * r ≤ H := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine exists_holderOnWith_gradient_of_soft_comparison hr (fun x hx => (hrU x hx).trans hUΩ)
    (fun x hx z hz => hu.exists_forall_add_inner_le hΩ (hUΩ (hrU x hx hz)))
    (fun x hx z hz => hL z (hrK x hx hz)) (zero_lt_one.trans_le hθ)
    fun x hx p hp z hz q hq => ?_
  -- Engulfing at the centre `z`, with slope `q`, compares the two tangent errors.
  have hxΩ := hUΩ (hKU hx)
  have hzU := hrU x hx hz
  have hzx : ‖z - x‖ ≤ r := mem_closedBall_iff_norm.1 hz
  have hgap : u x - u z - innerₗ E q (x - z) ≤ 2 * |L| * ‖z - x‖ := by
    have h1 := hp z (hUΩ hzU)
    have h2 := real_inner_le_norm (x - z) p
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm q (x - z))
    have hpL := (hL x (mem_cthickening_of_dist_le x x _ K hx (by simp [hρ.le])) p hp).trans
      (le_abs_self L)
    have hqL := (hL z (hrK x hx hz) q hq).trans (le_abs_self L)
    rw [show z - x = -(x - z) by abel, inner_neg_left] at h1
    rw [norm_sub_rev] at h2 h3
    rw [innerₗ_apply_apply]
    nlinarith [norm_nonneg (z - x)]
  have hreverse := reverse_gap_le_of_convexSection (Ω := Ω) (u := u) (x := z) (y := x)
    (ℓ := innerₗ E q) (m := innerₗ E p) (θ := θ) (H := H) (hUΩ hzU) (by exact_mod_cast hθ)
    (by have := hq x hxΩ; rw [innerₗ_apply_apply, real_inner_comm]; linarith)
    (by nlinarith [abs_nonneg L]) (fun h hh hH' => ?_)
  · rwa [innerₗ_apply_apply, innerₗ_apply_apply, ← real_inner_comm p, ← real_inner_comm q]
      at hreverse
  · have hloc := isBounded_convexSection_and_closure_subset_of_le hH' (hsections z hzU q hq)
    have hxS : x ∈ convexSection Ω u z (innerₗ E q) h :=
      mem_convexSection_iff.2 ⟨hxΩ, by linarith only [hh]⟩
    have hi := heng Ω u z (innerₗ E q) h lam Lam hΩ hu (add_innerₗ_sub_le hq) hloc.1 hloc.2 hlam
      hlo hhi x hxS (innerₗ E p) (add_innerₗ_sub_le hp)
    rwa [show ((θ : ℝ≥0) : ℝ) = 1 + C * Lam / lam by simp [θ]]

end TauCeti
