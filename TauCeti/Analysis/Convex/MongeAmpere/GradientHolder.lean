/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
public import TauCeti.Analysis.Convex.TangentGrowth
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder gradients from contained sections and Monge–Ampère bounds

Let `Ω` be an open set and `u : E → ℝ` satisfy two-sided Aleksandrov Monge–Ampère bounds
`λ μ ≤ MA_u ≤ Λ μ`, `0 < λ` (which forces `Ω` to be convex and `u` to be convex on it), and let
`H > 0` be a common height of sections, centred at points of an open `U ⊆ Ω` with a supporting
slope chosen at each centre, that are bounded with closure inside `Ω`. Then `u` is differentiable
on every compact `K ⊆ U`, and its gradient is Hölder there with exponent `(1 + C Λ / λ)⁻¹`. The
engulfing constant `C` depends only on the space and the Haar measure. Neither differentiability
of `u` nor a Lipschitz bound outside `Ω` is assumed: the supporting slopes near `K` are bounded
because `u` is bounded on a compact neighbourhood of `K`.
Engulfing gives a comparison of tangent errors using the chosen slopes. The tangent-growth
estimate yields differentiability and the `HolderOnWith` conclusion.

This is a conditional section estimate in Caffarelli's interior regularity argument.

If `λ μ ≤ MA_u ≤ Λ μ` on an open set `X` and `u` is strictly convex on a ball about `x₀ ∈ X`, a
plane supporting `u` on that ball at `x₀` touches `u` there only at `x₀`. So sections of a small
common height centred near `x₀` lie inside a ball contained in `X`
(`Measure.exists_ball_forall_isBounded_convexSection_of_strictConvexOn`), where the conditional
estimate gives differentiability and `α`-Hölder regularity of `∇ u` with the same exponent
`(1 + C Λ / λ)⁻¹`. Gluing these local bounds over finite covers
(`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`) yields **Caffarelli's interior
`C^{1,α}` regularity** for strictly convex solutions. Two strict convexity theorems of
`TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity` make it unconditional:

* for a global solution `u : E → ℝ` with `MA_u ≤ Λ μ` on `E` and `λ μ ≤ MA_u` on an open set `X`
  (`0 < λ`, forcing `u` to be convex on `E`), every plane supporting `u` at a point of `X` touches
  it only there (`TauCeti.eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure`);
* for a solution on an open set `Ω`, continuous on the closure of `Ω` and equal to an affine
  function on its frontier, `u` is strictly convex on `Ω`
  (`MeasureTheory.Measure.strictConvexOn_of_smul_le_mongeAmpereMeasure_of_eqOn_frontier`).

## Main statements

* `Measure.exists_ball_forall_isBounded_convexSection_of_strictConvexOn` and
  `Measure.exists_mem_nhds_strictConvexOn_of_smul_restrict_le_mongeAmpereMeasure`
  — the localization to bounded sections and to a neighbourhood of strict convexity;
* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_mongeAmpereMeasure_bounds`
  — the conditional section estimate;
* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_strictConvexOn`
  — **Caffarelli's interior `C^{1,α}` regularity** for strictly convex solutions, with exponent
  `(1 + C Λ / λ)⁻¹` depending only on `E`, `μ` and `Λ / λ`;
* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_smul_restrict_le_mongeAmpereMeasure`
  — the same for global solutions;
* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_eqOn_frontier`
  — the same for solutions of the Dirichlet problem with affine boundary values.

## Formalization provenance

The global `C^{1,α}` argument adapts G. Chazareix's SexionDasso/VarOpt formalization in
`VarOpt/Regularity/BrenierRegularity.lean` at revision `842ae3b`.

## References

* L. A. Caffarelli, *Some regularity properties of solutions of Monge Ampère equation*, Comm. Pure
  Appl. Math. 44 (1991), 965–969.
* L. A. Caffarelli, *The regularity of mappings with a convex potential*, J. Amer. Math. Soc. 5
  (1992), 99–104.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  Theorem 2.14 (arXiv p. 15).
* R. J. Berman and B. Berndtsson, *Real Monge–Ampère equations and Kähler–Ricci solitons on toric
  log Fano varieties*, Ann. Fac. Sci. Toulouse Math. (6) 22 (2013), 649–711 (arXiv:1207.6128),
  Theorem 2.24.

The engulfing theorem and its sources are in `TauCeti.Analysis.Convex.MongeAmpere.Engulfing`; the
analytic tangent-growth argument and its sources are in `TauCeti.Analysis.Convex.TangentGrowth`;
strict convexity is in `TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity`.
-/

public section

open MeasureTheory Measure Set Metric
open scoped Gradient NNReal ENNReal RealInnerProductSpace Topology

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

omit [FiniteDimensional ℝ E] in
/-- A slope `p` supporting `u` relative to `Ω` at `x` gives a linear functional supporting it. -/
private lemma add_innerₗ_sub_le {Ω : Set E} {u : E → ℝ} {x p : E}
    (hp : ∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) : ∀ y ∈ Ω, u x + (innerₗ E p y - innerₗ E p x) ≤ u y :=
  fun y hy => by
    rw [← map_sub, innerₗ_apply_apply, real_inner_comm]
    exact hp y hy

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Hölder gradients from contained sections and Monge–Ampère bounds.** For an additive Haar
measure `μ` there is a constant `C`, depending only on `E` and `μ`, with the following property.
Let `0 < λ`, let `Ω` be an open set and let `u : E → ℝ` satisfy `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for
the Monge–Ampère measure of `u` extended by `⊤` off `Ω` (which forces `Ω` to be convex and `u` to
be convex on it), and let `U ⊆ Ω` be open. Suppose there is a height `H > 0` such that for every
centre in `U`, some slope supporting `u` relative to `Ω` gives a section of height `H` that is
bounded with closure in `Ω`. Then `u` is differentiable at every point of each compact `K ⊆ U`,
and its gradient is `α`-Hölder on `K` for `α = (1 + C Λ / λ)⁻¹ ∈ (0, 1]`, which depends only on
`E`, `μ` and `Λ / λ`. -/
theorem exists_differentiableAt_and_holderOnWith_gradient_of_mongeAmpereMeasure_bounds
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ (lam Lam : ℝ≥0), 0 < lam →
      ∀ (Ω U K : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (H : ℝ),
      IsOpen Ω → IsOpen U → U ⊆ Ω → IsCompact K → K ⊆ U → 0 < H →
      (∀ x ∈ U, ∃ p : E, (∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y) ∧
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
  have hu : ConvexOn ℝ Ω u :=
    μ.convexOn_of_smul_restrict_le_mongeAmpereMeasure_ite hΩ (ENNReal.coe_pos.2 hlam) hlo
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨L, hL⟩ := hu.exists_norm_le_of_forall_add_inner_le hK.cthickening
    (by simpa only [hΩ.interior_eq] using hρU.trans hUΩ)
  -- The radius `r` keeps the tangent errors below `H / 2` and the balls inside `U`.
  set r := min ρ (H / (8 * (|L| + 1)))
  have hr : 0 < r := lt_min hρ (by positivity)
  have hrK (x : E) (hx : x ∈ K) : closedBall x r ⊆ cthickening ρ K :=
    (closedBall_subset_cthickening hx r).trans (cthickening_mono (min_le_left _ _) K)
  have hrU (x : E) (hx : x ∈ K) : closedBall x r ⊆ U := (hrK x hx).trans hρU
  have hrH : 8 * (|L| + 1) * r ≤ H := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine differentiableAt_and_exists_holderOnWith_gradient_of_soft_comparison
    (L := L) hr (zero_lt_one.trans_le hθ) fun x hx => ?_
  have hxΩ := hUΩ (hKU hx)
  obtain ⟨p, hp, -, -⟩ := hsections x (hKU hx)
  have hpL := hL x (hrK x hx (mem_closedBall_self hr.le)) p hp
  refine ⟨p, fun y hy => hp y (hUΩ (hrU x hx hy)), hpL, fun z hz => ?_⟩
  have hzU := hrU x hx hz
  obtain ⟨q, hq, hqb, hqc⟩ := hsections z hzU
  have hqL := hL z (hrK x hx hz) q hq
  refine ⟨q, fun y hy => hq y (hUΩ (hrU x hx hy)), hqL, ?_⟩
  -- Engulfing at the centre z, with its chosen slope q, compares the two tangent errors.
  have hgap : u x - u z - innerₗ E q (x - z) ≤ 2 * |L| * ‖z - x‖ := by
    simpa only [innerₗ_apply_apply, real_inner_comm q (x - z), norm_sub_rev x z] using
      sub_sub_inner_le_two_mul_norm_of_support (hqL.trans (le_abs_self L))
        (hpL.trans (le_abs_self L)) (hp z (hUΩ hzU))
  have hq' := add_innerₗ_sub_le hq
  have hreverse := reverse_gap_le_of_convexSection (Ω := Ω) (u := u) (x := z) (y := x)
    (ℓ := innerₗ E q) (m := innerₗ E p) (θ := θ) (H := H) (hUΩ hzU) (by exact_mod_cast hθ)
    (by rw [map_sub]; linarith only [hq' x hxΩ])
    (by nlinarith [abs_nonneg L, mem_closedBall_iff_norm.1 hz]) (fun h hh hH' => ?_)
  · simpa only [innerₗ_apply_apply, real_inner_comm] using hreverse
  · have hloc := isBounded_convexSection_and_closure_subset_of_le hH' ⟨hqb, hqc⟩
    have hxS : x ∈ convexSection Ω u z (innerₗ E q) h :=
      mem_convexSection_iff.2 ⟨hxΩ, by linarith only [hh]⟩
    have hi := heng Ω u z (innerₗ E q) h lam Lam hΩ hu hq' hloc.1 hloc.2 hlam
      hlo hhi x hxS (innerₗ E p) (add_innerₗ_sub_le hp)
    simpa only [θ, NNReal.coe_add, NNReal.coe_one, NNReal.coe_div, NNReal.coe_mul] using hi

/-- **Localization near a point of strict convexity.** Let `u` be strictly convex on a neighbourhood
of a point `x₀` of the open set `X`, and let `λ μ ≤ MA_u` on `X` and `MA_u ≤ Λ μ` on `X`, with
`0 < λ`, for the Monge–Ampère measure of `u` extended by `⊤` off a set `Ω`. Then there are
concentric balls `B(x₀, r) ⊆ B(x₀, δ) ⊆ X` and a height `H > 0` such that `u` is convex on
`B(x₀, δ)`, every section of `u` relative to `B(x₀, δ)` with height `H`, centre in `B(x₀, r)` and a
supporting slope is bounded with closure inside `B(x₀, δ)`, and the bounds `λ μ ≤ MA ≤ Λ μ` hold on
`B(x₀, δ)` for the Monge–Ampère measure of `u` extended by `⊤` off `B(x₀, δ)`. -/
theorem exists_ball_forall_isBounded_convexSection_of_strictConvexOn (μ : Measure E)
    [μ.IsAddHaarMeasure] {Ω X U : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {x₀ : E}
    {lam Lam : ℝ≥0} (hlam : 0 < lam) (hX : IsOpen X) (hx₀ : x₀ ∈ X) (hU : U ∈ 𝓝 x₀)
    (hUsc : StrictConvexOn ℝ U u)
    (hlo : (lam : ℝ≥0∞) • μ.restrict X ≤
      mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : (mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤)).restrict X ≤
      (Lam : ℝ≥0∞) • μ) :
    ∃ δ r H : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < H ∧ ball x₀ δ ⊆ X ∧ ConvexOn ℝ (ball x₀ δ) u ∧
      (∀ x ∈ ball x₀ r, ∀ n : E →ₗ[ℝ] ℝ, (∀ y ∈ ball x₀ δ, u x + (n y - n x) ≤ u y) →
        Bornology.IsBounded (convexSection (ball x₀ δ) u x n H) ∧
          closure (convexSection (ball x₀ δ) u x n H) ⊆ ball x₀ δ) ∧
      ∀ [DecidablePred (· ∈ ball x₀ δ)],
        (lam : ℝ≥0∞) • μ.restrict (ball x₀ δ) ≤
          mongeAmpereMeasure μ (fun y ↦ if y ∈ ball x₀ δ then (u y : EReal) else ⊤) ∧
        mongeAmpereMeasure μ (fun y ↦ if y ∈ ball x₀ δ then (u y : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict (ball x₀ δ) := by
  have hlam' : (0 : ℝ≥0∞) < lam := ENNReal.coe_pos.2 hlam
  obtain ⟨δ, hδ, hδXU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hX.mem_nhds hx₀) hU)
  have hδX : ball x₀ δ ⊆ X := hδXU.trans inter_subset_left
  have hB := hUsc.subset (hδXU.trans inter_subset_right) (convex_ball x₀ δ)
  have hball : closedBall x₀ (δ / 2) ⊆ ball x₀ δ := closedBall_subset_ball (half_lt_self hδ)
  obtain ⟨δ₁, hδ₁, H, hH, hsec⟩ := hB.convexOn.exists_forall_mem_ball_of_lt_add_inner isOpen_ball
    (half_pos hδ) hball fun p hp y hy => by
      simpa only [innerₗ_apply_apply, real_inner_comm] using
        hB.add_lt_of_forall_add_le (ℓ := innerₗ E p) (mem_ball_self hδ)
          (by simpa only [innerₗ_apply_apply, real_inner_comm] using hp)
          (hball (sphere_subset_closedBall hy)) (ne_of_mem_sphere hy (half_pos hδ).ne')
  refine ⟨δ, min δ₁ (δ / 2), H, lt_min hδ₁ (half_pos hδ),
    (min_le_right _ _).trans (half_le_self hδ.le), hH, hδX, hB.convexOn, fun x hx n hn => ?_, ?_⟩
  · -- The slope `n` is the inner product with a vector `p`.
    set p := (InnerProductSpace.toDual ℝ E).symm n.toContinuousLinearMap
    have hp (y z : E) : inner ℝ (y - z) p = n y - n z := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub]
      rfl
    have hS : convexSection (ball x₀ δ) u x n H ⊆ ball x₀ (δ / 2) := fun y hy =>
      hsec x (ball_subset_ball (min_le_left _ _) hx) p (fun z hz => by rw [hp]; exact hn z hz) y
        (convexSection_subset hy) (by
          rw [hp, ← map_sub]
          exact (mem_convexSection_iff.1 hy).2)
    exact ⟨isBounded_ball.subset hS,
      (closure_mono hS).trans (closure_ball_subset_closedBall.trans hball)⟩
  · intro _
    have hΩMA : mongeAmpereMeasure μ (fun y => if y ∈ ball x₀ δ then (u y : EReal) else ⊤) =
        (mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)).restrict
          (ball x₀ δ) :=
      mongeAmpereMeasure_ite_eq_restrict μ isOpen_ball (convex_ball x₀ δ)
        (hδX.trans (μ.subset_of_smul_restrict_le_mongeAmpereMeasure_ite hX hlam' hlo))
        (μ.convexOn_of_mongeAmpereMeasure_ne_zero
          (μ.mongeAmpereMeasure_ne_zero_of_smul_restrict_le hlam' (hX.measure_pos μ ⟨x₀, hx₀⟩) hlo))
    constructor <;>
      rw [hΩMA, ← Measure.restrict_restrict_of_subset hδX, ← Measure.restrict_smul]
    exacts [Measure.restrict_mono_measure hlo _, Measure.restrict_mono_measure hhi _]

/-- **Global solutions are strictly convex near every point where the equation is nondegenerate.**
Let `u : E → ℝ` satisfy `λ μ ≤ MA_u` on an open set `X` and `MA_u ≤ Λ μ` on `E`, with `0 < λ`. Then
every point of `X` has a neighbourhood on which `u` is strictly convex. -/
theorem exists_mem_nhds_strictConvexOn_of_smul_restrict_le_mongeAmpereMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] {X : Set E} {u : E → ℝ} {lam Lam : ℝ≥0} (hlam : 0 < lam) (hX : IsOpen X)
    (hlo : (lam : ℝ≥0∞) • μ.restrict X ≤ mongeAmpereMeasure μ (fun y ↦ (u y : EReal)))
    (hhi : mongeAmpereMeasure μ (fun y ↦ (u y : EReal)) ≤ (Lam : ℝ≥0∞) • μ) {x₀ : E}
    (hx₀ : x₀ ∈ X) : ∃ U ∈ 𝓝 x₀, StrictConvexOn ℝ U u := by
  classical
  have hfu : (fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤) =
      fun y => (u y : EReal) := funext fun y => ite_eq_left (mem_univ y)
  have hu : ConvexOn ℝ univ u := μ.convexOn_of_mongeAmpereMeasure_ne_zero
    (μ.mongeAmpereMeasure_ne_zero_of_smul_restrict_le (ENNReal.coe_pos.2 hlam)
      (hX.measure_pos μ ⟨x₀, hx₀⟩) (hfu ▸ hlo))
  -- Planes supporting `u` at a point of `X` touch it only there.
  obtain ⟨δ, hδ, hδX⟩ := Metric.isOpen_iff.1 hX x₀ hx₀
  exact ⟨ball x₀ δ, ball_mem_nhds x₀ hδ, hu.strictConvexOn_of_forall_add_inner_le_eq isOpen_univ
    (convex_ball x₀ δ) (subset_univ _) fun x hx p hp y _ h =>
      eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure μ hX hlam hlo hhi (hδX hx)
        (fun z => hp z (mem_univ z)) h⟩

/-- **Caffarelli's interior `C^{1,α}` regularity for strictly convex solutions** (Caffarelli 1991;
De Philippis–Figalli, Theorem 2.14). For an additive Haar measure `μ` there is a constant `C`,
depending only on `E` and `μ`, with the following property. Let `0 < λ`, let `X` be open, and let
`u : E → ℝ` satisfy `λ μ ≤ MA_u ≤ Λ μ` on `X` for the Monge–Ampère measure of `u` extended by `⊤`
off some set `Ω` (which forces `X ⊆ Ω`, and `Ω` to be convex and `u` to be convex on it if `X` is
nonempty). If `u` is strictly convex near every point of `X`, then `u` is differentiable at every
point of `X`, and its gradient is `α`-Hölder on every compact `K ⊆ X` for the exponent
`α = (1 + C Λ / λ)⁻¹ ∈ (0, 1]`, which depends only on `E`, `μ` and `Λ / λ`. -/
theorem exists_differentiableAt_and_holderOnWith_gradient_of_strictConvexOn
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ (lam Lam : ℝ≥0), 0 < lam →
      ∀ (Ω X : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ), IsOpen X →
      (∀ x ∈ X, ∃ U ∈ 𝓝 x, StrictConvexOn ℝ U u) →
      (lam : ℝ≥0∞) • μ.restrict X ≤
        mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) →
      (mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤)).restrict X ≤
        (Lam : ℝ≥0∞) • μ →
      (∀ x ∈ X, DifferentiableAt ℝ u x) ∧
        ∀ K, IsCompact K → K ⊆ X →
          ∃ A : ℝ≥0, HolderOnWith A (1 + C * Lam / lam)⁻¹ (gradient u) K := by
  classical
  obtain ⟨C, hloc⟩ :=
    μ.exists_differentiableAt_and_holderOnWith_gradient_of_mongeAmpereMeasure_bounds (E := E)
  refine ⟨C, fun lam Lam hlam Ω X _ u hX hsc hlo hhi => ?_⟩
  -- Near each point of `X`, strict convexity forces small-height sections into a ball inside `X`.
  have key (x₀ : E) (hx₀ : x₀ ∈ X) : ∃ r > 0, (∀ x ∈ closedBall x₀ r, DifferentiableAt ℝ u x) ∧
      ∃ A : ℝ≥0, HolderOnWith A (1 + C * Lam / lam)⁻¹ (gradient u) (closedBall x₀ r) := by
    obtain ⟨U, hU, hUsc⟩ := hsc x₀ hx₀
    obtain ⟨δ, r, H, hr, hrδ, hH, -, hB, hsec, hMA⟩ :=
      μ.exists_ball_forall_isBounded_convexSection_of_strictConvexOn hlam hX hx₀ hU hUsc hlo hhi
    refine ⟨r / 2, half_pos hr, hloc lam Lam hlam (ball x₀ δ) (ball x₀ r) (closedBall x₀ (r / 2))
      u H isOpen_ball isOpen_ball (ball_subset_ball hrδ) (isCompact_closedBall _ _)
      (closedBall_subset_ball (half_lt_self hr)) hH (fun x hx => ?_) hMA.1 hMA.2⟩
    obtain ⟨p, hp⟩ := hB.exists_forall_add_inner_le isOpen_ball (ball_subset_ball hrδ hx)
    exact ⟨p, hp, hsec x hx (innerₗ E p) (add_innerₗ_sub_le hp)⟩
  refine ⟨fun x hx => by obtain ⟨r, hr, hd, -⟩ := key x hx; exact hd x (mem_closedBall_self hr.le),
    fun K hK hKX => hK.exists_holderOnWith_of_forall_mem_nhds_inter subset_rfl fun x hx => by
      obtain ⟨r, hr, -, A, hA⟩ := key x (hKX hx)
      exact ⟨closedBall x r, closedBall_mem_nhds x hr, A, hA.mono inter_subset_left⟩⟩

/-- **Caffarelli's interior `C^{1,α}` regularity for global solutions** (Caffarelli 1992;
De Philippis–Figalli, Theorem 2.14, arXiv p. 15). For an additive Haar measure `μ` there is a
constant `C`, depending only on `E` and `μ`, with the following property. Let `0 < λ`, let `X` be
open, and let `u : E → ℝ` satisfy `MA_u ≤ Λ μ` on `E` and `λ μ ≤ MA_u` on `X`. Then `u` is
differentiable at every point of `X`, and its gradient is `α`-Hölder on every compact `K ⊆ X` for
the exponent `α = (1 + C Λ / λ)⁻¹ ∈ (0, 1]`, which depends only on `E`, `μ` and `Λ / λ`. -/
theorem exists_differentiableAt_and_holderOnWith_gradient_of_smul_restrict_le_mongeAmpereMeasure
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ (lam Lam : ℝ≥0), 0 < lam →
      ∀ (X : Set E) (u : E → ℝ), IsOpen X →
      (lam : ℝ≥0∞) • μ.restrict X ≤ mongeAmpereMeasure μ (fun y ↦ (u y : EReal)) →
      mongeAmpereMeasure μ (fun y ↦ (u y : EReal)) ≤ (Lam : ℝ≥0∞) • μ →
      (∀ x ∈ X, DifferentiableAt ℝ u x) ∧
        ∀ K, IsCompact K → K ⊆ X →
          ∃ A : ℝ≥0, HolderOnWith A (1 + C * Lam / lam)⁻¹ (gradient u) K := by
  classical
  obtain ⟨C, hC⟩ :=
    μ.exists_differentiableAt_and_holderOnWith_gradient_of_strictConvexOn (E := E)
  refine ⟨C, fun lam Lam hlam X u hX hlo hhi => ?_⟩
  have hfu : (fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤) =
      fun y => (u y : EReal) := funext fun y => ite_eq_left (mem_univ y)
  exact hC lam Lam hlam univ X u hX (fun x₀ hx₀ =>
    μ.exists_mem_nhds_strictConvexOn_of_smul_restrict_le_mongeAmpereMeasure hlam hX hlo hhi hx₀)
    (hfu ▸ hlo) (Measure.restrict_le_self.trans (hfu ▸ hhi))

/-- **Caffarelli's interior `C^{1,α}` regularity for the Dirichlet problem** (Berman–Berndtsson,
Theorem 2.24). For an additive Haar measure `μ` there is a constant `C`, depending only on `E` and
`μ`, with the following property. Let `0 < λ`, let `λ μ ≤ MA_u ≤ Λ μ` on an open set `Ω` for the
Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let `u` be continuous on the closure of
`Ω` and equal to an affine function `a` on its frontier, for instance `a = 0`. Then `u` is
differentiable at every point of `Ω`, and its gradient is `α`-Hölder on every compact `K ⊆ Ω` for
the exponent `α = (1 + C Λ / λ)⁻¹ ∈ (0, 1]`, which depends only on `E`, `μ` and `Λ / λ`. The
strict convexity of `u` on `Ω` is
`MeasureTheory.Measure.strictConvexOn_of_smul_le_mongeAmpereMeasure_of_eqOn_frontier`. -/
theorem exists_differentiableAt_and_holderOnWith_gradient_of_eqOn_frontier
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ (lam Lam : ℝ≥0), 0 < lam →
      ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (a : E →ᵃ[ℝ] ℝ), IsOpen Ω →
      ContinuousOn u (closure Ω) → EqOn u a (frontier Ω) →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤
        mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict Ω →
      (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
        ∀ K, IsCompact K → K ⊆ Ω →
          ∃ A : ℝ≥0, HolderOnWith A (1 + C * Lam / lam)⁻¹ (gradient u) K := by
  obtain ⟨C, hC⟩ :=
    μ.exists_differentiableAt_and_holderOnWith_gradient_of_strictConvexOn (E := E)
  refine ⟨C, fun lam Lam hlam Ω _ u a hΩ huc hbd hlo hhi => ?_⟩
  have hsc :=
    μ.strictConvexOn_of_smul_le_mongeAmpereMeasure_of_eqOn_frontier hΩ hlam hlo hhi huc hbd
  exact hC lam Lam hlam Ω Ω u hΩ (fun x hx => ⟨Ω, hΩ.mem_nhds hx, hsc⟩) hlo
    (Measure.restrict_le_self.trans (hhi.trans (smul_le_smul_left _ Measure.restrict_le_self)))

end MeasureTheory.Measure
