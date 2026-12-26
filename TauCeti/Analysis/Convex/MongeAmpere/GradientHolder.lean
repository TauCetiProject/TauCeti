/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
public import TauCeti.Analysis.Convex.TangentGrowth
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity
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
(`MeasureTheory.Measure.exists_ball_forall_isBounded_convexSection_of_strictConvexOn`), where the
conditional estimate gives differentiability and `α`-Hölder regularity of `∇ u` with the same
exponent `(1 + C Λ / λ)⁻¹`. Gluing these local bounds over finite covers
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

* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_mongeAmpereMeasure_bounds`
  — the conditional section estimate;
* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_strictConvexOn`
  — **Caffarelli's interior `C^{1,α}` regularity** for strictly convex solutions, with exponent
  `(1 + C Λ / λ)⁻¹` depending only on `E`, `μ` and `Λ / λ`;
* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_smul_restrict_le_mongeAmpereMeasure`
  — the same for global solutions;
* `Measure.exists_differentiableAt_and_holderOnWith_gradient_of_eqOn_frontier`
  — the same for solutions of the Dirichlet problem with affine boundary values;
* `TauCeti.differentiableOn_of_forall_isBounded_convexSection`
  — differentiability on an open set of centres of compactly contained sections;
* `TauCeti.exists_pos_convexSection_fderiv_subset`
  — small sections with the derivative as slope lie in that open set.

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

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω W : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {H : ℝ} {lam Lam : ℝ≥0} (hΩ : IsOpen Ω)
  (hu : ConvexOn ℝ Ω u) (hWo : IsOpen W) (hWΩ : W ⊆ Ω) (hH : 0 < H)
  (hW : ∀ z ∈ W, ∀ n : E →ₗ[ℝ] ℝ, (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
    Bornology.IsBounded (convexSection Ω u z n H) ∧ closure (convexSection Ω u z n H) ⊆ Ω)
  (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
    mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
  (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
    (Lam : ℝ≥0∞) • μ.restrict Ω)

include hΩ hu hWo hWΩ hH hW hlam hlo hhi

/-- **Differentiability on a set of centres of compactly contained sections.** Let `u` be convex on
an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤`
off `Ω`, where `0 < λ`. Let `W ⊆ Ω` be open and `H > 0`, and suppose that every section of height
`H` centred at a point of `W`, with any supporting slope, is bounded with closure inside `Ω`. Then
`u` is differentiable on `W`. -/
theorem differentiableOn_of_forall_isBounded_convexSection : DifferentiableOn ℝ u W := by
  obtain ⟨C, hC⟩ :=
    μ.exists_differentiableAt_and_holderOnWith_gradient_of_mongeAmpereMeasure_bounds (E := E)
  intro x hx
  refine ((hC lam Lam hlam Ω W {x} u H hΩ hWo hWΩ isCompact_singleton (singleton_subset_iff.2 hx) hH
    (fun z hz => ?_) hlo hhi).1 x rfl).differentiableWithinAt
  obtain ⟨p, hp⟩ := hu.exists_forall_add_inner_le hΩ (hWΩ hz)
  refine ⟨p, hp, hW z hz (innerₗ E p) fun w hw => ?_⟩
  rw [← map_sub, innerₗ_apply_apply, real_inner_comm]
  exact hp w hw

/-- **Small tangent sections.** Let `u` be convex on an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω`
for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, where `0 < λ`. Let `W ⊆ Ω` be open and
`H > 0`, and suppose that every section of height `H` centred at a point of `W`, with any supporting
slope, is bounded with closure inside `Ω`. At every point `y` of `W`, the derivative of `u` is a
supporting slope, and the section `S(y, 2k)` with this slope lies in `W` for some `k > 0` with
`2 k ≤ H`. -/
theorem exists_pos_convexSection_fderiv_subset {y : E} (hy : y ∈ W) :
    (∀ w ∈ Ω, u y + ((fderiv ℝ u y).toLinearMap w - (fderiv ℝ u y).toLinearMap y) ≤ u w) ∧
      ∃ k > 0, 2 * k ≤ H ∧ convexSection Ω u y (fderiv ℝ u y).toLinearMap (2 * k) ⊆ W := by
  have hdy := (differentiableOn_of_forall_isBounded_convexSection hΩ hu hWo hWΩ hH hW hlam hlo
    hhi).differentiableAt (hWo.mem_nhds hy)
  have hm : ∀ w ∈ Ω, u y + ((fderiv ℝ u y).toLinearMap w - (fderiv ℝ u y).toLinearMap y) ≤ u w :=
    fun w hw => by
      rw [← map_sub]
      exact hu.add_le_of_hasFDerivWithinAt (hWΩ hy) hw hdy.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.1 hWo y hy
  have hyb := hW y hy (fderiv ℝ u y).toLinearMap hm
  have h1 := eventually_convexSection_subset_ball_of_mongeAmpereMeasure_bounds hΩ hu (hWΩ hy)
    hm hH hyb.1 hyb.2 hlam hlo hhi hη
  obtain ⟨k, ⟨hk1, hk2⟩, hk0⟩ := (((h1.and (eventually_le_nhds hH)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨hm, k / 2, half_pos hk0, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ two_ne_zero]
  exacts [hk2, hk1.trans hηW]

end TauCeti
