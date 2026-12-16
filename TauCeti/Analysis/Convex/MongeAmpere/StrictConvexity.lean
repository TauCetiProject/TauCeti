/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Analysis.Convex.Straszewicz
import TauCeti.Topology.Frontier

/-!
# Caffarelli's strict convexity theorem

Let `E` be a real inner product space of finite dimension `n` with an additive Haar measure `μ`, and
let `u` be a real function on an open set `Ω` with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` and `0 < λ`, where
`MA_u` is the Aleksandrov Monge–Ampère measure of `u` extended by `⊤` off `Ω`. The lower bound
forces `Ω` to be convex and `u` to be convex on it. Let `ℓ + c` be an affine function below `u` on
`Ω`, with contact set `Γ = {y ∈ Ω | u y = ℓ y + c}`, a convex set. **Caffarelli's theorem** says
that `Γ` has no extreme point unless it is a single point: a nontrivial contact set crosses the
domain. In particular a contact set compactly contained in `Ω` has at most one point, which is the
strict convexity of Aleksandrov solutions of `λ ≤ det D²u ≤ Λ` whose contact sets cannot reach the
boundary.

The proof is Caffarelli's. Let `ξ` be a point of `Γ` exposed near `ξ` by a functional `e`, and
suppose that `Γ` contains a second point. Then `Γ` contains a point `x₂` with
`e x₂ = e ξ - a` for a small depth `a > 0`. Tilting the plane by `ε e` gives the sections

  `S = {y ∈ Ω | u y < u ξ + (ℓ + ε e) (y - ξ) + ε a}`,

whose plane lies above `Γ` exactly where `e > e ξ - a`. Since the points of `Γ` near the sphere of
radius `ρ` about `ξ` lie below depth `a`, for each `η > 0` and `ε` small enough the section `S`
lies in the ball of radius `ρ` about `ξ` and below the hyperplane `e = e ξ + η`. The point `ξ` is
at depth `ε a` in `S`, the function `u` is at most `ε (a + η)` below the plane on `S`, and the
midpoint `m` of `[x₂, ξ]` lies in `S`, while the point `ξ + (2 η / a) (ξ - m)` lies on the
hyperplane `e = e ξ + η`, outside `S`. The estimate along chords of sections
(`TauCeti.exists_add_smul_sub_mem_convexSection`, from the Aleksandrov maximum principle and the
volume estimate for sections) then gives `λ (ε a)ⁿ ≤ C Λ (ε (a + η))ⁿ (2 η / a)`, which fails for
small `η`.

This argument applies to points of `Γ` exposed near themselves. An extreme point `ξ` of `Γ` is a
limit of exposed points of `Γ ∩ closedBall ξ r` by Straszewicz's theorem
(`TauCeti.extremePoints_subset_closure_exposedPoints`), and those inside `ball ξ r` are exposed in
`Γ` near themselves.

## Main statements

* `TauCeti.eq_singleton_of_mem_extremePoints_of_smul_le_mongeAmpereMeasure` — **Caffarelli's
  theorem**: a contact set with an extreme point is that point;
* `TauCeti.subsingleton_of_isBounded_of_smul_le_mongeAmpereMeasure` — **strict convexity**: a
  contact set compactly contained in `Ω` has at most one point;
* `TauCeti.eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure` — **strict convexity of
  global solutions**: if `MA_u ≤ Λ μ` on `E` and `λ μ ≤ MA_u` on an open set `X`, a plane
  supporting `u` at a point of `X` touches it only there; `u` is convex on `E`
  (`TauCeti.convexOn_univ_of_mongeAmpereMeasure_ne_zero`).

## Global solutions

For a convex `u` on `E` with `MA_u ≤ Λ μ` everywhere and `λ μ ≤ MA_u` only on an open set `X`, the
contact set `Γ` of a plane supporting `u` at `x ∈ X` may leave `X`, and its extreme points may lie
outside `X`, where nothing bounds `MA_u` from below. Caffarelli's argument still applies at an
exposed point `ξ` of `Γ`, wherever it lies. The subgradients at the points of a ball about `x` fill
a set of positive measure, whose convex hull contains a ball; this bounds a cap of `Γ`, so `Γ` has
an exposed point (`TauCeti.exposedPoints_nonempty_of_isBounded_inter`). The sections tilted at `ξ`
at the depth of a contact point `x₁` reach a contact point `z ∈ X` near `x`, and the estimate along
chords only needs the lower bound on the homothetic copy of the section about `z` of a fixed ratio,
which lies in a ball about `z` inside `X`. This is the strict convexity of Brenier potentials with
a convex target (Caffarelli 1992), whose Monge–Ampère measure lives on the source.

## References

* L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère equation
  and their strict convexity*, Ann. of Math. 131 (1990), 129–134.
* L. A. Caffarelli, *The regularity of mappings with a convex potential*, J. Amer. Math. Soc. 5
  (1992), 99–104.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, Proposition 2.17, p. 16.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, EMS, 2017, §4.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Metric Module Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- The arithmetic of Caffarelli's argument: for `a, λ > 0` and `C ≥ 0` there is `η > 0` with
`C (ε (a + η))ⁿ (2 η / a) < λ (ε a)ⁿ` for every `ε > 0`. -/
private lemma exists_pos_forall_mul_pow_mul_lt (n : ℕ) {C lam a : ℝ} (hC : 0 ≤ C)
    (hlam : 0 < lam) (ha : 0 < a) :
    ∃ η, 0 < η ∧ ∀ ε, 0 < ε → C * (ε * (a + η)) ^ n * (2 * η / a) < lam * (ε * a) ^ n := by
  set D := 2 ^ (n + 1) * C
  set η := min a (lam * a / (D + 1))
  have hη : 0 < η := lt_min ha (by positivity)
  refine ⟨η, hη, fun ε hε => ?_⟩
  have hηD : D * η < lam * a := by
    have h1 : η * (D + 1) ≤ lam * a := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_pos hlam ha]
  have hpow : (ε * (a + η)) ^ n ≤ 2 ^ n * (ε * a) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [min_le_left a (lam * a / (D + 1))]) n
  calc C * (ε * (a + η)) ^ n * (2 * η / a) ≤ C * (2 ^ n * (ε * a) ^ n) * (2 * η / a) := by
        gcongr
    _ = (ε * a) ^ n * (D * η) / a := by
        simp only [D, pow_succ]
        ring
    _ < (ε * a) ^ n * (lam * a) / a := by gcongr
    _ = lam * (ε * a) ^ n := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {u : E → ℝ} {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The contact set of an affine function below a convex function is convex. -/
private lemma convex_contact (hu : ConvexOn ℝ Ω u) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) :
    Convex ℝ {y ∈ Ω | u y = ℓ y + c} := by
  have h : {y ∈ Ω | u y = ℓ y + c} = {y ∈ Ω | (u - ⇑ℓ) y ≤ c} := by
    ext y
    simp only [mem_ofPred_eq, Pi.sub_apply, and_congr_right_iff]
    exact fun hy => ⟨fun h => by linarith, fun h => by linarith [hℓ y hy]⟩
  rw [h]
  exact (hu.sub (ℓ.concaveOn hu.1)).convex_le c

omit [FiniteDimensional ℝ E] in
/-- Membership in the section of `u` at `ξ` with the tilted slope `ℓ + ε e` and height `ε a`, when
`u ξ = ℓ ξ + c`. -/
private lemma mem_convexSection_add_smul_iff (e : StrongDual ℝ E) {ξ y : E} {ε a : ℝ}
    (hξ : u ξ = ℓ ξ + c) :
    y ∈ convexSection Ω u ξ (ℓ + ε • (e : E →ₗ[ℝ] ℝ)) (ε * a) ↔
      y ∈ Ω ∧ u y - ℓ y - c < ε * (e y - e ξ + a) := by
  simp only [mem_convexSection_iff, LinearMap.add_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, map_sub, smul_eq_mul, hξ]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The part of the contact set in a compact subset of `Ω` is compact. -/
private lemma isCompact_inter_contact (huc : ContinuousOn u Ω) {s : Set E} (hs : IsCompact s)
    (hsΩ : s ⊆ Ω) : IsCompact (s ∩ {y ∈ Ω | u y = ℓ y + c}) := by
  have heq : s ∩ {y ∈ Ω | u y = ℓ y + c} = s ∩ (fun y => u y - ℓ y) ⁻¹' {c} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun hy => ⟨fun h => by linarith [h.2], fun h => ⟨hsΩ hy, by linarith⟩⟩
  rw [heq]
  exact hs.of_isClosed_subset (((huc.mono hsΩ).sub
    ℓ.continuous_of_finiteDimensional.continuousOn).preimage_isClosed_of_isClosed hs.isClosed
    isClosed_singleton) inter_subset_left

/-- The points of the contact set on the sphere of radius `ρ` about a point `ξ` exposed by `e`
near `ξ` lie uniformly below `ξ` in the direction `e`. -/
private lemma exists_pos_forall_mem_sphere (huc : ContinuousOn u Ω) {ξ : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hρΩ : closedBall ξ ρ ⊆ Ω) (e : StrongDual ℝ E)
    (he : ∀ y ∈ closedBall ξ ρ, u y = ℓ y + c → y ≠ ξ → e y < e ξ) :
    ∃ b > 0, ∀ y ∈ sphere ξ ρ, u y = ℓ y + c → e y + b ≤ e ξ := by
  obtain ⟨b, hb, hbK⟩ := (isCompact_inter_contact huc (isCompact_sphere ξ ρ)
    (sphere_subset_closedBall.trans hρΩ)).exists_forall_le' (f := fun y => e ξ - e y)
    (by fun_prop) (a := 0) fun y hy => sub_pos.2 <|
      he y (sphere_subset_closedBall hy.1) hy.2.2 (by rintro rfl; simp [hρ.ne] at hy)
  exact ⟨b, hb, fun y hy hyc => by
    linarith [hbK y ⟨hy, hρΩ (sphere_subset_closedBall hy), hyc⟩]⟩

omit [FiniteDimensional ℝ E] in
/-- A convex set containing `ξ` and a second point has a point other than `ξ` in every closed ball
about `ξ` of positive radius. -/
private lemma exists_mem_closedBall_ne {Γ : Set E} (hΓ : Convex ℝ Γ) {ξ x : E} (hξ : ξ ∈ Γ)
    (hx : x ∈ Γ) (hxξ : x ≠ ξ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ y ∈ closedBall ξ ρ, y ∈ Γ ∧ y ≠ ξ := by
  have hn : 0 < ‖x - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hxξ)
  set s := min 1 (ρ / ‖x - ξ‖)
  have hs : 0 < s := lt_min one_pos (div_pos hρ hn)
  refine ⟨ξ + s • (x - ξ), ?_, hΓ.add_smul_sub_mem hξ hx ⟨hs.le, min_le_left _ _⟩, ?_⟩
  · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact (le_div_iff₀ hn).1 (min_le_right _ _)
  · simpa [hs.ne', sub_eq_zero] using hxξ

/-- **Sections localized near an exposed contact point.** Let `ξ` be a contact point exposed by `e`
in `Γ ∩ closedBall ξ ρ`, and let the contact points on the sphere of radius `ρ` about `ξ` lie below
depth `a`. Then for every `η > 0` and small `ε > 0` the section at `ξ` with slope `ℓ + ε e` and
height `ε a` lies in `ball ξ ρ` and below the hyperplane `e = e ξ + η`. -/
private lemma exists_convexSection_subset (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u Ω)
    (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) {ξ : E} (hξ : u ξ = ℓ ξ + c) {ρ a η : ℝ} (hρ : 0 < ρ)
    (hρΩ : closedBall ξ ρ ⊆ Ω) (e : StrongDual ℝ E)
    (he : ∀ y ∈ closedBall ξ ρ, u y = ℓ y + c → y ≠ ξ → e y < e ξ)
    (hsph : ∀ y ∈ sphere ξ ρ, u y = ℓ y + c → e y + a < e ξ) (ha : 0 < a) (hη : 0 < η) :
    ∃ ε > 0, convexSection Ω u ξ (ℓ + ε • (e : E →ₗ[ℝ] ℝ)) (ε * a) ⊆
      ball ξ ρ ∩ {y | e y < e ξ + η} := by
  set N := ball ξ ρ ∩ {y | e y < e ξ + η}
  have hNo : IsOpen N := isOpen_ball.inter (isOpen_lt e.continuous continuous_const)
  have hξN : ξ ∈ N := ⟨mem_ball_self hρ, by simp only [mem_ofPred_eq]; linarith⟩
  have hv0 (y : E) (hy : y ∈ Ω) : 0 ≤ u y - ℓ y - c := by linarith [hℓ y hy]
  -- `u - ℓ - c` is bounded below by `m > 0` on `closedBall ξ ρ ∩ {e ≥ e ξ - a} \ N`.
  set K := closedBall ξ ρ ∩ {y | e ξ - a ≤ e y} ∩ Nᶜ
  have hK : IsCompact K := ((isCompact_closedBall ξ ρ).inter_right
    (isClosed_le continuous_const e.continuous)).inter_right hNo.isClosed_compl
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := 0) (f := fun y => u y - ℓ y - c)
    (((huc.mono fun y (hy : y ∈ K) => hρΩ hy.1.1).sub
      ℓ.continuous_of_finiteDimensional.continuousOn).sub continuousOn_const)
    fun y ⟨⟨hyb, hya⟩, hyN⟩ => (hv0 y (hρΩ hyb)).lt_of_ne fun h => by
      have hyc : u y = ℓ y + c := by linarith
      rcases (mem_closedBall.1 hyb).lt_or_eq with hlt | heq
      · exact hyN ⟨mem_ball.2 hlt, show e y < e ξ + η by
          linarith [he y hyb hyc fun h' => hyN (h' ▸ hξN)]⟩
      · linarith [hsph y (mem_sphere.2 heq) hyc, show e ξ - a ≤ e y from hya]
  set ε := m / (2 * (‖e‖ * ρ + a))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun x hx => by_contra fun hxN => ?_⟩
  -- The segment `[ξ, x]` lies in the section and crosses the frontier of `N` at a point `y`.
  have hξS : ξ ∈ convexSection Ω u ξ (ℓ + ε • (e : E →ₗ[ℝ] ℝ)) (ε * a) :=
    (mem_convexSection_add_smul_iff e hξ).2 ⟨hρΩ (mem_closedBall_self hρ.le), by
      rw [hξ]; simpa using mul_pos hε ha⟩
  obtain ⟨y, hyseg, hyfr⟩ := (convex_segment ξ x).isPreconnected.inter_frontier_nonempty
    ⟨ξ, left_mem_segment ℝ ξ x, hξN⟩ ⟨x, right_mem_segment ℝ ξ x, hxN⟩
  have hyS := (mem_convexSection_add_smul_iff e hξ).1
    ((convex_convexSection hu).segment_subset hξS hx hyseg)
  have hyb : y ∈ closedBall ξ ρ :=
    closure_ball_subset_closedBall (closure_mono inter_subset_left (frontier_subset_closure hyfr))
  have hyN : y ∉ N := ((hNo.frontier_eq ▸ hyfr) : y ∈ closure N \ N).2
  -- But `u - ℓ - c > ε (e (· - ξ) + a)` on `closedBall ξ ρ \ N`.
  by_cases hya : e ξ - a ≤ e y
  · have h1 := hmK y ⟨⟨hyb, hya⟩, hyN⟩
    have h2 : e y - e ξ ≤ ‖e‖ * ρ := by
      rw [← map_sub]
      exact (Real.le_norm_self _).trans ((e.le_opNorm (y - ξ)).trans
        (by gcongr; exact mem_closedBall_iff_norm.1 hyb))
    have h3 : ε * (e y - e ξ + a) ≤ ε * (‖e‖ * ρ + a) := by gcongr
    have h4 : ε * (‖e‖ * ρ + a) = m / 2 := by simp only [ε]; field_simp
    linarith [hyS.2]
  · nlinarith [hyS.2, hv0 y hyS.1]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [DecidablePred (· ∈ Ω)]

/-- A positive lower bound on the Monge–Ampère measure on an open set `Ω` forces convexity on `Ω`:
otherwise the measure vanishes, and so does the open set `Ω`. -/
private lemma convexOn_of_smul_le_mongeAmpereMeasure (hΩ : IsOpen Ω) {lam : ℝ≥0}
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤)) :
    ConvexOn ℝ Ω u := by
  by_contra h
  rw [mongeAmpereMeasure_eq_zero_of_not_convex μ (mt convexOn_iff_convex_epigraph_ite.2 h)] at hlo
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact h ⟨convex_empty, fun x hx => hx.elim⟩
  simpa [hlam.ne', (hΩ.measure_pos μ hne).ne'] using Measure.le_iff'.1 hlo Ω

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The homothetic copy, about a point `z` of a set `S ⊆ ball ξ ρ`, of ratio `min 1 (δ / (4 ρ))`
lies in `ball z δ`. -/
private lemma image_homothety_subset_ball {S : Set E} {ξ z : E} {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hS : S ⊆ ball ξ ρ) (hz : z ∈ S) :
    AffineMap.homothety z (min 1 (δ / (4 * ρ))) '' S ⊆ ball z δ := by
  rintro _ ⟨y, hy, rfl⟩
  have hτ : 0 ≤ min 1 (δ / (4 * ρ)) := by positivity
  rw [mem_ball_iff_norm, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
    norm_smul, Real.norm_of_nonneg hτ]
  have hyz : ‖y - z‖ < 2 * ρ := by
    rw [show y - z = (y - ξ) + (ξ - z) by abel]
    linarith [norm_add_le (y - ξ) (ξ - z), mem_ball_iff_norm.1 (hS hy),
      mem_ball_iff_norm'.1 (hS hz)]
  calc min 1 (δ / (4 * ρ)) * ‖y - z‖ ≤ δ / (4 * ρ) * (2 * ρ) :=
        mul_le_mul (min_le_right _ _) hyz.le (norm_nonneg _) (by positivity)
    _ < δ := by
      rw [show δ / (4 * ρ) * (2 * ρ) = δ / 2 by field_simp; ring]
      exact half_lt_self hδ

/-- **Caffarelli's contradiction.** Let `ξ` and `x₂` be contact points with `e x₂ = e ξ - a` for
some `a > 0`, and suppose that for every `η > 0` the sections at `ξ` with the tilted slopes
`ℓ + ε e`, `ε` small, and heights `ε a` lie in a closed ball `closedBall ξ ρ ⊆ Ω` and below the
hyperplane `e = e ξ + η`. Let `z` be a contact point above the depth `a`, with a ball
`ball z δ ⊆ X`. Then the Monge–Ampère measure cannot be bounded above by `Λ μ` on `Ω` and below by
`λ μ` on `X`: the estimate along chords of sections, with the lower bound on the homothetic copy of
the section about `z` of ratio `τ ≤ δ / (4 ρ)`, fails at `ξ` along the chord through the midpoint of
`[x₂, ξ]`. With `X = Ω` and `z = ξ` this is the local form of the argument. -/
private lemma false_of_forall_convexSection_subset {X : Set E} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {lam Lam : ℝ≥0} (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict X ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) {ξ x₂ z : E} (hξ : ξ ∈ Ω)
    (hξc : u ξ = ℓ ξ + c) (hx₂ : x₂ ∈ Ω) (hx₂c : u x₂ = ℓ x₂ + c) (hz : z ∈ Ω)
    (hzc : u z = ℓ z + c) (e : StrongDual ℝ E) {a ρ δ : ℝ} (ha : 0 < a) (hx₂e : e x₂ + a = e ξ)
    (hze : e ξ < e z + a) (hδ : 0 < δ) (hzX : ball z δ ⊆ X) (hρ : 0 < ρ)
    (hρΩ : closedBall ξ ρ ⊆ Ω)
    (hsec : ∀ η > 0, ∃ ε > 0, convexSection Ω u ξ (ℓ + ε • (e : E →ₗ[ℝ] ℝ)) (ε * a) ⊆
      ball ξ ρ ∩ {y | e y < e ξ + η}) : False := by
  obtain ⟨C, hC⟩ := exists_add_smul_sub_mem_convexSection μ (E := E)
  -- The ratio `τ` keeps the homothetic copy about `z` of a section inside `ball z δ`.
  set τ : ℝ≥0 := ⟨min 1 (δ / (4 * ρ)), by positivity⟩
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  obtain ⟨η, hη, hlt⟩ := exists_pos_forall_mul_pow_mul_lt (finrank ℝ E)
    (by positivity : (0 : ℝ) ≤ C * Lam)
    (by positivity : (0 : ℝ) < lam * (τ : ℝ) ^ (2 * finrank ℝ E)) ha
  obtain ⟨ε, hε, hS⟩ := hsec η hη
  set S := convexSection Ω u ξ (ℓ + ε • (e : E →ₗ[ℝ] ℝ)) (ε * a)
  have hmem (y : E) : y ∈ S ↔ y ∈ Ω ∧ u y - ℓ y - c < ε * (e y - e ξ + a) :=
    mem_convexSection_add_smul_iff e hξc
  -- The midpoint `m` of `[ξ, x₂]` is a contact point in `S`, and so are `ξ` and `z`.
  set m := ξ + (1 / 2 : ℝ) • (x₂ - ξ)
  have hmΓ : m ∈ {y ∈ Ω | u y = ℓ y + c} := (convex_contact hu hℓ).add_smul_sub_mem ⟨hξ, hξc⟩
    ⟨hx₂, hx₂c⟩ ⟨by norm_num, by norm_num⟩
  have hem : e m = e ξ - a / 2 := by
    simp only [m, map_add, map_smul, map_sub, smul_eq_mul]
    linarith
  have hmS : m ∈ S := (hmem m).2 ⟨hmΓ.1, by rw [hmΓ.2, hem]; nlinarith⟩
  have hξS : ξ ∈ S := (hmem ξ).2 ⟨hξ, by rw [hξc]; simpa using mul_pos hε ha⟩
  have hzS : z ∈ S := (hmem z).2 ⟨hz, by rw [hzc]; nlinarith⟩
  have hHX : AffineMap.homothety z (τ : ℝ) '' S ⊆ X :=
    (image_homothety_subset_ball hρ hδ (hS.trans inter_subset_left) hzS).trans hzX
  have hlo' : (lam : ℝ≥0∞) • μ.restrict (AffineMap.homothety z (τ : ℝ) '' S) ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) := by
    rw [← Measure.restrict_restrict_of_subset hHX, ← Measure.restrict_smul]
    exact Measure.restrict_le_self.trans hlo
  -- The point `ξ + (2 η / a) (ξ - m)` lies on the hyperplane `e = e ξ + η`, outside `S`.
  have hout : ξ + (2 * η / a) • (ξ - m) ∉ S := fun h => by
    have h1 : e (ξ + (2 * η / a) • (ξ - m)) < e ξ + η := (hS h).2
    have h2 : 2 * η / a * (a / 2) = η := by field_simp
    simp only [map_add, map_smul, map_sub, hem, smul_eq_mul, sub_sub_cancel] at h1
    linarith
  refine hout (hC Ω u ξ _ (ε * a) (ε * a) (ε * (a + η)) lam Lam τ z hΩ hu
    (isBounded_ball.subset (hS.trans inter_subset_left))
    ((closure_mono (hS.trans inter_subset_left)).trans (closure_ball_subset_closedBall.trans hρΩ))
    hzS hτ (min_le_left (1 : ℝ) _) hlo' hhi (fun y hy => ?_) ξ hξS (by positivity) (by simp) m hmS
    _ (by positivity) (hlt ε hε))
  -- On `S`, the potential is at most `ε (a + η)` below the plane of `S`.
  have h1 := hℓ y (convexSection_subset hy)
  have h2 := mul_le_mul_of_nonneg_left (show e y < e ξ + η from (hS hy).2).le hε.le
  simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, map_sub,
    smul_eq_mul, hξc]
  linarith

variable {lam Lam : ℝ≥0}

/-- **Caffarelli's theorem at a locally exposed point.** Let `λ μ ≤ MA_u ≤ Λ μ` on an open set `Ω`
with `0 < λ`, for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let `ℓ + c` lie below
`u` on `Ω`. If a point `ξ` of the contact set `Γ = {y ∈ Ω | u y = ℓ y + c}` is exposed near `ξ` by
a functional `e`, that is, `e y < e ξ` for every `y ∈ Γ \ {ξ}` near `ξ`, then `Γ = {ξ}`. Such a
point is an extreme point of `Γ`; the public form is
`TauCeti.eq_singleton_of_mem_extremePoints_of_smul_le_mongeAmpereMeasure`. -/
private theorem eq_singleton_of_eventually_lt (hΩ : IsOpen Ω)
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) {ξ : E}
    (hξ : ξ ∈ {y ∈ Ω | u y = ℓ y + c}) (e : StrongDual ℝ E)
    (he : ∀ᶠ y in 𝓝 ξ, y ∈ {y ∈ Ω | u y = ℓ y + c} → y ≠ ξ → e y < e ξ) :
    {y ∈ Ω | u y = ℓ y + c} = {ξ} := by
  have hu := convexOn_of_smul_le_mongeAmpereMeasure μ hΩ hlam hlo
  have huc := hu.continuousOn hΩ
  obtain ⟨hξΩ, hξc⟩ := hξ
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hΩ.mem_nhds hξΩ) he)
  have hρΩ : closedBall ξ ρ ⊆ Ω := fun y hy => (hρs hy).1
  have he' (y : E) (hy : y ∈ closedBall ξ ρ) (hyc : u y = ℓ y + c) : y ≠ ξ → e y < e ξ :=
    (hρs hy).2 ⟨hρΩ hy, hyc⟩
  refine Subset.antisymm (fun x hx => by_contra fun hxξ => ?_) (singleton_subset_iff.2 ⟨hξΩ, hξc⟩)
  -- A second contact point `x₁` near `ξ`, and `x₂` on `[ξ, x₁]` at a small depth `a`.
  obtain ⟨x₁, hx₁b, hx₁, hx₁ξ⟩ :=
    exists_mem_closedBall_ne (convex_contact hu hℓ) ⟨hξΩ, hξc⟩ hx hxξ hρ
  obtain ⟨b, hb, hsph⟩ := exists_pos_forall_mem_sphere huc hρ hρΩ e he'
  have hd : 0 < e ξ - e x₁ := sub_pos.2 (he' x₁ hx₁b hx₁.2 hx₁ξ)
  set a := min (b / 2) (e ξ - e x₁)
  have ha : 0 < a := lt_min (half_pos hb) hd
  have hx₂ := (convex_contact hu hℓ).add_smul_sub_mem ⟨hξΩ, hξc⟩ hx₁ (t := a / (e ξ - e x₁))
    ⟨by positivity, div_le_one_of_le₀ (min_le_right _ _) hd.le⟩
  refine false_of_forall_convexSection_subset μ hΩ hu hlam hlo hhi hℓ hξΩ hξc hx₂.1 hx₂.2 hξΩ hξc e
    ha ?_ (by linarith) hρ (ball_subset_closedBall.trans hρΩ) hρ hρΩ fun η hη =>
      exists_convexSection_subset hu huc hℓ hξc hρ hρΩ e he'
        (fun y hy hyc => by linarith [hsph y hy hyc, min_le_left (b / 2) (e ξ - e x₁)]) ha hη
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  field_simp
  ring

/-- **Caffarelli's theorem.** Let `λ μ ≤ MA_u ≤ Λ μ` on an open set `Ω` with `0 < λ`, for the
Monge–Ampère measure of `u` extended by `⊤` off `Ω` (so `Ω` and `u` are convex), and let `ℓ + c` lie
below `u` on `Ω`. If the contact set `Γ = {y ∈ Ω | u y = ℓ y + c}` has an extreme point `ξ`, then
`Γ = {ξ}`: a contact set with more than one point has no extreme point, so it crosses `Ω`. This is
Proposition 2.17 of De Philippis–Figalli. -/
theorem eq_singleton_of_mem_extremePoints_of_smul_le_mongeAmpereMeasure (hΩ : IsOpen Ω)
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) {ξ : E}
    (hξ : ξ ∈ {y ∈ Ω | u y = ℓ y + c}.extremePoints ℝ) : {y ∈ Ω | u y = ℓ y + c} = {ξ} := by
  have hu := convexOn_of_smul_le_mongeAmpereMeasure μ hΩ hlam hlo
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hξ.1.1)
  -- `ξ` is an extreme point of the compact convex set `K = closedBall ξ r ∩ Γ`, hence a limit of
  -- exposed points of `K`; one of them, `ξ'`, lies in `ball ξ r`, where `K` and `Γ` agree.
  set K := closedBall ξ r ∩ {y ∈ Ω | u y = ℓ y + c}
  have hξK : ξ ∈ K.extremePoints ℝ := inter_extremePoints_subset_extremePoints_of_subset
    inter_subset_right ⟨⟨mem_closedBall_self hr.le, hξ.1⟩, hξ⟩
  obtain ⟨ξ', hξ'r, hξ'K⟩ := mem_closure_iff.1 (extremePoints_subset_closure_exposedPoints
    (isCompact_inter_contact (hu.continuousOn hΩ) (isCompact_closedBall ξ r) hrΩ)
    ((convex_closedBall ξ r).inter (convex_contact hu hℓ)) hξK) (ball ξ r) isOpen_ball
    (mem_ball_self hr)
  obtain ⟨⟨-, hξ'Γ⟩, e, he⟩ := hξ'K
  have hΓ := eq_singleton_of_eventually_lt μ hΩ hlam hlo hhi hℓ
    hξ'Γ e (eventually_of_mem (isOpen_ball.mem_nhds hξ'r) fun y hy hyΓ hyξ' =>
      have hyK : y ∈ K := ⟨ball_subset_closedBall hy, hyΓ⟩
      (he y hyK).1.lt_of_ne fun h => hyξ' ((he y hyK).2 h.ge))
  rwa [← eq_of_mem_singleton (hΓ ▸ hξ.1 : ξ ∈ ({ξ'} : Set E))] at hΓ

/-- **Caffarelli's strict convexity theorem.** Let `λ μ ≤ MA_u ≤ Λ μ` on an open set `Ω` with
`0 < λ`, for the Monge–Ampère measure of `u` extended by `⊤` off `Ω` (so `Ω` and `u` are convex),
and let `ℓ + c` lie below `u` on `Ω`. If the contact set `Γ = {y ∈ Ω | u y = ℓ y + c}` is bounded
with closure inside `Ω`, then it has at most one point. -/
theorem subsingleton_of_isBounded_of_smul_le_mongeAmpereMeasure (hΩ : IsOpen Ω)
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y)
    (hb : Bornology.IsBounded {y ∈ Ω | u y = ℓ y + c})
    (hcl : closure {y ∈ Ω | u y = ℓ y + c} ⊆ Ω) : {y ∈ Ω | u y = ℓ y + c}.Subsingleton := by
  have hK := isCompact_inter_contact (ℓ := ℓ) (c := c)
    ((convexOn_of_smul_le_mongeAmpereMeasure μ hΩ hlam hlo).continuousOn hΩ) hb.isCompact_closure
    hcl
  rw [inter_eq_right.2 subset_closure] at hK
  obtain hne | hne := {y ∈ Ω | u y = ℓ y + c}.eq_empty_or_nonempty
  · rw [hne]
    exact subsingleton_empty
  obtain ⟨ξ, hξ⟩ := hK.extremePoints_nonempty hne
  rw [eq_singleton_of_mem_extremePoints_of_smul_le_mongeAmpereMeasure μ hΩ hlam hlo hhi hℓ hξ]
  exact subsingleton_singleton

/-! ### Global solutions -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Contact points far from an exposed point are deep.** Let `u` be convex on `E` and let `ξ` be
a point of the contact set `Γ` of `ℓ + c ≤ u`, exposed in all of `Γ` by `e`. For every `a > 0` there
is `ρ ≥ 1` such that the contact points on the sphere of radius `ρ` about `ξ` lie below
`e ξ - a`: on the unit sphere they lie below `e ξ - b` for some `b > 0`, and rescaling a contact
point on the sphere of radius `ρ` towards `ξ` divides its drop by `ρ`. -/
private lemma exists_one_le_forall_mem_sphere (hu : ConvexOn ℝ univ u)
    (hℓ : ∀ y ∈ univ, ℓ y + c ≤ u y) {ξ : E} (hξ : u ξ = ℓ ξ + c) (e : StrongDual ℝ E)
    (he : ∀ y, u y = ℓ y + c → y ≠ ξ → e y < e ξ) {a : ℝ} (ha : 0 < a) :
    ∃ ρ, 1 ≤ ρ ∧ ∀ y ∈ sphere ξ ρ, u y = ℓ y + c → e y + a < e ξ := by
  obtain ⟨b, hb, h1⟩ := exists_pos_forall_mem_sphere (hu.continuousOn isOpen_univ) one_pos
    (subset_univ _) e fun y _ hyc hyξ => he y hyc hyξ
  set ρ := max 1 (2 * a / b)
  have hρ : 1 ≤ ρ := le_max_left _ _
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  refine ⟨ρ, hρ, fun y hy hyc => ?_⟩
  have hy' := h1 (ξ + ρ⁻¹ • (y - ξ)) (by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm, mem_sphere.1 hy, inv_mul_cancel₀ hρ0.ne'])
    ((convex_contact hu hℓ).add_smul_sub_mem ⟨mem_univ ξ, hξ⟩ ⟨mem_univ y, hyc⟩
      ⟨by positivity, inv_le_one_of_one_le₀ hρ⟩).2
  simp only [map_add, map_smul, map_sub, smul_eq_mul] at hy'
  have h2 := mul_le_mul_of_nonneg_left (show ρ⁻¹ * (e y - e ξ) ≤ -b by linarith) hρ0.le
  rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul] at h2
  linarith [(div_le_iff₀ hb).1 (le_max_right 1 (2 * a / b))]

/-- **Subgradients near a point of `X` fill a ball.** If `u` is convex on `E` and `λ μ ≤ MA_u` on
an open set `X ∋ x`, `0 < λ`, the convex hull of the subgradients of `u` at the points of a closed
ball about `x` in `X` contains a ball `B(q₀, r₀)`, since they fill a set of positive measure; and
for `y` in the contact set of a supporting plane of slope `p` at `x`, the functional `⟪y - x, ·⟫`
is bounded on that ball by `M + ⟪y - x, p⟫`. -/
private lemma exists_ball_forall_inner_le {X : Set E} (hX : IsOpen X) (hu : ConvexOn ℝ univ u)
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict X ≤
      mongeAmpereMeasure μ (fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤))
    {x p : E} (hx : x ∈ X) :
    ∃ q₀ : E, ∃ r₀ > 0, ∃ M : ℝ, ∀ y, u y = u x + ⟪y - x, p⟫ → ∀ q ∈ ball q₀ r₀,
      ⟪y - x, q⟫ ≤ M + ⟪y - x, p⟫ := by
  classical
  set f : E → EReal := fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤
  have hf := convexOn_iff_convex_epigraph_ite.1 hu
  have hint : interior {y | f y ≠ ⊤} = univ := by rw [setOf_ite_ne_top, interior_univ]
  obtain ⟨r, hr, hrX⟩ := nhds_basis_closedBall.mem_iff.1 (hX.mem_nhds hx)
  set Q := subgradientImage (innerₗ E) f (closedBall x r)
  -- `Q` has positive measure, so its convex hull has an interior point `q₀`.
  have hQ : μ Q ≠ 0 := by
    have h := Measure.le_iff'.1 hlo (closedBall x r)
    rw [mongeAmpereMeasure_apply μ hf ite_ne_bot AbsolutelyContinuous.rfl measurableSet_closedBall,
      hint, inter_univ, smul_apply, Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.2 hrX, smul_eq_mul] at h
    exact ((ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hlam.ne')
      (measure_closedBall_pos μ x hr).ne').trans_le h).ne'
  have haff : affineSpan ℝ Q = ⊤ := by
    by_contra hne
    exact hQ (measure_mono_null (subset_affineSpan ℝ Q) (Measure.addHaar_affineSubspace μ _ hne))
  obtain ⟨q₀, hq₀⟩ := (interior_convexHull_nonempty_iff_affineSpan_eq_top).2 haff
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q₀ hq₀
  -- The subgradients at points of the ball are bounded, and so is `u` there.
  obtain ⟨R, hR⟩ := exists_norm_le_of_mem_subdifferential hf ite_ne_bot (isCompact_closedBall x r)
    (by rw [hint]; exact subset_univ _)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((hu.continuousOn isOpen_univ).mono (subset_univ _))
  refine ⟨q₀, r₀, hr₀, |u x| + M₁ + r * R, fun y hy q hq => ?_⟩
  -- The bound holds on `Q`, hence on its convex hull, a subset of a half-space.
  refine convexHull_min (fun q' hq' => ?_) (convex_halfSpace_le ⟨fun _ _ => inner_add_right _ _ _,
    fun _ _ => real_inner_smul_right _ _ _⟩ _) (interior_subset (hball hq))
  obtain ⟨s, hs, hq's⟩ := (mem_subgradientImage_iff _).1 hq'
  have hsub := ((mem_subdifferential_ite_iff _ (mem_univ s)).1 hq's) y (mem_univ y)
  rw [innerₗ_apply_apply] at hsub
  have h1 : ⟪s - x, q'⟫ ≤ r * R := (real_inner_le_norm _ _).trans (mul_le_mul
    (mem_closedBall_iff_norm.1 hs) (hR s hs q' hq's) (norm_nonneg _) hr.le)
  have h2 := (abs_le.1 (Real.norm_eq_abs (u s) ▸ hM₁ s hs)).1
  have h3 := le_abs_self (u x)
  rw [show y - s = (y - x) - (s - x) by abel, inner_sub_left] at hsub
  change ⟪y - x, q'⟫ ≤ _
  linarith

/-- **Bounded caps of contact sets.** If `u` is convex on `E` with `λ μ ≤ MA_u` on an open set
`X ∋ x`, `0 < λ`, the contact set of a plane of slope `p` supporting `u` at `x` has a bounded cap
`{y | -1 ≤ ⟪e₀, y - x⟫}`, with `e₀ = q₀ - p` for the centre `q₀` of a ball of subgradient
directions (`exists_ball_forall_inner_le`). -/
private lemma exists_isBounded_contact_inter {X : Set E} (hX : IsOpen X) (hu : ConvexOn ℝ univ u)
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict X ≤
      mongeAmpereMeasure μ (fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤))
    {x p : E} (hx : x ∈ X) :
    ∃ e₀ : E, Bornology.IsBounded ({y | u y = u x + ⟪y - x, p⟫} ∩ {y | -1 ≤ ⟪e₀, y - x⟫}) := by
  obtain ⟨q₀, r₀, hr₀, M, hM⟩ := exists_ball_forall_inner_le μ hX hu hlam hlo (p := p) hx
  refine ⟨q₀ - p, isBounded_closedBall (x := x) (r := 2 * (M + 1) / r₀) |>.subset
    fun y ⟨hy, hcap⟩ => mem_closedBall_iff_norm.2 ?_⟩
  change -1 ≤ ⟪q₀ - p, y - x⟫ at hcap
  have hM0 := hM y hy q₀ (mem_ball_self hr₀)
  rcases eq_or_ne (y - x) 0 with h0 | h0
  · rw [h0, norm_zero]
    rw [h0, inner_zero_left, inner_zero_left] at hM0
    exact div_nonneg (by linarith) hr₀.le
  have hn : 0 < ‖y - x‖ := norm_pos_iff.2 h0
  -- Test against `q₀ + (r₀ / (2 ‖y - x‖)) (y - x)`, a point of the ball.
  have h1 := hM y hy (q₀ + (r₀ / (2 * ‖y - x‖)) • (y - x)) (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hn.ne']
    exact half_lt_self hr₀)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show r₀ / (2 * ‖y - x‖) * ‖y - x‖ ^ 2 = r₀ / 2 * ‖y - x‖ by field_simp] at h1
  rw [inner_sub_left, real_inner_comm, real_inner_comm (y - x) p] at hcap
  rw [le_div_iff₀ hr₀]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Points of the segment from `x ∈ X` towards `ξ` close to `x` lie in the open set `X` with a
ball, and a functional `e` with `e x ≤ e ξ` exceeds `e x₁` there, provided `e x₁ ≤ e x` with one
of the two inequalities strict. -/
private lemma exists_add_smul_sub_mem_ball {X : Set E} (hX : IsOpen X) {x ξ x₁ : E} (hx : x ∈ X)
    (e : StrongDual ℝ E) (hxξ : e x ≤ e ξ) (h : e x₁ < e x ∨ e x < e ξ) (hx₁ : e x₁ ≤ e x) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ball (x + t • (ξ - x)) δ ⊆ X ∧ e x₁ < e (x + t • (ξ - x)) := by
  obtain ⟨r, hr, hrX⟩ := Metric.isOpen_iff.1 hX x hx
  set t := min (1 / 2) (r / (2 * (‖ξ - x‖ + 1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have htr : t * ‖ξ - x‖ < r / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖ξ - x‖ + 1))).1
      (min_le_right (1 / 2 : ℝ) (r / (2 * (‖ξ - x‖ + 1))))
    nlinarith
  refine ⟨t, ⟨ht.le, (min_le_left _ _).trans (by norm_num)⟩, r / 2, half_pos hr,
    fun w hw => hrX (mem_ball_iff_norm.2 ?_), ?_⟩
  · have hw' := mem_ball_iff_norm.1 hw
    calc ‖w - x‖ = ‖(w - (x + t • (ξ - x))) + t • (ξ - x)‖ := by congr 1; abel
      _ ≤ ‖w - (x + t • (ξ - x))‖ + t * ‖ξ - x‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ < r := by linarith
  · simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rcases h with h | h <;> nlinarith

omit [μ.IsAddHaarMeasure] in
/-- A nonzero Monge–Ampère measure for `u : E → ℝ` forces `u` to be convex on `E`: otherwise that
measure vanishes. -/
theorem convexOn_univ_of_mongeAmpereMeasure_ne_zero
    (h : mongeAmpereMeasure μ (fun y => (u y : EReal)) ≠ 0) : ConvexOn ℝ univ u := by
  classical
  by_contra hnc
  exact h <| mongeAmpereMeasure_eq_zero_of_not_convex μ fun hc =>
    hnc (convexOn_iff_convex_epigraph_ite (Ω := univ) |>.2 (by simpa using hc))

/-- **Caffarelli's strict convexity theorem for global solutions.** Let `u : E → ℝ` satisfy
`MA_u ≤ Λ μ` on `E` and `λ μ ≤ MA_u` on an open set `X`, `0 < λ`, for the Monge–Ampère measure of
`u`, so that `u` is convex on `E`. Then a plane supporting `u` at a point `x ∈ X` touches `u` only
at `x`, even if its contact set `Γ` reaches outside `X` (Caffarelli 1992). Otherwise the
subgradients near `x` fill a set of positive measure, which bounds a cap of `Γ`, so `Γ` has an
exposed point `ξ`, possibly outside `X`. The tilted sections at `ξ` reach a contact point `z ∈ X`
near `x`, and the estimate along chords, with the lower bound on a homothetic copy of the section
about `z`, gives Caffarelli's contradiction. -/
theorem eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure {X : Set E} (hX : IsOpen X)
    (hlam : 0 < lam)
    (hlo : (lam : ℝ≥0∞) • μ.restrict X ≤ mongeAmpereMeasure μ (fun y => (u y : EReal)))
    (hhi : mongeAmpereMeasure μ (fun y => (u y : EReal)) ≤ (Lam : ℝ≥0∞) • μ) {x p : E}
    (hx : x ∈ X) (hp : ∀ y, u x + ⟪y - x, p⟫ ≤ u y) {y : E} (hy : u y = u x + ⟪y - x, p⟫) :
    y = x := by
  classical
  have hu : ConvexOn ℝ univ u := convexOn_univ_of_mongeAmpereMeasure_ne_zero μ fun h0 => by
    rw [h0] at hlo
    simpa [hlam.ne', (hX.measure_pos μ ⟨x, hx⟩).ne'] using Measure.le_iff'.1 hlo X
  have hfu : (fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤) =
      fun y => (u y : EReal) := funext fun y => by simp
  rw [← hfu] at hlo hhi
  replace hhi : mongeAmpereMeasure μ (fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict univ := by rwa [Measure.restrict_univ]
  set ℓ : E →ₗ[ℝ] ℝ := innerₗ E p
  set c := u x - ⟪p, x⟫
  have hcon (w : E) : ℓ w + c = u x + ⟪w - x, p⟫ := by
    rw [real_inner_comm, inner_sub_right]; simp only [ℓ, c, innerₗ_apply_apply]; ring
  have hℓ (w : E) (_ : w ∈ (univ : Set E)) : ℓ w + c ≤ u w := by rw [hcon]; exact hp w
  set Γ := {w ∈ (univ : Set E) | u w = ℓ w + c}
  have huc : ContinuousOn u univ := hu.continuousOn isOpen_univ
  have hΓeq : Γ = {w | u w = u x + ⟪w - x, p⟫} := by ext w; simp [Γ, hcon]
  have hΓc : Convex ℝ Γ := convex_contact hu hℓ
  have hΓcl : IsClosed Γ := hΓeq ▸ isClosed_eq (continuousOn_univ.1 huc) (by fun_prop)
  have hxΓ : x ∈ Γ := by rw [hΓeq]; simp
  have hyΓ : y ∈ Γ := by rw [hΓeq]; exact hy
  by_contra hyx
  obtain ⟨e₀, hcap⟩ := exists_isBounded_contact_inter μ hX hu hlam hlo (p := p) hx
  obtain ⟨ξ, hξΓ, l, hl⟩ :=
    exposedPoints_nonempty_of_isBounded_inter hΓc hΓcl hxΓ (e₀ := e₀) (by rwa [hΓeq])
  have hlt (w : E) (hw : w ∈ Γ) (hwξ : w ≠ ξ) : l w < l ξ :=
    (hl w hw).1.lt_of_not_ge fun h => hwξ ((hl w hw).2 h)
  obtain ⟨x₁, hx₁Γ, hx₁ξ, hx₁x, hstrict⟩ : ∃ x₁ ∈ Γ, x₁ ≠ ξ ∧ l x₁ ≤ l x ∧
      (l x₁ < l x ∨ l x < l ξ) := by
    by_cases hxξ : x = ξ
    · subst hxξ; exact ⟨y, hyΓ, hyx, (hlt y hyΓ hyx).le, Or.inl (hlt y hyΓ hyx)⟩
    · exact ⟨x, hxΓ, hxξ, le_rfl, Or.inr (hlt x hxΓ hxξ)⟩
  have ha : 0 < l ξ - l x₁ := sub_pos.2 (hlt x₁ hx₁Γ hx₁ξ)
  obtain ⟨t, ht, δ, hδ, hzX, hze⟩ := exists_add_smul_sub_mem_ball hX hx l (hl x hxΓ).1 hstrict hx₁x
  have hzΓ : x + t • (ξ - x) ∈ Γ := hΓc.add_smul_sub_mem hxΓ hξΓ ht
  obtain ⟨ρ, hρ1, hsph⟩ := exists_one_le_forall_mem_sphere hu hℓ hξΓ.2 l
    (fun w hwc hwξ => hlt w ⟨mem_univ w, hwc⟩ hwξ) ha
  exact false_of_forall_convexSection_subset μ isOpen_univ hu hlam hlo hhi hℓ (mem_univ ξ) hξΓ.2
    (mem_univ x₁) hx₁Γ.2 (mem_univ _) hzΓ.2 l ha (by ring) (by linarith) hδ hzX
    (one_pos.trans_le hρ1) (subset_univ _) fun η hη => exists_convexSection_subset hu huc hℓ
      hξΓ.2 (one_pos.trans_le hρ1) (subset_univ _) l
      (fun w _ hwc hwξ => hlt w ⟨mem_univ w, hwc⟩ hwξ) hsph ha hη

end TauCeti
