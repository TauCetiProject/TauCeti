/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Straszewicz
import TauCeti.Topology.Frontier

/-!
# Caffarelli's strict convexity theorem

Let `E` be a real inner product space of finite dimension `n` with an additive Haar measure `μ`,
and let `u` be a real function on an open set `Ω` with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` and `0 < λ`,
where `MA_u` is the Aleksandrov Monge–Ampère measure of `u` extended by `⊤` off `Ω`. The lower
bound forces `u` to be convex on `Ω`. Let `ℓ + c` be an affine function below `u` on `Ω`, with
contact set `Γ = {y ∈ Ω | u y = ℓ y + c}`, a convex set. **Caffarelli's theorem** says that `Γ`
has no extreme point unless it is a single point: a nontrivial contact set crosses the domain.
In particular a contact set compactly contained in `Ω` has at most one point, which is the strict
convexity of Aleksandrov solutions of `λ ≤ det D²u ≤ Λ` whose contact sets cannot reach the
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

Exposed points of `Γ` are handled directly; an extreme point `ξ` of `Γ` is a limit of exposed
points of `Γ ∩ closedBall ξ r` by Straszewicz's theorem
(`TauCeti.extremePoints_subset_closure_exposedPoints`), and these are exposed in `Γ` near
themselves.

## Main statements

* `TauCeti.eq_singleton_of_eventually_lt_of_smul_le_mongeAmpereMeasure` — a contact set with a
  point that is exposed near itself is that point;
* `TauCeti.eq_singleton_of_mem_exposedPoints_of_smul_le_mongeAmpereMeasure` — a contact set with
  an exposed point is that point;
* `TauCeti.eq_singleton_of_mem_extremePoints_of_smul_le_mongeAmpereMeasure` — **Caffarelli's
  theorem**: a contact set with an extreme point is that point;
* `TauCeti.subsingleton_of_isBounded_of_smul_le_mongeAmpereMeasure` — **strict convexity**: a
  contact set compactly contained in `Ω` has at most one point.

## References

* L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère equation
  and their strict convexity*, Ann. of Math. 131 (1990), 129–134.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, Proposition 2.17, p. 16.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, EMS, 2017, §4.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Metric Module Filter
open scoped ENNReal NNReal Topology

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

/-- **Caffarelli's contradiction.** Let `ξ` and `x₂` be contact points with `e x₂ = e ξ - a` for
some `a > 0`, and suppose that for every `η > 0` the sections at `ξ` with the tilted slopes
`ℓ + ε e`, `ε` small, and heights `ε a` lie in a closed ball `closedBall ξ ρ ⊆ Ω` and below the
hyperplane `e = e ξ + η`. Then the Monge–Ampère measure is not pinched on `Ω`: the estimate along
chords of sections fails at `ξ`, along the chord through the midpoint of `[x₂, ξ]`. -/
private lemma false_of_forall_convexSection_subset (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {lam Lam : ℝ≥0} (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) {ξ x₂ : E} (hξ : ξ ∈ Ω)
    (hξc : u ξ = ℓ ξ + c) (hx₂ : x₂ ∈ Ω) (hx₂c : u x₂ = ℓ x₂ + c) (e : StrongDual ℝ E) {a ρ : ℝ}
    (ha : 0 < a) (hx₂e : e x₂ + a = e ξ) (hρΩ : closedBall ξ ρ ⊆ Ω)
    (hsec : ∀ η > 0, ∃ ε > 0, convexSection Ω u ξ (ℓ + ε • (e : E →ₗ[ℝ] ℝ)) (ε * a) ⊆
      ball ξ ρ ∩ {y | e y < e ξ + η}) : False := by
  obtain ⟨C, hC⟩ := exists_add_smul_sub_mem_convexSection μ (E := E)
  obtain ⟨η, hη, hlt⟩ := exists_pos_forall_mul_pow_mul_lt (finrank ℝ E)
    (by positivity : (0 : ℝ) ≤ C * Lam) (NNReal.coe_pos.2 hlam) ha
  obtain ⟨ε, hε, hS⟩ := hsec η hη
  set S := convexSection Ω u ξ (ℓ + ε • (e : E →ₗ[ℝ] ℝ)) (ε * a)
  have hmem (y : E) : y ∈ S ↔ y ∈ Ω ∧ u y - ℓ y - c < ε * (e y - e ξ + a) :=
    mem_convexSection_add_smul_iff e hξc
  -- The midpoint `m` of `[ξ, x₂]` is a contact point in `S`, and so is `ξ`.
  set m := ξ + (1 / 2 : ℝ) • (x₂ - ξ)
  have hmΓ : m ∈ {y ∈ Ω | u y = ℓ y + c} := (convex_contact hu hℓ).add_smul_sub_mem ⟨hξ, hξc⟩
    ⟨hx₂, hx₂c⟩ ⟨by norm_num, by norm_num⟩
  have hem : e m = e ξ - a / 2 := by
    simp only [m, map_add, map_smul, map_sub, smul_eq_mul]
    linarith
  have hmS : m ∈ S := (hmem m).2 ⟨hmΓ.1, by rw [hmΓ.2, hem]; nlinarith⟩
  have hξS : ξ ∈ S := (hmem ξ).2 ⟨hξ, by rw [hξc]; simpa using mul_pos hε ha⟩
  -- The point `ξ + (2 η / a) (ξ - m)` lies on the hyperplane `e = e ξ + η`, outside `S`.
  have hout : ξ + (2 * η / a) • (ξ - m) ∉ S := fun h => by
    have h1 : e (ξ + (2 * η / a) • (ξ - m)) < e ξ + η := (hS h).2
    have h2 : 2 * η / a * (a / 2) = η := by field_simp
    simp only [map_add, map_smul, map_sub, hem, smul_eq_mul, sub_sub_cancel] at h1
    linarith
  refine hout (hC Ω u ξ _ (ε * a) (ε * a) (ε * (a + η)) lam Lam hΩ hu
    (isBounded_ball.subset (hS.trans inter_subset_left))
    ((closure_mono (hS.trans inter_subset_left)).trans (closure_ball_subset_closedBall.trans hρΩ))
    hlo hhi (fun y hy => ?_) ξ hξS (by positivity) (by simp) m hmS _ (by positivity) (hlt ε hε))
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
a functional `e`, that is, `e y < e ξ` for every `y ∈ Γ \ {ξ}` near `ξ`, then `Γ = {ξ}`. -/
theorem eq_singleton_of_eventually_lt_of_smul_le_mongeAmpereMeasure (hΩ : IsOpen Ω)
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
  refine false_of_forall_convexSection_subset μ hΩ hu hlam hlo hhi hℓ hξΩ hξc hx₂.1 hx₂.2 e ha
    ?_ hρΩ fun η hη => exists_convexSection_subset hu huc hℓ hξc hρ hρΩ e he'
      (fun y hy hyc => by linarith [hsph y hy hyc, min_le_left (b / 2) (e ξ - e x₁)]) ha hη
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  field_simp
  ring

/-- **Caffarelli's theorem at an exposed point.** Let `λ μ ≤ MA_u ≤ Λ μ` on an open set `Ω` with
`0 < λ`, for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let `ℓ + c` lie below `u`
on `Ω`. If the contact set `Γ = {y ∈ Ω | u y = ℓ y + c}` has an exposed point `ξ`, then
`Γ = {ξ}`. -/
theorem eq_singleton_of_mem_exposedPoints_of_smul_le_mongeAmpereMeasure (hΩ : IsOpen Ω)
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) (hℓ : ∀ y ∈ Ω, ℓ y + c ≤ u y) {ξ : E}
    (hξ : ξ ∈ {y ∈ Ω | u y = ℓ y + c}.exposedPoints ℝ) : {y ∈ Ω | u y = ℓ y + c} = {ξ} := by
  obtain ⟨hξΓ, e, he⟩ := hξ
  exact eq_singleton_of_eventually_lt_of_smul_le_mongeAmpereMeasure μ hΩ hlam hlo hhi hℓ hξΓ e
    (Eventually.of_forall fun y hy hyξ =>
      (he y hy).1.lt_of_ne fun h => hyξ ((he y hy).2 h.ge))

/-- **Caffarelli's theorem.** Let `λ μ ≤ MA_u ≤ Λ μ` on an open set `Ω` with `0 < λ`, for the
Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let `ℓ + c` lie below `u` on `Ω`. If the
contact set `Γ = {y ∈ Ω | u y = ℓ y + c}` has an extreme point `ξ`, then `Γ = {ξ}`: a contact set
with more than one point has no extreme point, so it crosses `Ω`. This is Proposition 2.17 of
De Philippis–Figalli. -/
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
  have hΓ := eq_singleton_of_eventually_lt_of_smul_le_mongeAmpereMeasure μ hΩ hlam hlo hhi hℓ
    hξ'Γ e (eventually_of_mem (isOpen_ball.mem_nhds hξ'r) fun y hy hyΓ hyξ' =>
      have hyK : y ∈ K := ⟨ball_subset_closedBall hy, hyΓ⟩
      (he y hyK).1.lt_of_ne fun h => hyξ' ((he y hyK).2 h.ge))
  rwa [← eq_of_mem_singleton (hΓ ▸ hξ.1 : ξ ∈ ({ξ'} : Set E))] at hΓ

/-- **Caffarelli's strict convexity theorem.** Let `λ μ ≤ MA_u ≤ Λ μ` on an open set `Ω` with
`0 < λ`, for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let `ℓ + c` lie below `u`
on `Ω`. If the contact set `Γ = {y ∈ Ω | u y = ℓ y + c}` is bounded with closure inside `Ω`, then
it has at most one point. -/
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

end TauCeti
