/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Topology.MetricSpace.MetricRegularity
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Convex.Topology

/-!
# The Robinson–Ursescu theorem

A set-valued map `T : E → Set F` between real normed spaces has *closed convex graph* when
`{p : E × F | p.2 ∈ T p.1}` is closed and convex: for instance `x ↦ {y | y - A x ∈ C}` for a
bounded linear map `A` and a closed convex set `C`, which describes a convex constraint system.
The Robinson–Ursescu theorem says that, when `E`
is complete and `F` is a Baire space (for instance complete), such a map is metrically regular
at a point `(x₀, y₀)` of its graph, with some modulus, exactly when `y₀` is an interior point of
its range `⋃ x, T x` (`TauCeti.mem_interior_range_iff_exists_metricallyRegularAt`). Applied to
a surjective bounded linear map between Banach spaces, it gives the Banach open mapping theorem,
which Mathlib already has.

Metric regularity gives the interior point at once: near `y₀` the solution sets `{x | y ∈ T x}`
lie at finite distance from `x₀`, so they are nonempty
(`TauCeti.MetricallyRegularAt.iUnion_mem_nhds`). The converse takes three steps.

1. Baire's theorem, applied to the closures of the images `⋃ x ∈ ball x₀ n, T x`, which cover a
   ball about `y₀`, gives one of them an interior point. As these closures are convex and `y₀`
   lies inside the range, a convex combination moves the interior point to `y₀`: some closed set
   `closure (⋃ x ∈ ball x₀ K, T x)` contains a ball about `y₀`.
2. The closure is removed
   (`TauCeti.interior_closure_biUnion_ball_subset_biUnion_closedBall`): every interior point `y`
   of the closure of the image of `ball x₀ K` is a value at a point of `closedBall x₀ K`. Indeed,
   if the closure contains `ball y ρ`, then `y` is the sum of a series
   `∑ n, 2⁻¹ ^ (n + 1) • v n` of points `v n ∈ T (u n)` with `u n ∈ ball x₀ K`, chosen one after
   another to halve the remaining error, and since `E` is complete and the graph is closed and
   convex, the corresponding series of the `u n` converges to a point `x` of `closedBall x₀ K`
   with `y ∈ T x`.
3. Once the image of a ball covers a ball about `y₀`, convexity of the graph spreads this
   covering, at a linear rate, to every graph point near `(x₀, y₀)`: this is linear openness
   (`TauCeti.linearlyOpenAt_of_ball_subset_biUnion`), which is metric regularity.

## Main results

* `TauCeti.interior_closure_biUnion_ball_subset_biUnion_closedBall`: the Robinson–Ursescu lemma,
  removing the closure from the image of a ball, on the interior of that closure.
* `TauCeti.linearlyOpenAt_of_ball_subset_biUnion`: a map with convex graph whose image of a ball
  about `x₀` covers a ball about `y₀ ∈ T x₀` is linearly open there, with an explicit modulus.
* `TauCeti.mem_interior_range_iff_exists_metricallyRegularAt`: the Robinson–Ursescu theorem.

## References

* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from
  Variational Analysis*, Springer, 2009, Theorem 5B.4, p. 263.
* A. D. Ioffe, *Variational Analysis of Regular Mappings: Theory and Applications*, Springer,
  2017, Theorem 6.23, p. 260.
* S. M. Robinson, Regularity and stability for convex multivalued functions, *Mathematics of
  Operations Research* 1 (1976), 130–143.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998, Theorem 9.48,
  p. 390.
* C. Ursescu, Multifunctions with convex closed graph, *Czechoslovak Mathematical Journal* 25
  (1975), 438–441.
-/

public section

open Filter Set Topology Metric
open scoped NNReal ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T : E → Set F} {x₀ : E} {y₀ : F}

/-- The Baire step: if `T` has convex graph and `y₀` is an interior point of its range in the
Baire space `F`, then for some `K` the closure of the image `⋃ x ∈ ball x₀ K, T x` contains a ball
about `y₀`. -/
private lemma exists_ball_subset_closure_biUnion [BaireSpace F]
    (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1}) (h : y₀ ∈ interior (⋃ x, T x)) :
    ∃ K : ℕ, ∃ ρ > 0, ball y₀ ρ ⊆ closure (⋃ x ∈ ball x₀ K, T x) := by
  set A : ℕ → Set F := fun n => closure (⋃ x ∈ ball x₀ n, T x)
  have hAconv : ∀ n, Convex ℝ (A n) := fun n => by
    refine Convex.closure ?_
    have : (⋃ x ∈ ball x₀ (n : ℝ), T x) = LinearMap.snd ℝ E F ''
        ({p : E × F | p.2 ∈ T p.1} ∩ LinearMap.fst ℝ E F ⁻¹' ball x₀ n) := by
      ext y
      simp [and_comm]
    rw [this]
    exact (hcv.inter ((convex_ball x₀ n).linear_preimage _)).linear_image _
  have hAmono : Monotone A := fun m n hmn => closure_mono
    (biUnion_subset_biUnion_left (ball_subset_ball (by exact_mod_cast hmn)))
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ h
  have hcover : ∀ y ∈ ⋃ x, T x, ∃ n, y ∈ A n := by
    intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀)
    exact ⟨n, subset_closure (mem_iUnion₂.2 ⟨x, mem_ball.2 hn, hx⟩)⟩
  -- Baire: the closed sets `A n` cover the open ball `ball y₀ δ`, so one has an interior point.
  obtain ⟨N, z, hz⟩ : ∃ N, (interior (A N)).Nonempty := by
    by_contra! hA
    refine not_isMeagre_of_isOpen isOpen_ball ⟨y₀, mem_ball_self hδ⟩
      ((isMeagre_iUnion fun n => (isClosed_closure.isNowhereDense_iff.2 (hA n)).isMeagre).mono
        fun y hy => mem_iUnion.2 (hcover y (interior_subset (hδT hy))))
  -- A point `y₁ = z + δ' (y₀ - z)`, `δ' > 1`, of the range beyond `y₀` on the ray from `z`; then
  -- `y₀` is a convex combination of `y₁` and of the interior point `z` of a common set
  -- `A (max N M)`.
  obtain ⟨δ', hδ', hy₁⟩ := (eventually_homothety_mem_of_mem_interior ℝ z h).exists_gt
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] at hy₁
  obtain ⟨x₁, hx₁⟩ := mem_iUnion.1 hy₁
  obtain ⟨M, hM⟩ := exists_nat_gt (dist x₁ x₀)
  have hy₁K : δ' • (y₀ - z) + z ∈ A (max N M) := subset_closure (mem_iUnion₂.2
    ⟨x₁, ball_subset_ball (by exact_mod_cast le_max_right N M) (mem_ball.2 hM), hx₁⟩)
  have hzK : z ∈ interior (A (max N M)) := interior_mono (hAmono (le_max_left N M)) hz
  have hδ'0 : 0 < δ' := zero_lt_one.trans hδ'
  have hy₀ : y₀ ∈ interior (A (max N M)) := by
    have := (hAconv _).combo_interior_closure_mem_interior hzK (subset_closure hy₁K)
      (a := (δ' - 1) / δ') (b := 1 / δ') (div_pos (sub_pos.2 hδ') hδ'0) (by positivity)
      (by field_simp; ring)
    convert this using 1
    match_scalars <;> field_simp
    ring
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hy₀
  exact ⟨max N M, ρ, hρ, hρK.trans interior_subset⟩

/-- The limit step of the closure removal: in a complete space `E`, for a map with closed convex
graph, a convex series `∑ n, c n • v n = y` of points `v n ∈ T (u n)` with `u n` in
`closedBall x₀ K` has `y ∈ T x` for some `x ∈ closedBall x₀ K`, namely `x = ∑ n, c n • u n`. -/
private lemma exists_mem_closedBall_of_hasSum_smul [CompleteSpace E]
    (hcl : IsClosed {p : E × F | p.2 ∈ T p.1}) (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    {K : ℝ} {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n) (hc : HasSum c 1) {u : ℕ → E} {v : ℕ → F}
    (huv : ∀ n, v n ∈ T (u n)) (hu : ∀ n, u n ∈ closedBall x₀ K) {y : F}
    (hy : HasSum (fun n => c n • v n) y) : ∃ x ∈ closedBall x₀ K, y ∈ T x := by
  have hx : Summable fun n => c n • u n := Summable.of_norm_bounded
    (hc.summable.mul_right (‖x₀‖ + K)) fun n => by
      rw [norm_smul, Real.norm_of_nonneg (hc0 n)]
      exact mul_le_mul_of_nonneg_left (norm_le_of_mem_closedBall (hu n)) (hc0 n)
  exact ⟨_, (convex_closedBall x₀ K).mem_of_hasSum_smul isClosed_closedBall hc0 hc hu hx.hasSum,
    hcv.mem_of_hasSum_smul hcl hc0 hc (w := fun n => (u n, v n)) huv (hx.hasSum.prodMk hy)⟩

/-- The series of the closure-removal step: if the residuals `s n` stay bounded, start from
`s 0 = 2 (y - y₀)` and are the doubled errors of the points `v n`, in the sense that
`s (n + 1) = 2 (s n - (v n - y₀))`, then `∑ n, 2⁻¹ ^ (n + 1) • v n = y`. -/
private lemma hasSum_smul_of_residual {ρ : ℝ} {y : F} {s v : ℕ → F} (hs : ∀ n, ‖s n‖ ≤ ρ)
    (hs0 : s 0 = (2 : ℝ) • (y - y₀)) (hsucc : ∀ n, s (n + 1) = (2 : ℝ) • (s n - (v n - y₀))) :
    HasSum (fun n => (1 / 2 / 2 ^ n : ℝ) • v n) y := by
  set c : ℕ → ℝ := fun n => 1 / 2 / 2 ^ n with hc_def
  -- The terms `c n • (v n - y₀)` telescope, since `c (n + 1) = c n / 2`.
  have hd : ∀ n, c n • (v n - y₀) = c n • s n - c (n + 1) • s (n + 1) := fun n => by
    rw [hsucc, smul_smul, smul_sub, smul_sub, smul_sub]
    simp only [hc_def, pow_succ]
    match_scalars <;> ring
  have hcs : ∀ n, ‖c n • s n‖ ≤ ρ / 2 / 2 ^ n := fun n => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc c n * ‖s n‖ ≤ c n * ρ := by gcongr; exact hs n
      _ = ρ / 2 / 2 ^ n := by simp only [hc_def]; ring
  have hdn : Summable fun n => ‖c n • (v n - y₀)‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((hasSum_geometric_two' ρ).summable.mul_left 2)
    rw [hd]
    have h1 := hcs n
    have h2 := hcs (n + 1)
    have h3 : ρ / 2 / 2 ^ (n + 1) = ρ / 2 / 2 ^ n / 2 := by ring
    have h4 : 0 ≤ ρ / 2 / 2 ^ n := (norm_nonneg _).trans h1
    linarith [norm_sub_le (c n • s n) (c (n + 1) • s (n + 1))]
  have htel : HasSum (fun n => c n • (v n - y₀)) (y - y₀) := by
    refine (hasSum_iff_tendsto_nat_of_summable_norm hdn).2 ?_
    simp only [hd, Finset.sum_range_sub']
    have hlim := tendsto_const_nhds (x := c 0 • s 0) |>.sub (squeeze_zero_norm hcs
      (hasSum_geometric_two' ρ).summable.tendsto_atTop_zero)
    convert hlim using 2
    simp [hc_def, hs0, smul_smul]
  have := ((hasSum_geometric_two' 1).smul_const y₀).add htel
  rwa [one_smul, add_sub_cancel, show (fun n => c n • y₀ + c n • (v n - y₀)) =
    fun n => c n • v n from funext fun n => by rw [smul_sub, add_sub_cancel]] at this

/-- The iteration of the closure removal: let `T` have closed convex graph, with `E` complete. If
every point of `ball y₀ ρ` is a limit of values `T x` taken at points `x ∈ ball x₀ K`, then every
point of `ball y₀ (ρ / 2)` is a value `T x` taken at a point `x ∈ closedBall x₀ K`. The halved
radius keeps the doubled residuals of the iteration inside `ball 0 ρ`; it is no loss, as
`TauCeti.interior_closure_biUnion_ball_subset_biUnion_closedBall` recentres at each point. -/
private lemma ball_subset_biUnion_closedBall_of_ball_subset_closure [CompleteSpace E]
    (hcl : IsClosed {p : E × F | p.2 ∈ T p.1}) (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    {K ρ : ℝ} (h : ball y₀ ρ ⊆ closure (⋃ x ∈ ball x₀ K, T x)) :
    ball y₀ (ρ / 2) ⊆ ⋃ x ∈ closedBall x₀ K, T x := by
  intro y hy
  have hρ : 0 < ρ := by linarith [dist_nonneg.trans_lt (mem_ball.1 hy)]
  have hstep : ∀ s : F, ‖s‖ < ρ → ∃ p : E × F, p.2 ∈ T p.1 ∧ dist p.1 x₀ < K ∧
      ‖(2 : ℝ) • (s - (p.2 - y₀))‖ < ρ := by
    intro s hs
    have hmem := h (show y₀ + s ∈ ball y₀ ρ by simpa [dist_eq_norm] using hs)
    obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.1 hmem (ρ / 2) (by linarith)
    obtain ⟨x, hx, hbx⟩ := mem_iUnion₂.1 hb
    refine ⟨(x, b), hbx, mem_ball.1 hx, ?_⟩
    rw [norm_smul, Real.norm_two, show s - (b - y₀) = y₀ + s - b by abel, ← dist_eq_norm]
    linarith
  -- Iterate the approximation on the doubled residuals `s n`, which stay in `ball 0 ρ`.
  choose! P hPT hP1 hP2 using hstep
  set g : F → F := fun s => (2 : ℝ) • (s - ((P s).2 - y₀)) with hg
  set s : ℕ → F := fun n => g^[n] ((2 : ℝ) • (y - y₀)) with hs_def
  have hs : ∀ n, ‖s n‖ < ρ := by
    intro n
    induction n with
    | zero =>
      simp only [hs_def, Function.iterate_zero_apply, norm_smul, Real.norm_two,
        ← dist_eq_norm]
      linarith [mem_ball.1 hy]
    | succ n ih =>
      simp only [hs_def, Function.iterate_succ_apply'] at ih ⊢
      exact hP2 _ ih
  have hsucc : ∀ n, s (n + 1) = (2 : ℝ) • (s n - ((P (s n)).2 - y₀)) := fun n => by
    simp only [hs_def, Function.iterate_succ_apply', hg]
  have hysum := hasSum_smul_of_residual (y := y) (fun n => (hs n).le) (by simp [hs_def]) hsucc
  obtain ⟨x, hx, hxy⟩ := exists_mem_closedBall_of_hasSum_smul hcl hcv
    (fun n => by positivity) (hasSum_geometric_two' 1)
    (fun n => hPT _ (hs n)) (fun n => mem_closedBall.2 (hP1 _ (hs n)).le) hysum
  exact mem_iUnion₂.2 ⟨x, hx, hxy⟩

/-- The Robinson–Ursescu lemma: let `T` have closed convex graph, with `E` complete. Then every
interior point of the closure of the image `⋃ x ∈ ball x₀ K, T x` is a value `T x` taken at a point
`x ∈ closedBall x₀ K`. -/
theorem interior_closure_biUnion_ball_subset_biUnion_closedBall [CompleteSpace E]
    (hcl : IsClosed {p : E × F | p.2 ∈ T p.1}) (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    {K : ℝ} : interior (closure (⋃ x ∈ ball x₀ K, T x)) ⊆ ⋃ x ∈ closedBall x₀ K, T x := by
  intro y hy
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  exact ball_subset_biUnion_closedBall_of_ball_subset_closure hcl hcv
    (hball.trans interior_subset) (mem_ball_self (half_pos hρ))

/-- A map with convex graph whose values at the points of `closedBall x₀ K` cover `ball y₀ r`, with
`y₀ ∈ T x₀` and `r > 0`, is linearly open at `x₀` for `y₀` with modulus `2 (K + 1) / r`. -/
theorem linearlyOpenAt_of_ball_subset_biUnion (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    (h₀ : y₀ ∈ T x₀) {K r : ℝ≥0} (hr : 0 < r) (h : ball y₀ r ⊆ ⋃ x ∈ closedBall x₀ K, T x) :
    LinearlyOpenAt T x₀ y₀ (2 * (K + 1) / r) := by
  have hr' : (0 : ℝ) < r := hr
  rw [linearlyOpenAt_iff_exists_forall_lt]
  refine ⟨h₀, ball x₀ 1, ball_mem_nhds x₀ one_pos, ball y₀ (r / 2),
    ball_mem_nhds y₀ (by positivity), ENNReal.ofReal (r / 2), by simpa using hr', ?_⟩
  rintro x hx y ⟨hy, hyV⟩ ε hε hεδ y' ⟨hy', -⟩
  have hεtop : ε ≠ ⊤ := ne_top_of_lt hεδ
  set e := ε.toReal
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal hεtop).symm
  have he : 0 < e := ENNReal.toReal_pos hε.ne' hεtop
  have her : e < r / 2 := by
    rwa [hεe, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hεδ
  have hyy' : dist y' y < e := by
    rwa [mem_eball, hεe, edist_lt_ofReal] at hy'
  -- Move from `y` towards `y'` by the fraction `τ` of the way to a point `z` of `ball y₀ r`.
  set τ : ℝ := 2 * e / r with hτ_def
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ_def, div_le_one hr']; linarith
  set z := y + τ⁻¹ • (y' - y) with hz_def
  have hz : z ∈ ball y₀ r := by
    rw [mem_ball]
    calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle _ _ _
      _ = τ⁻¹ * dist y' y + dist y y₀ := by
          rw [hz_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
            (inv_nonneg.2 hτ.le), ← dist_eq_norm]
      _ < τ⁻¹ * e + r / 2 := by gcongr; exact mem_ball.1 hyV
      _ = r := by rw [hτ_def]; field_simp; ring
  obtain ⟨xz, hxz, hzT⟩ := mem_iUnion₂.1 (h hz)
  refine mem_iUnion₂.2 ⟨x + τ • (xz - x), ?_, ?_⟩
  · have hdist : dist (x + τ • (xz - x)) x < (2 * (K + 1) / r : ℝ≥0) * e := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le, ← dist_eq_norm]
      have : dist xz x < K + 1 := calc
        dist xz x ≤ dist xz x₀ + dist x₀ x := dist_triangle _ _ _
        _ < K + 1 := by
            rw [dist_comm x₀]
            exact add_lt_add_of_le_of_lt (mem_closedBall.1 hxz) (mem_ball.1 hx)
      calc τ * dist xz x < τ * (K + 1) := by gcongr
        _ = (2 * (K + 1) / r : ℝ≥0) * e := by
            push_cast
            rw [hτ_def]
            ring
    rw [mem_eball, hεe, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
      NNReal.zero_le_coe]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hdist
  · have hmem := hcv.add_smul_sub_mem (show (x, y) ∈ {p : E × F | p.2 ∈ T p.1} from hy)
      (show (xz, z) ∈ {p : E × F | p.2 ∈ T p.1} from hzT) ⟨hτ.le, hτ1⟩
    simp only [mem_ofPred_eq, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk] at hmem
    rwa [hz_def, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul,
      add_sub_cancel] at hmem

/-- The Robinson–Ursescu theorem: let `T` have closed convex graph, with `E` complete and `F` a
Baire space, and let `y₀ ∈ T x₀`. Then `T` is metrically regular at `x₀` for `y₀` with some
modulus if and only if `y₀` is an interior point of the range `⋃ x, T x`. -/
theorem mem_interior_range_iff_exists_metricallyRegularAt [CompleteSpace E] [BaireSpace F]
    (hcl : IsClosed {p : E × F | p.2 ∈ T p.1}) (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    (h : y₀ ∈ T x₀) :
    y₀ ∈ interior (⋃ x, T x) ↔ ∃ κ : ℝ≥0, MetricallyRegularAt T x₀ y₀ κ := by
  refine ⟨fun hint => ?_, fun ⟨κ, hκ⟩ => mem_interior_iff_mem_nhds.2 hκ.iUnion_mem_nhds⟩
  obtain ⟨K, ρ, hρ, hK⟩ := exists_ball_subset_closure_biUnion (x₀ := x₀) hcv hint
  have hball : ball y₀ ρ ⊆ ⋃ x ∈ closedBall x₀ K, T x :=
    (interior_maximal hK isOpen_ball).trans
      (interior_closure_biUnion_ball_subset_biUnion_closedBall hcl hcv)
  refine ⟨_, (linearlyOpenAt_of_ball_subset_biUnion hcv h (K := K) (r := ρ.toNNReal)
    (Real.toNNReal_pos.2 hρ) ?_).metricallyRegularAt⟩
  rwa [Real.coe_toNNReal _ (by positivity), NNReal.coe_natCast]

end TauCeti
