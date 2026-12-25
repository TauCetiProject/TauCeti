/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Clarke.Basic
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
import TauCeti.Analysis.Calculus.Clarke.GradientFormula
import TauCeti.Analysis.Calculus.Clarke.SmoothConvex

/-!
# Regular, limiting and horizon subdifferentials

Let `E` be a real seminormed space, `f : E → EReal` and `x` a point at which `f` is finite. A
continuous linear functional `v` is

* a **regular** (Fréchet) subgradient of `f` at `x` when, for every `ε > 0`,
  `f x + v (y - x) - ε ‖y - x‖ ≤ f y` for all `y` near `x`;
* a **limiting** (Mordukhovich) subgradient of `f` at `x` when it is the limit of regular
  subgradients `w n` of `f` at points `u n → x` with `f (u n) → f x`;
* a **horizon** (singular) subgradient of `f` at `x` when it is the limit of `c n • w n`, with
  such `w n` and positive reals `c n → 0`.

All three sets are empty at a point where `f` is infinite.

## Main definitions

* `TauCeti.regularSubdiff f x`, `TauCeti.limitingSubdiff f x`, `TauCeti.horizonSubdiff f x`: the
  sets of regular, limiting and horizon subgradients of `f` at `x`.

## Main results

* `TauCeti.mem_regularSubdiff_iff`, `TauCeti.mem_limitingSubdiff_iff`,
  `TauCeti.mem_horizonSubdiff_iff`: the defining conditions.
* `TauCeti.regularSubdiff_eq_empty_of_eq_bot`, `TauCeti.regularSubdiff_eq_empty_of_eq_top`
  and their limiting and horizon versions show emptiness where `f` is infinite.
* `TauCeti.convex_regularSubdiff` and `TauCeti.isClosed_regularSubdiff`: the regular
  subdifferential is convex and closed.
* `Filter.EventuallyEq.regularSubdiff_eq`, `Filter.EventuallyEq.limitingSubdiff_eq` and
  `Filter.EventuallyEq.horizonSubdiff_eq`: all three sets depend only on `f` near `x`.
* `TauCeti.regularSubdiff_subset_limitingSubdiff`: regular subgradients are limiting ones.
* `TauCeti.mem_limitingSubdiff_iff_mem_closure`, `TauCeti.mem_horizonSubdiff_iff_mem_closure`:
  limiting and horizon subgradients in terms of the closure of a graph; hence
  `TauCeti.isClosed_limitingSubdiff` and `TauCeti.isClosed_horizonSubdiff`.
* `TauCeti.smul_mem_horizonSubdiff`, `TauCeti.zero_mem_horizonSubdiff`: the horizon
  subdifferential is stable under multiplication by nonnegative reals, and contains `0` where there
  is a limiting subgradient.
* `TauCeti.coe_apply_le_liminf_of_mem_regularSubdiff`: a regular subgradient at `x` is bounded above
  in every direction by the lower limit of the one-sided difference quotients at `x`.
* `IsLocalMin.zero_mem_regularSubdiff`, `TauCeti.zero_mem_regularSubdiff_and_limitingSubdiff`:
  Fermat's rule.
* `TauCeti.subdifferential_subset_regularSubdiff`: the subgradients of convex analysis are regular,
  for every `f`. For `f` with convex epigraph, `Convex.regularSubdiff_eq_subdifferential`,
  `Convex.limitingSubdiff_eq_subdifferential` and
  `TauCeti.regularSubdiff_and_limitingSubdiff_eq_subdifferential`: the regular and the limiting
  subdifferential are the subdifferential of convex analysis.
* `TauCeti.regularSubdiff_coe_subset_clarkeSubdiff`,
  `TauCeti.limitingSubdiff_coe_subset_clarkeSubdiff`: for every real function, regular and limiting
  subgradients are generalized gradients in the sense of Clarke.
* `TauCeti.regularSubdiff_coe`: for a real function the regular subdifferential is
  `TauCeti.frechetSubdifferential`.
* `HasFDerivAt.regularSubdiff_eq`, `HasStrictFDerivAt.limitingSubdiff_eq` and
  `TauCeti.regularSubdiff_eq_of_hasFDerivAt_and_limitingSubdiff_eq_of_hasStrictFDerivAt`: the
  derivative is the only regular subgradient at a point of differentiability, and the only limiting
  subgradient at a point of strict differentiability.
* `TauCeti.clarkeSubdiff_eq_convexHull_limitingSubdiff`: in finite dimension, Clarke's generalized
  gradient of a function Lipschitz near `x` is the convex hull of the limiting subdifferential.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Definition 8.3, p. 301, Exercise 8.8(a), p. 304,
  Proposition 8.12, p. 308, Theorem 9.18, p. 362, Theorem 9.61, pp. 403-404, and Theorem 10.1,
  p. 422.
* B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I*, Grundlehren der
  mathematischen Wissenschaften 330, Springer, 2006, Definition 1.77, p. 82.
* F. Clarke, *Functional Analysis, Calculus of Variations and Optimal Control*, GTM 264, Springer,
  2013, Proposition 11.23, p. 238.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
  {v : StrongDual ℝ E}

/-! ### Definitions -/

/-- The **regular (Fréchet) subdifferential** of `f : E → EReal` at `x`: if `f x` is finite, the
continuous linear functionals `v` such that, for every `ε > 0`,
`f x + (v (y - x) - ε * ‖y - x‖) ≤ f y` for all `y` near `x`. It is empty where `f` is infinite. -/
def regularSubdiff (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {v | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    f x + ((v (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y}

/-- The **limiting (Mordukhovich) subdifferential** of `f : E → EReal` at `x`: if `f x` is finite,
the limits of regular subgradients at points `u n → x` with `f (u n) → f x`. It is empty where `f`
is infinite. -/
def limitingSubdiff (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {v | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E,
    (∀ n, w n ∈ regularSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧ Tendsto w atTop (𝓝 v)}

/-- The **horizon (singular) subdifferential** of `f : E → EReal` at `x`: if `f x` is finite, the
limits of `c n • w n`, where `c n > 0` tends to `0` and `w n` is a regular subgradient at a point
`u n`, with `u n → x` and `f (u n) → f x`. It is empty where `f` is infinite. -/
def horizonSubdiff (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {v | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E, ∃ c : ℕ → ℝ,
    (∀ n, 0 < c n ∧ w n ∈ regularSubdiff f (u n)) ∧ Tendsto c atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
      Tendsto (fun n ↦ c n • w n) atTop (𝓝 v)}

/-- The defining condition of a regular subgradient. -/
theorem mem_regularSubdiff_iff :
    v ∈ regularSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      f x + ((v (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y :=
  Iff.rfl

/-- The defining condition of a limiting subgradient. -/
theorem mem_limitingSubdiff_iff :
    v ∈ limitingSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E,
      (∀ n, w n ∈ regularSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧ Tendsto w atTop (𝓝 v) :=
  Iff.rfl

/-- The defining condition of a horizon subgradient. -/
theorem mem_horizonSubdiff_iff :
    v ∈ horizonSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E, ∃ c : ℕ → ℝ,
        (∀ n, 0 < c n ∧ w n ∈ regularSubdiff f (u n)) ∧ Tendsto c atTop (𝓝 0) ∧
          Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
          Tendsto (fun n ↦ c n • w n) atTop (𝓝 v) :=
  Iff.rfl

/-! ### Points where the function is infinite -/

/-- There are no regular subgradients where the function is `⊥`. -/
theorem regularSubdiff_eq_empty_of_eq_bot (h : f x = ⊥) : regularSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ (mem_regularSubdiff_iff.1 hv).1 h

/-- There are no regular subgradients where the function is `⊤`. -/
theorem regularSubdiff_eq_empty_of_eq_top (h : f x = ⊤) : regularSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ (mem_regularSubdiff_iff.1 hv).2.1 h

/-- There are no limiting subgradients where the function is `⊥`. -/
theorem limitingSubdiff_eq_empty_of_eq_bot (h : f x = ⊥) : limitingSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ (mem_limitingSubdiff_iff.1 hv).1 h

/-- There are no limiting subgradients where the function is `⊤`. -/
theorem limitingSubdiff_eq_empty_of_eq_top (h : f x = ⊤) : limitingSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ (mem_limitingSubdiff_iff.1 hv).2.1 h

/-- There are no horizon subgradients where the function is `⊥`. -/
theorem horizonSubdiff_eq_empty_of_eq_bot (h : f x = ⊥) : horizonSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ (mem_horizonSubdiff_iff.1 hv).1 h

/-- There are no horizon subgradients where the function is `⊤`. -/
theorem horizonSubdiff_eq_empty_of_eq_top (h : f x = ⊤) : horizonSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ (mem_horizonSubdiff_iff.1 hv).2.1 h

/-! ### Limits -/

/-- Every regular subgradient is a limiting subgradient. -/
theorem regularSubdiff_subset_limitingSubdiff (f : E → EReal) (x : E) :
    regularSubdiff f x ⊆ limitingSubdiff f x := fun v hv ↦
  have h := mem_regularSubdiff_iff.1 hv
  mem_limitingSubdiff_iff.2 ⟨h.1, h.2.1, fun _ ↦ x, fun _ ↦ v, fun _ ↦ hv,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- At a point where `f` is finite, `v` is a limiting subgradient exactly when `(x, f x, v)` lies
in the closure of the set of all `(u, f u, w)` with `w` a regular subgradient of `f` at `u`. -/
theorem mem_limitingSubdiff_iff_mem_closure :
    v ∈ limitingSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ (x, f x, v) ∈
      closure {p : E × EReal × StrongDual ℝ E | p.2.1 = f p.1 ∧ p.2.2 ∈ regularSubdiff f p.1} := by
  rw [mem_limitingSubdiff_iff, mem_closure_iff_seq_limit]
  refine and_congr_right' (and_congr_right' ⟨?_, ?_⟩)
  · rintro ⟨u, w, hw, hu, hfu, hwv⟩
    exact ⟨fun n ↦ (u n, f (u n), w n), fun n ↦ ⟨rfl, hw n⟩, hu.prodMk_nhds (hfu.prodMk_nhds hwv)⟩
  · rintro ⟨p, hp, hlim⟩
    obtain ⟨hu, hlim⟩ := Prod.tendsto_iff _ _ |>.1 hlim
    obtain ⟨hr, hw⟩ := Prod.tendsto_iff _ _ |>.1 hlim
    exact ⟨fun n ↦ (p n).1, fun n ↦ (p n).2.2, fun n ↦ (hp n).2, hu,
      hr.congr fun n ↦ (hp n).1, hw⟩

/-- At a point where `f` is finite, `v` is a horizon subgradient exactly when `(x, f x, 0, v)` lies
in the closure of the set of all `(u, f u, c, c • w)` with `c > 0` and `w` a regular subgradient of
`f` at `u`. -/
theorem mem_horizonSubdiff_iff_mem_closure :
    v ∈ horizonSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ (x, f x, (0 : ℝ), v) ∈
      closure {p : E × EReal × ℝ × StrongDual ℝ E | p.2.1 = f p.1 ∧ 0 < p.2.2.1 ∧
        ∃ w ∈ regularSubdiff f p.1, p.2.2.2 = p.2.2.1 • w} := by
  rw [mem_horizonSubdiff_iff, mem_closure_iff_seq_limit]
  refine and_congr_right' (and_congr_right' ⟨?_, ?_⟩)
  · rintro ⟨u, w, c, hw, hc, hu, hfu, hwv⟩
    exact ⟨fun n ↦ (u n, f (u n), c n, c n • w n), fun n ↦ ⟨rfl, (hw n).1, w n, (hw n).2, rfl⟩,
      hu.prodMk_nhds (hfu.prodMk_nhds (hc.prodMk_nhds hwv))⟩
  · rintro ⟨p, hp, hlim⟩
    obtain ⟨hu, hlim⟩ := Prod.tendsto_iff _ _ |>.1 hlim
    obtain ⟨hr, hlim⟩ := Prod.tendsto_iff _ _ |>.1 hlim
    obtain ⟨hc, hv⟩ := Prod.tendsto_iff _ _ |>.1 hlim
    choose hfp hpos w hw hpw using hp
    exact ⟨fun n ↦ (p n).1, w, fun n ↦ (p n).2.2.1, fun n ↦ ⟨hpos n, hw n⟩, hc, hu,
      hr.congr hfp, hv.congr hpw⟩

/-- The regular subdifferential is convex. -/
theorem convex_regularSubdiff (f : E → EReal) (x : E) : Convex ℝ (regularSubdiff f x) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hb₀, ht, hp⟩ := mem_regularSubdiff_iff.1 hp
  refine mem_regularSubdiff_iff.2 ⟨hb₀, ht, fun ε hε ↦ ?_⟩
  filter_upwards [hp ε hε, (mem_regularSubdiff_iff.1 hq).2.2 ε hε] with y hy hz
  have hle : (a • p + b • q) (y - x) ≤ max (p (y - x)) (q (y - x)) := by
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  rcases le_max_iff.mp hle with h | h
  · exact (add_le_add_right (EReal.coe_le_coe_iff.2 (sub_le_sub_right h _)) _).trans hy
  · exact (add_le_add_right (EReal.coe_le_coe_iff.2 (sub_le_sub_right h _)) _).trans hz

/-- The regular subdifferential is closed in the norm topology of the dual. -/
theorem isClosed_regularSubdiff (f : E → EReal) (x : E) : IsClosed (regularSubdiff f x) := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  have happrox := Metric.mem_closure_iff.1 hp
  obtain ⟨q, hq, -⟩ := happrox 1 one_pos
  obtain ⟨hb, ht, -⟩ := mem_regularSubdiff_iff.1 hq
  refine mem_regularSubdiff_iff.2 ⟨hb, ht, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hpr⟩ := happrox (ε / 2) (half_pos hε)
  filter_upwards [(mem_regularSubdiff_iff.1 hr).2.2 _ (half_pos hε)] with y hy
  have h : (p - r) (y - x) ≤ ε / 2 * ‖y - x‖ := by
    rw [dist_eq_norm] at hpr
    exact (le_abs_self _).trans (((p - r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hpr.le (norm_nonneg _)))
  rw [sub_apply] at h
  refine le_trans (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _) hy
  linarith

/-! ### Locality -/

/-- The regular subdifferential depends only on the function near the point. -/
theorem _root_.Filter.EventuallyEq.regularSubdiff_eq {g : E → EReal} (h : f =ᶠ[𝓝 x] g) :
    regularSubdiff f x = regularSubdiff g x := by
  ext v
  rw [mem_regularSubdiff_iff, mem_regularSubdiff_iff, h.eq_of_nhds]
  refine and_congr_right' (and_congr_right' (forall_congr' fun ε ↦
    forall_congr' fun _ ↦ eventually_congr ?_))
  filter_upwards [h] with y hy
  rw [hy]

/-- The limiting subdifferential depends only on the function near the point. -/
theorem _root_.Filter.EventuallyEq.limitingSubdiff_eq {g : E → EReal} (h : f =ᶠ[𝓝 x] g) :
    limitingSubdiff f x = limitingSubdiff g x := by
  ext v
  rw [mem_limitingSubdiff_iff_mem_closure, mem_limitingSubdiff_iff_mem_closure,
    h.eq_of_nhds, mem_closure_iff_frequently, mem_closure_iff_frequently]
  refine and_congr_right' (and_congr_right' (frequently_congr ?_))
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually h.eventuallyEq_nhds] with p hp
  simp only [hp.eq_of_nhds, hp.regularSubdiff_eq]

/-- The horizon subdifferential depends only on the function near the point. -/
theorem _root_.Filter.EventuallyEq.horizonSubdiff_eq {g : E → EReal} (h : f =ᶠ[𝓝 x] g) :
    horizonSubdiff f x = horizonSubdiff g x := by
  ext v
  rw [mem_horizonSubdiff_iff_mem_closure, mem_horizonSubdiff_iff_mem_closure,
    h.eq_of_nhds, mem_closure_iff_frequently, mem_closure_iff_frequently]
  refine and_congr_right' (and_congr_right' (frequently_congr ?_))
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually h.eventuallyEq_nhds] with p hp
  simp only [hp.eq_of_nhds, hp.regularSubdiff_eq]

/-- The limiting subdifferential is closed in the norm topology of the dual. -/
theorem isClosed_limitingSubdiff (f : E → EReal) (x : E) : IsClosed (limitingSubdiff f x) := by
  rw [← ofPred_mem_eq (s := limitingSubdiff f x)]
  simp only [mem_limitingSubdiff_iff_mem_closure]
  exact isClosed_const.and <| isClosed_const.and <|
    isClosed_closure.preimage (by fun_prop : Continuous fun v : StrongDual ℝ E ↦ (x, f x, v))

/-- The horizon subdifferential is closed in the norm topology of the dual. -/
theorem isClosed_horizonSubdiff (f : E → EReal) (x : E) : IsClosed (horizonSubdiff f x) := by
  rw [← ofPred_mem_eq (s := horizonSubdiff f x)]
  simp only [mem_horizonSubdiff_iff_mem_closure]
  exact isClosed_const.and <| isClosed_const.and <| isClosed_closure.preimage
    (by fun_prop : Continuous fun v : StrongDual ℝ E ↦ (x, f x, (0 : ℝ), v))

/-- The horizon subdifferential is stable under multiplication by nonnegative reals. -/
theorem smul_mem_horizonSubdiff {a : ℝ} (ha : 0 ≤ a) (hv : v ∈ horizonSubdiff f x) :
    a • v ∈ horizonSubdiff f x := by
  obtain ⟨hb, ht, u, w, c, hw, hc, hu, hfu, hwv⟩ := mem_horizonSubdiff_iff.1 hv
  -- The factors `(a + c n) * c n` are positive also for `a = 0`.
  have hac : Tendsto (fun n ↦ a + c n) atTop (𝓝 a) := by simpa using hc.const_add a
  refine mem_horizonSubdiff_iff.2 ⟨hb, ht, u, w, fun n ↦ (a + c n) * c n,
    fun n ↦ ⟨mul_pos (add_pos_of_nonneg_of_pos ha (hw n).1) (hw n).1, (hw n).2⟩,
    by simpa using hac.mul hc, hu, hfu, ?_⟩
  simpa only [mul_smul] using hac.smul hwv

/-- Where `f` has a limiting subgradient, `0` is a horizon subgradient. -/
theorem zero_mem_horizonSubdiff (h : (limitingSubdiff f x).Nonempty) :
    0 ∈ horizonSubdiff f x := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨hb, ht, u, w, hw, hu, hfu, hwv⟩ := mem_limitingSubdiff_iff.1 hv
  have hc := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact mem_horizonSubdiff_iff.2 ⟨hb, ht, u, w, fun n ↦ 1 / ((n : ℝ) + 1),
    fun n ↦ ⟨Nat.one_div_pos_of_nat, hw n⟩, hc, hu, hfu, by simpa using hc.smul hwv⟩

/-! ### Directional difference quotients -/

/-- A regular subgradient `v` of `f` at `x` satisfies
`v d ≤ liminf_{t ↓ 0} t⁻¹ * (f (x + t • d) - f x)` in every direction `d`. -/
theorem coe_apply_le_liminf_of_mem_regularSubdiff (hv : v ∈ regularSubdiff f x) (d : E) :
    ((v d : ℝ) : EReal) ≤
      liminf (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - f x)) (𝓝[>] 0) := by
  obtain ⟨hb, ht, h⟩ := mem_regularSubdiff_iff.1 hv
  have hray : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ x + t • d).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  -- The lower limit is at least `v d - ε * ‖d‖` for every `ε > 0`; then `ε → 0`.
  have hlim : Tendsto (fun ε : ℝ ↦ ((v d - ε * ‖d‖ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (v d : ℝ)) :=
    (continuous_coe_real_ereal.tendsto _).comp <|
      ((by fun_prop : Continuous fun ε : ℝ ↦ v d - ε * ‖d‖).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦
    le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hray.eventually (h ε hε), self_mem_nhdsWithin] with t hle ht₀
  rw [mem_Ioi] at ht₀
  rw [← EReal.coe_mul_le_iff_le_coe_inv_mul ht₀,
    EReal.le_sub_iff_add_le (.inl hb) (.inl ht), add_comm, ← EReal.coe_mul]
  convert hle using 3
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht₀.le]
  ring

/-! ### Fermat's rule -/

/-- **Fermat's rule.** At a local minimum where `f` is finite, `0` is a regular subgradient. -/
theorem _root_.IsLocalMin.zero_mem_regularSubdiff (h : IsLocalMin f x) (hb : f x ≠ ⊥)
    (ht : f x ≠ ⊤) : 0 ∈ regularSubdiff f x := by
  refine mem_regularSubdiff_iff.2 ⟨hb, ht, fun ε hε ↦ h.mono fun y hy ↦ ?_⟩
  refine (add_le_of_nonpos_right ?_).trans hy
  rw [zero_apply, zero_sub, EReal.coe_nonpos, neg_nonpos]
  positivity

/-- **Fermat's rule.** At a local minimum where `f` is finite, `0` is a regular and a limiting
subgradient. -/
theorem zero_mem_regularSubdiff_and_limitingSubdiff (hb : f x ≠ ⊥) (ht : f x ≠ ⊤)
    (h : IsLocalMin f x) : 0 ∈ regularSubdiff f x ∧ 0 ∈ limitingSubdiff f x :=
  have h₀ := h.zero_mem_regularSubdiff hb ht
  ⟨h₀, regularSubdiff_subset_limitingSubdiff f x h₀⟩

/-! ### Convex functions -/

/-- A subgradient in the sense of convex analysis is a regular subgradient, for every `f`. -/
theorem subdifferential_subset_regularSubdiff (f : E → EReal) (x : E) :
    subdifferential (topDualPairing ℝ E).flip f x ⊆ regularSubdiff f x := by
  intro v hv
  obtain ⟨hb, ht, h⟩ := (mem_subdifferential_iff _).1 hv
  refine mem_regularSubdiff_iff.2 ⟨hb, ht, fun ε hε ↦ .of_forall fun y ↦ le_trans ?_ (h y)⟩
  gcongr
  rw [LinearMap.flip_apply, topDualPairing_apply]
  exact sub_le_self _ (by positivity)

/-- For a function with convex epigraph the regular subgradients are the subgradients of convex
analysis. -/
theorem _root_.Convex.regularSubdiff_eq_subdifferential
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x : E) :
    regularSubdiff f x = subdifferential (topDualPairing ℝ E).flip f x := by
  refine Subset.antisymm (fun v hv ↦ ?_) (subdifferential_subset_regularSubdiff f x)
  refine (mem_subdifferential_iff_forall_le_dirDeriv _).2 fun d ↦ ?_
  rw [LinearMap.flip_apply, topDualPairing_apply, ← (hf.tendsto_dirDeriv x d).liminf_eq]
  exact coe_apply_le_liminf_of_mem_regularSubdiff hv d

/-- For a function with convex epigraph the limiting subgradients are the subgradients of convex
analysis. -/
theorem _root_.Convex.limitingSubdiff_eq_subdifferential
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x : E) :
    limitingSubdiff f x = subdifferential (topDualPairing ℝ E).flip f x := by
  refine Subset.antisymm (fun v hv ↦ ?_)
    (hf.regularSubdiff_eq_subdifferential x ▸ regularSubdiff_subset_limitingSubdiff f x)
  obtain ⟨hb, ht, u, w, hw, hu, hfu, hwv⟩ := mem_limitingSubdiff_iff.1 hv
  refine (mem_subdifferential_iff _).2 ⟨hb, ht, fun y ↦ ?_⟩
  have hlin : Tendsto (fun n ↦ ((w n (y - u n) : ℝ) : EReal)) atTop (𝓝 (v (y - x) : ℝ)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((isBoundedBilinearMap_apply.continuous.tendsto (v, y - x)).comp
        (hwv.prodMk_nhds (hu.const_sub y)))
  refine le_of_tendsto' ((EReal.continuousAt_add (p := (f x, ((v (y - x) : ℝ) : EReal)))
    (.inl ht) (.inl hb)).tendsto.comp (hfu.prodMk_nhds hlin)) fun n ↦ ?_
  have hn := hw n
  rw [hf.regularSubdiff_eq_subdifferential] at hn
  exact add_le_of_mem_subdifferential _ hn y

/-- For a function with convex epigraph, the regular and the limiting subdifferential are both the
subdifferential of convex analysis. At a point where `f` is infinite all three are empty. -/
theorem regularSubdiff_and_limitingSubdiff_eq_subdifferential
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    regularSubdiff f x = subdifferential (topDualPairing ℝ E).flip f x ∧
      limitingSubdiff f x = subdifferential (topDualPairing ℝ E).flip f x :=
  ⟨hf.regularSubdiff_eq_subdifferential x, hf.limitingSubdiff_eq_subdifferential x⟩

/-! ### Comparison with Clarke's generalized gradient -/

/-- A regular subgradient of a real function is a generalized gradient in the sense of Clarke. -/
theorem regularSubdiff_coe_subset_clarkeSubdiff (f : E → ℝ) (x : E) :
    regularSubdiff (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdiff f x := by
  intro v hv
  refine mem_clarkeSubdiff_iff.2 fun d ↦ ?_
  refine (coe_apply_le_liminf_of_mem_regularSubdiff hv d).trans <|
    (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans ?_
  simpa only [← EReal.coe_sub, ← EReal.coe_mul, div_eq_inv_mul] using
    limsup_slope_le_clarkeDirDeriv (f := f) (x := x) (v := d)

/-- A limiting subgradient of a real function is a generalized gradient in the sense of Clarke. -/
theorem limitingSubdiff_coe_subset_clarkeSubdiff (f : E → ℝ) (x : E) :
    limitingSubdiff (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdiff f x := by
  intro v hv
  obtain ⟨-, -, u, w, hw, hu, -, hwv⟩ := mem_limitingSubdiff_iff.1 hv
  exact (isClosed_setOf_mem_clarkeSubdiff f).mem_of_tendsto (hu.prodMk_nhds hwv)
    (.of_forall fun n ↦ regularSubdiff_coe_subset_clarkeSubdiff f (u n) (hw n))

end Seminormed

/-! ### Differentiable and Lipschitz functions -/

section Real

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
  {f' : StrongDual ℝ E} {x : E}

/-- The regular subdifferential of a real function is its Fréchet subdifferential. -/
@[simp]
theorem regularSubdiff_coe (f : E → ℝ) (x : E) :
    regularSubdiff (fun y ↦ (f y : EReal)) x = frechetSubdifferential f x := by
  ext v
  simp only [mem_regularSubdiff_iff, mem_frechetSubdifferential_iff, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_sub_assoc]

/-- If `f` has derivative `f'` at `x`, then `f'` is its only regular subgradient at `x`. -/
theorem _root_.HasFDerivAt.regularSubdiff_eq (hf : HasFDerivAt f f' x) :
    regularSubdiff (fun y ↦ (f y : EReal)) x = {f'} := by
  rw [regularSubdiff_coe, hf.frechetSubdifferential_eq]

/-- If `f` has strict derivative `f'` at `x`, then `f'` is its only limiting subgradient at `x`. -/
theorem _root_.HasStrictFDerivAt.limitingSubdiff_eq (hf : HasStrictFDerivAt f f' x) :
    limitingSubdiff (fun y ↦ (f y : EReal)) x = {f'} :=
  (hf.clarkeSubdiff_eq ▸ limitingSubdiff_coe_subset_clarkeSubdiff f x).antisymm
    (hf.hasFDerivAt.regularSubdiff_eq ▸ regularSubdiff_subset_limitingSubdiff _ x)

/-- The regular subdifferential of a function with derivative `f'` at `x` is `{f'}`, and the
limiting subdifferential of a function with strict derivative `f'` at `x` is `{f'}`. -/
theorem regularSubdiff_eq_of_hasFDerivAt_and_limitingSubdiff_eq_of_hasStrictFDerivAt :
    (HasFDerivAt f f' x → regularSubdiff (fun y ↦ (f y : EReal)) x = {f'}) ∧
      (HasStrictFDerivAt f f' x → limitingSubdiff (fun y ↦ (f y : EReal)) x = {f'}) :=
  ⟨HasFDerivAt.regularSubdiff_eq, HasStrictFDerivAt.limitingSubdiff_eq⟩

/-- The inclusion of Clarke's gradient in the convex hull of the limiting subdifferential, in a
normed space. -/
private theorem clarkeSubdiff_subset_convexHull_limitingSubdiff_of_normed {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : F → ℝ} {z : F}
    (hg : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K g U) :
    clarkeSubdiff g z ⊆ convexHull ℝ (limitingSubdiff (fun y ↦ (g y : EReal)) z) := by
  borelize F
  rw [clarkeSubdiff_eq_convexHull_limits MeasureTheory.Measure.addHaar hg
    MeasureTheory.measure_empty]
  obtain ⟨K, U, hU, hK⟩ := hg
  refine convexHull_mono fun ζ ⟨u, hu, hdiff, hζ⟩ ↦ mem_limitingSubdiff_iff.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun n ↦ fderiv ℝ g (u n), fun n ↦ ?_, hu, ?_, hζ⟩
  · rw [(hdiff n).2.hasFDerivAt.regularSubdiff_eq]
    exact mem_singleton _
  · exact (continuous_coe_real_ereal.tendsto _).comp
      ((hK.continuousOn.continuousAt hU).tendsto.comp hu)

open SeparationQuotient in
/-- A generalized gradient of `f` at `x` restricts to one on a linear section of the separation
quotient, for `f` that factors through the quotient near `x`. -/
private theorem comp_outCLM_mem_clarkeSubdiff (hf : ∀ᶠ y in 𝓝 x, f (outCLM ℝ E (mk y)) = f y)
    (hf' : f' ∈ clarkeSubdiff f x) :
    f' ∘L outCLM ℝ E ∈ clarkeSubdiff (f ∘ outCLM ℝ E) (mk x) := by
  refine mem_clarkeSubdiff_iff.2 fun d ↦ (mem_clarkeSubdiff_iff.1 hf' (outCLM ℝ E d)).trans ?_
  have hadd : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • outCLM ℝ E d) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x) := by
    refine Tendsto.mono_left ?_ (prod_mono le_rfl nhdsWithin_le_nhds)
    rw [← nhds_prod_eq]
    exact (by fun_prop : Continuous fun p : E × ℝ ↦ p.1 + p.2 • outCLM ℝ E d).tendsto' _ _
      (by simp)
  have hmk : Tendsto (fun p : E × ℝ ↦ (mk p.1, p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (mk x) ×ˢ 𝓝[>] 0) :=
    (continuous_mk.tendsto x).prodMap tendsto_id
  -- The difference quotients of `f` near `x` are those of `f ∘ outCLM ℝ E` near `mk x`.
  let Q : SeparationQuotient E × ℝ → EReal := fun p ↦
    (((f (outCLM ℝ E (p.1 + p.2 • d)) - f (outCLM ℝ E p.1)) / p.2 : ℝ) : EReal)
  have hQ : (fun p : E × ℝ ↦ (((f (p.1 + p.2 • outCLM ℝ E d) - f p.1) / p.2 : ℝ) : EReal))
      =ᶠ[𝓝 x ×ˢ 𝓝[>] 0] fun p ↦ Q (mk p.1, p.2) := by
    filter_upwards [hadd.eventually hf, hf.prod_inl _] with p hp hp'
    simp only [Q, ← hp, ← hp', mk_add, mk_smul, mk_outCLM, map_add, map_smul]
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def, limsup_congr hQ]
  exact hmk.limsup_comp_le_limsup (u := Q)

open SeparationQuotient in
/-- A limiting subgradient on a linear section of the separation quotient extends to a limiting
subgradient of `f` at `x`, for `f` that factors through the quotient near `x`. -/
private theorem comp_mkCLM_mem_limitingSubdiff (hf : ∀ᶠ y in 𝓝 x, f (outCLM ℝ E (mk y)) = f y)
    {w : StrongDual ℝ (SeparationQuotient E)}
    (hw : w ∈ limitingSubdiff (fun z ↦ (f (outCLM ℝ E z) : EReal)) (mk x)) :
    w ∘L mkCLM ℝ E ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x := by
  obtain ⟨-, -, u, v, hv, hu, hfu, hvw⟩ := mem_limitingSubdiff_iff.1 hw
  have hlocal : (fun y ↦ (f (outCLM ℝ E (mk y)) : EReal)) =ᶠ[𝓝 x] fun y ↦ (f y : EReal) :=
    hf.mono fun _ hy ↦ congrArg _ hy
  rw [← hlocal.limitingSubdiff_eq]
  have hu' : Tendsto (fun n ↦ outCLM ℝ E (u n)) atTop (𝓝 x) := by
    rw [← (mk_eq_mk.1 (mk_outCLM ℝ (mk x))).nhds_eq]
    exact ((outCLM ℝ E).continuous.tendsto _).comp hu
  refine mem_limitingSubdiff_iff_mem_closure.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    mem_closure_of_tendsto (hu'.prodMk_nhds (hfu.prodMk_nhds
      (((by fun_prop : Continuous fun l : StrongDual ℝ (SeparationQuotient E) ↦
        l ∘L mkCLM ℝ E).tendsto w).comp hvw))) ?_⟩
  filter_upwards with n
  refine ⟨by simp, mem_regularSubdiff_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩⟩
  have hmk : Tendsto mk (𝓝 (outCLM ℝ E (u n))) (𝓝 (u n)) :=
    continuous_mk.tendsto' _ _ (mk_outCLM ℝ _)
  filter_upwards [hmk.eventually ((mem_regularSubdiff_iff.1 (hv n)).2.2 ε hε)] with y hle
  have hnorm : ‖y - outCLM ℝ E (u n)‖ = ‖mk y - u n‖ := by
    rw [← norm_mk, mk_sub, mk_outCLM]
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, mkCLM_apply, mk_sub,
    mk_outCLM, hnorm] using hle

open SeparationQuotient in
/-- For `f` Lipschitz on a neighbourhood of `x` in a finite-dimensional space, Clarke's generalized
gradient of `f` at `x` is the convex hull of the limiting subdifferential. -/
theorem clarkeSubdiff_eq_convexHull_limitingSubdiff [FiniteDimensional ℝ E]
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) :
    clarkeSubdiff f x = convexHull ℝ (limitingSubdiff (fun y ↦ (f y : EReal)) x) := by
  refine Subset.antisymm (fun ζ hζ ↦ ?_)
    (convexHull_min (limitingSubdiff_coe_subset_clarkeSubdiff f x) (convex_clarkeSubdiff f x))
  -- Near `x`, `f` factors through the separation quotient, which is a normed space.
  have hmk (y : E) : Inseparable (outCLM ℝ E (mk y)) y := mk_eq_mk.1 (mk_outCLM ℝ (mk y))
  obtain ⟨K, U, hU, hK⟩ := hf
  have hfg : ∀ᶠ y in 𝓝 x, f (outCLM ℝ E (mk y)) = f y := by
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
    have hy' : outCLM ℝ E (mk y) ∈ U := mem_of_mem_nhds ((hmk y).nhds_eq ▸ hy)
    refine eq_of_edist_eq_zero <| nonpos_iff_eq_zero.1 <|
      (hK hy' (mem_of_mem_nhds hy)).trans_eq ?_
    rw [(hmk y).edist_eq_zero, mul_zero]
  have hg : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (mk x : SeparationQuotient E),
      LipschitzOnWith K (f ∘ outCLM ℝ E) U :=
    ⟨_, _, (outCLM ℝ E).continuous.continuousAt ((hmk x).nhds_eq ▸ hU),
      hK.comp (outCLM ℝ E).lipschitzWith.lipschitzOnWith (mapsTo_preimage _ _)⟩
  have : FiniteDimensional ℝ (SeparationQuotient E) :=
    .of_surjective (mkCLM ℝ E).toLinearMap surjective_mk
  have hζ' := clarkeSubdiff_subset_convexHull_limitingSubdiff_of_normed hg
    (comp_outCLM_mem_clarkeSubdiff hfg hζ)
  -- Pull back along the quotient map.
  let L : StrongDual ℝ (SeparationQuotient E) →ₗ[ℝ] StrongDual ℝ E :=
    ((ContinuousLinearMap.compL ℝ E (SeparationQuotient E) ℝ).flip (mkCLM ℝ E)).toLinearMap
  have hL (w) : L w = w ∘L mkCLM ℝ E := by
    simp [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have him := mem_image_of_mem L hζ'
  rw [LinearMap.image_convexHull, hL] at him
  have hζq : ζ = (ζ ∘L outCLM ℝ E) ∘L mkCLM ℝ E := by
    ext y
    simpa only [ContinuousLinearMap.comp_apply, mkCLM_apply] using
      ((hmk y).map ζ.continuous).eq.symm
  rw [hζq]
  refine convexHull_mono (image_subset_iff.2 fun w hw ↦ ?_) him
  rw [mem_preimage, hL]
  exact comp_mkCLM_mem_limitingSubdiff hfg hw

end Real

end TauCeti
