/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Convex.InfimalConvolution
public import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Subgradients and Lipschitz bounds

Subgradients of an `L`-Lipschitz real function have norm at most `L`
(`LipschitzWith.norm_le_of_forall_add_inner_le`). Conversely, a real convex function on a
finite-dimensional real inner product space agrees on any compact set `K` with a globally
Lipschitz convex minorant which keeps every subgradient at the points of `K`
(`ConvexOn.exists_convexOn_lipschitzWith_le`). For an extended-real `f`, the `k`-Lipschitz
regularization `infConv f (fun z => k * ‖z‖)` agrees with `f` at every point where `f` has a
subgradient of norm at most `k`, and keeps those subgradients
(`TauCeti.infConv_mul_norm_eq_of_mem_subdifferential` and
`TauCeti.mem_subdifferential_infConv_mul_norm`). These are tools for building transport plans out
of subgradients of convex functions, and for replacing an extended-real convex function by a
real-valued one near its points of non-differentiability.

## Main statements

* `LipschitzWith.norm_le_of_forall_add_inner_le` — subgradients of an `L`-Lipschitz function have
  norm at most `L`;
* `ConvexOn.exists_convexOn_lipschitzWith_le` — a Lipschitz convex minorant agreeing with a convex
  function on a compact set and keeping its subgradients there;
* `TauCeti.le_infConv_mul_norm`, `TauCeti.infConv_mul_norm_eq_of_mem_subdifferential` and
  `TauCeti.mem_subdifferential_infConv_mul_norm` — the `k`-Lipschitz regularization keeps the
  affine minorants, values and subgradients of slope at most `k`;
* `TauCeti.infConv_mul_norm_ne_top`, `TauCeti.infConv_mul_norm_ne_bot`,
  `TauCeti.convexOn_toReal_infConv_mul_norm` and `TauCeti.toReal_infConv_mul_norm_add_inner_le` —
  the `k`-Lipschitz regularization is finite, its real representative is convex on `E`, and it
  keeps the subgradients of slope at most `k`;
* `TauCeti.lipschitzWith_toReal_infConv_mul_norm` — the real representative of the `K`-Lipschitz
  regularization is `K`-Lipschitz, for every function `f`;
* `TauCeti.infConv_mul_norm_add_mul_infDist_le` — raising the slope `k` by `t` raises the
  regularization at `y` by at least `t` times the distance from `y` to the effective domain.
-/

public section

namespace TauCeti

open Set Metric
open scoped NNReal

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Subgradients of Lipschitz functions are bounded by the Lipschitz constant.** If `u` is
`L`-Lipschitz and `p` is a subgradient of `u` at `x`, then `‖p‖ ≤ L`. -/
theorem _root_.LipschitzWith.norm_le_of_forall_add_inner_le {u : E → ℝ} {L : ℝ≥0}
    (hu : LipschitzWith L u) {x p : E} (hp : ∀ y, u x + inner ℝ (y - x) p ≤ u y) : ‖p‖ ≤ L := by
  -- Test the subgradient inequality at `x + p`.
  have h := hp (x + p)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
  have hL : u (x + p) - u x ≤ L * ‖p‖ := by
    simpa [dist_eq_norm] using (abs_le.1 (hu.dist_le_mul (x + p) x)).2
  rcases (norm_nonneg p).eq_or_lt with hp0 | hp0
  · rw [← hp0]
    exact L.coe_nonneg
  · nlinarith

end Seminormed

section LipschitzMinorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lipschitz convex minorants.** A real convex function `u` on a finite-dimensional real inner
product space agrees on a compact set `K` with a globally Lipschitz convex function `v ≤ u`.
Moreover every subgradient of `u` at a point of `K` is a subgradient of `v` at that point. -/
theorem _root_.ConvexOn.exists_convexOn_lipschitzWith_le {u : E → ℝ} (hu : ConvexOn ℝ univ u)
    {K : Set E} (hK : IsCompact K) :
    ∃ (v : E → ℝ) (L : ℝ≥0), ConvexOn ℝ univ v ∧ LipschitzWith L v ∧ (∀ x, v x ≤ u x) ∧
      EqOn v u K ∧
      ∀ x ∈ K, ∀ p, (∀ y, u x + inner ℝ (y - x) p ≤ u y) → ∀ y, v x + inner ℝ (y - x) p ≤ v y := by
  have hsub (x : E) : ∃ p : E, ∀ y, u x + inner ℝ (y - x) p ≤ u y :=
    (hu.exists_forall_add_inner_le isOpen_univ (mem_univ x)).imp fun _ hp y => hp y (mem_univ y)
  -- The affine minorants touching `u` at the points of `insert 0 K`, a nonempty compact set.
  set K' := insert 0 K
  have hK' : IsCompact K' := hK.insert 0
  let ι := {q : E × E // q.1 ∈ K' ∧ ∀ y, u q.1 + inner ℝ (y - q.1) q.2 ≤ u y}
  have : Nonempty ι := ⟨⟨(0, (hsub 0).choose), mem_insert 0 K, (hsub 0).choose_spec⟩⟩
  let a : ι → E → ℝ := fun q y => u q.val.1 + inner ℝ (y - q.val.1) q.val.2
  -- Their slopes are bounded by `2 * M`, for a bound `M` of `|u|` on a thickening of `K'`.
  obtain ⟨M, hM⟩ := (hK'.cthickening (r := 1)).exists_bound_of_continuousOn
    (continuousOn_univ.1 (hu.continuousOn isOpen_univ)).continuousOn
  have hslope (q : ι) : ‖q.val.2‖ ≤ 2 * M := by
    simpa only [one_mul] using mul_norm_le_of_forall_add_inner_le zero_le_one (subset_univ _)
      (fun z hz => by simpa using hM z (closedBall_subset_cthickening q.prop.1 1 hz))
      (fun y _ => q.prop.2 y)
  have hbdd (y : E) : BddAbove (range fun q => a q y) := ⟨u y, by
    rintro _ ⟨q, rfl⟩
    exact q.prop.2 y⟩
  let v : E → ℝ := fun y => ⨆ q, a q y
  have hle (q : ι) (y : E) : a q y ≤ v y := le_ciSup (hbdd y) q
  have hvu (y : E) : v y ≤ u y := ciSup_le fun q => q.prop.2 y
  have heq : EqOn v u K := fun x hx => le_antisymm (hvu x) (by
    simpa [a] using hle ⟨(x, (hsub x).choose), mem_insert_of_mem 0 hx, (hsub x).choose_spec⟩ x)
  refine ⟨v, (2 * M).toNNReal, ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩, ?_, hvu, heq,
    fun x hx p hp y => ?_⟩
  · -- Each affine minorant is affine, so a convex combination of values bounds it.
    refine ciSup_le fun q => ?_
    have hq : a q (s • x + t • y) = s * a q x + t * a q y := by
      have hxy : s • x + t • y - q.val.1 = s • (x - q.val.1) + t • (y - q.val.1) := by
        conv_lhs => rw [← one_smul ℝ q.val.1, ← hst, add_smul]
        rw [smul_sub, smul_sub]
        abel
      simp only [a, hxy, inner_add_left, real_inner_smul_left]
      linear_combination (-u q.val.1) * hst
    rw [hq, smul_eq_mul, smul_eq_mul]
    gcongr <;> exact hle q _
  · refine LipschitzWith.of_le_add_mul _ fun x y => ciSup_le fun q => ?_
    have hq : a q x = a q y + inner ℝ (x - y) q.val.2 := by
      simp only [a, add_assoc, ← inner_add_left, sub_add_sub_cancel']
    rw [hq, dist_eq_norm]
    have hinner := (real_inner_le_norm (x - y) q.val.2).trans
      (mul_le_mul_of_nonneg_left ((hslope q).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))
    linarith [hle q y]
  · rw [heq hx]
    exact hle ⟨(x, p), mem_insert_of_mem 0 hx, hp⟩ y

end LipschitzMinorant

section LipschitzRegularizationSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Raising the slope of the Lipschitz regularization `infConv f (fun z ↦ k * ‖z‖)` from `k` to
`k + t` raises its value at `y` by at least `t` times the distance from `y` to the effective domain
of `f`. -/
theorem infConv_mul_norm_add_mul_infDist_le (f : E → EReal) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    infConv f (fun z ↦ ((k * ‖z‖ : ℝ) : EReal)) y + ((t * infDist y {x | f x ≠ ⊤} : ℝ) : EReal) ≤
      infConv f (fun z ↦ (((k + t) * ‖z‖ : ℝ) : EReal)) y := by
  refine le_infConv_iff.2 fun z ↦ ?_
  by_cases hz : f z = ⊤
  · rw [hz, EReal.top_add_coe]
    exact le_top
  have hd : infDist y {x | f x ≠ ⊤} ≤ ‖y - z‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hz
  calc infConv f (fun z ↦ ((k * ‖z‖ : ℝ) : EReal)) y + ((t * infDist y {x | f x ≠ ⊤} : ℝ) : EReal)
      ≤ f z + ((k * ‖y - z‖ : ℝ) : EReal) + ((t * ‖y - z‖ : ℝ) : EReal) := by
        gcongr
        exact infConv_le_add_sub f _ y z
    _ = f z + (((k + t) * ‖y - z‖ : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add, add_mul]

/-- The Lipschitz regularization `infConv f (fun z ↦ K * ‖z‖)` changes by at most `K * ‖x - y‖`
from `y` to `x`. -/
theorem infConv_mul_norm_le_add_mul_norm_sub (f : E → EReal) (K : ℝ≥0) (x y : E) :
    infConv f (fun z ↦ ((K * ‖z‖ : ℝ) : EReal)) x ≤
      infConv f (fun z ↦ ((K * ‖z‖ : ℝ) : EReal)) y + ((K * ‖x - y‖ : ℝ) : EReal) := by
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  refine le_infConv_iff.2 fun z ↦ ?_
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), add_assoc,
    ← EReal.coe_add]
  refine (infConv_le_add_sub f _ x z).trans ?_
  gcongr
  rw [← mul_add]
  gcongr
  linarith [norm_sub_le_norm_sub_add_norm_sub x y z]

/-- The real representative of the Lipschitz regularization `infConv f (fun z ↦ K * ‖z‖)` is
`K`-Lipschitz, for every extended-real function `f`. -/
theorem lipschitzWith_toReal_infConv_mul_norm (f : E → EReal) (K : ℝ≥0) :
    LipschitzWith K fun y ↦ (infConv f (fun z ↦ ((K * ‖z‖ : ℝ) : EReal)) y).toReal := by
  refine LipschitzWith.of_le_add_mul K fun x y ↦ ?_
  have hxy := infConv_mul_norm_le_add_mul_norm_sub f K x y
  have hyx := infConv_mul_norm_le_add_mul_norm_sub f K y x
  have hc : 0 ≤ K * ‖x - y‖ := by positivity
  rw [dist_eq_norm]
  rw [norm_sub_rev y x] at hyx
  generalize (K : ℝ) * ‖x - y‖ = c at hxy hyx hc ⊢
  generalize infConv f (fun z ↦ ((K * ‖z‖ : ℝ) : EReal)) x = a at hxy hyx ⊢
  generalize infConv f (fun z ↦ ((K * ‖z‖ : ℝ) : EReal)) y = b at hxy hyx ⊢
  -- The two values differ by a finite amount, so they are both `⊥`, both `⊤` or both real.
  induction b with
  | bot =>
    have ha : a = ⊥ := by simpa using hxy
    simpa [ha] using hc
  | top =>
    have ha : a = ⊤ := by simpa [EReal.add_eq_top_iff] using hyx
    simpa [ha] using hc
  | coe b =>
    induction a with
    | bot => simp at hyx
    | top => simp [← EReal.coe_add] at hxy
    | coe a => exact_mod_cast hxy

end LipschitzRegularizationSeminormed

section LipschitzRegularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → EReal} {k : ℝ}
  {x p : E}

/-- **Lipschitz regularization keeps affine minorants of small slope.** If `p` is a subgradient of
`f : E → EReal` at `x` with `‖p‖ ≤ k`, then the affine minorant `y ↦ f x + ⟪y - x, p⟫` of `f` lies
below the `k`-Lipschitz regularization `infConv f (fun z => k * ‖z‖)` as well. -/
theorem le_infConv_mul_norm (hp : p ∈ subdifferential (innerₗ E) f x) (hpk : ‖p‖ ≤ k) (y : E) :
    f x + (inner ℝ (y - x) p : EReal) ≤ infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y := by
  obtain ⟨hbot, htop, hle⟩ := (mem_subdifferential_iff _).1 hp
  have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  refine le_infConv_iff.2 fun z => ?_
  have hz := hle z
  rw [hr, innerₗ_apply_apply, ← EReal.coe_add] at hz
  rw [hr, ← EReal.coe_add]
  -- The slope bound `‖p‖ ≤ k` absorbs the move from `z` to `y`.
  have hreal : inner ℝ (y - x) p ≤ inner ℝ (z - x) p + k * ‖y - z‖ := by
    rw [show y - x = (z - x) + (y - z) by abel, inner_add_left]
    have := real_inner_le_norm (y - z) p
    have := mul_le_mul_of_nonneg_left hpk (norm_nonneg (y - z))
    linarith
  calc (((f x).toReal + inner ℝ (y - x) p : ℝ) : EReal)
      ≤ (((f x).toReal + inner ℝ (z - x) p : ℝ) : EReal) + ((k * ‖y - z‖ : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
    _ ≤ f z + ((k * ‖y - z‖ : ℝ) : EReal) := by gcongr

/-- At a point where `f : E → EReal` has a subgradient of norm at most `k`, the `k`-Lipschitz
regularization `infConv f (fun z => k * ‖z‖)` takes the value of `f`. -/
theorem infConv_mul_norm_eq_of_mem_subdifferential (hp : p ∈ subdifferential (innerₗ E) f x)
    (hpk : ‖p‖ ≤ k) : infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) x = f x :=
  le_antisymm (by simpa using infConv_le_add_sub f (fun z => ((k * ‖z‖ : ℝ) : EReal)) x x)
    (by simpa using le_infConv_mul_norm hp hpk x)

/-- **Lipschitz regularization keeps subgradients of small slope.** A subgradient `p` of
`f : E → EReal` at `x` with `‖p‖ ≤ k` is a subgradient at `x` of the `k`-Lipschitz regularization
`infConv f (fun z => k * ‖z‖)`. -/
theorem mem_subdifferential_infConv_mul_norm (hp : p ∈ subdifferential (innerₗ E) f x)
    (hpk : ‖p‖ ≤ k) :
    p ∈ subdifferential (innerₗ E) (infConv f fun z => ((k * ‖z‖ : ℝ) : EReal)) x := by
  obtain ⟨hbot, htop, -⟩ := (mem_subdifferential_iff _).1 hp
  rw [mem_subdifferential_iff, infConv_mul_norm_eq_of_mem_subdifferential hp hpk]
  exact ⟨hbot, htop, fun y => by
    simpa only [innerₗ_apply_apply] using le_infConv_mul_norm hp hpk y⟩

omit [InnerProductSpace ℝ E] in
/-- The `k`-Lipschitz regularization `infConv f (fun z => k * ‖z‖)` never takes the value `⊤` once
`f` is finite at some point. -/
theorem infConv_mul_norm_ne_top (hx : f x ≠ ⊤) (y : E) :
    infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.add_ne_top hx (EReal.coe_ne_top _)) (infConv_le_add_sub f _ y x)

/-- The `k`-Lipschitz regularization `infConv f (fun z => k * ‖z‖)` never takes the value `⊥` once
`f` has a subgradient of norm at most `k` somewhere: it lies above the affine minorant of that
subgradient. -/
theorem infConv_mul_norm_ne_bot (hp : p ∈ subdifferential (innerₗ E) f x) (hpk : ‖p‖ ≤ k)
    (y : E) : infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y ≠ ⊥ := by
  obtain ⟨hbot, -, -⟩ := (mem_subdifferential_iff _).1 hp
  exact ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨hbot, EReal.coe_ne_bot _⟩)
    (le_infConv_mul_norm hp hpk y)

/-- **The `k`-Lipschitz regularization is a real convex function.** If `f : E → EReal` has convex
real epigraph and a subgradient of norm at most `k` at some point, then the real representative of
`infConv f (fun z => k * ‖z‖)` is convex on `E`. -/
theorem convexOn_toReal_infConv_mul_norm (hf : Convex ℝ {r : E × ℝ | f r.1 ≤ r.2})
    (hp : p ∈ subdifferential (innerₗ E) f x) (hpk : ‖p‖ ≤ k) :
    ConvexOn ℝ univ fun y => (infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y).toReal := by
  have hnorm : Convex ℝ {r : E × ℝ | ((k * ‖r.1‖ : ℝ) : EReal) ≤ r.2} := by
    simpa only [mem_univ, true_and, smul_eq_mul, EReal.coe_le_coe_iff] using
      ((convexOn_norm convex_univ).smul ((norm_nonneg p).trans hpk)).convex_epigraph
  exact convexOn_univ_toReal (convex_epigraph_infConv hf hnorm)
    (infConv_mul_norm_ne_bot hp hpk)
    (infConv_mul_norm_ne_top ((mem_subdifferential_iff _).1 hp).2.1)

/-- A subgradient `p` of `f : E → EReal` at `x` with `‖p‖ ≤ k` is a subgradient at `x` of the real
representative of the `k`-Lipschitz regularization `infConv f (fun z => k * ‖z‖)`. -/
theorem toReal_infConv_mul_norm_add_inner_le (hp : p ∈ subdifferential (innerₗ E) f x)
    (hpk : ‖p‖ ≤ k) (y : E) :
    (infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) x).toReal + inner ℝ (y - x) p ≤
      (infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y).toReal := by
  have htop := infConv_mul_norm_ne_top (k := k) ((mem_subdifferential_iff _).1 hp).2.1
  have hreal : (infConv f fun z => ((k * ‖z‖ : ℝ) : EReal)) =
      fun y => (((infConv f fun z => ((k * ‖z‖ : ℝ) : EReal)) y).toReal : EReal) :=
    funext fun y => (EReal.coe_toReal (htop y) (infConv_mul_norm_ne_bot hp hpk y)).symm
  have hgp := mem_subdifferential_infConv_mul_norm hp hpk
  rw [hreal, mem_subdifferential_coe_iff] at hgp
  simpa only [innerₗ_apply_apply] using hgp y

end LipschitzRegularization

end TauCeti
