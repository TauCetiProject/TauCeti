/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Clarke's generalized directional derivative and generalized gradient

For a real function `f` on a real topological vector space `E`, Clarke's generalized directional
derivative at `x` in the direction `v` is the upper limit

`f°(x; v) = limsup_{y → x, t ↓ 0} (f (y + t • v) - f y) / t`,

taken in `EReal` along the filter `𝓝 x ×ˢ 𝓝[>] 0`, and Clarke's generalized gradient `∂f(x)` is
the set of continuous linear functionals `ζ` with `ζ v ≤ f°(x; v)` for every `v`
(F. Clarke, *Functional Analysis, Calculus of Variations and Optimal Control*, GTM 264, Springer
2013, §10.1, p. 194, and Definition 10.3, p. 196).

Without any hypothesis on `f`, `f°(x; ·)` vanishes at `0`, is positively homogeneous, and satisfies
`(-f)°(x; v) = f°(x; -v)`; `f°(·; v)` is upper semicontinuous; `∂f(x)` is convex; and the graph of
`∂f` is closed for the weak-star topology on the dual, hence also for the norm topology.

For `f` Lipschitz of rank `K` on a neighbourhood of `x` in a seminormed space, `f°(x; ·)` is real,
bounded by `K ‖v‖`, subadditive and `K`-Lipschitz, and jointly upper semicontinuous in the point
and the direction (Clarke, Proposition 10.2, p. 195); `∂f(x)` is a nonempty weak-star compact
subset of the closed ball of radius `K`, and `f°(x; v)` is the largest value of `ζ v` over it
(Clarke, Proposition 10.5, p. 196), by the Hahn–Banach and Banach–Alaoglu theorems.

## Main definitions

* `TauCeti.clarkeDirDeriv f x v`: Clarke's generalized directional derivative `f°(x; v)`.
* `TauCeti.clarkeSubdiff f x`: Clarke's generalized gradient `∂f(x)`.

## Main results

* `TauCeti.clarkeDirDeriv_zero`, `TauCeti.clarkeDirDeriv_smul`, `TauCeti.clarkeDirDeriv_neg`,
  `TauCeti.upperSemicontinuous_clarkeDirDeriv`: properties valid for every `f`;
* `TauCeti.convex_clarkeSubdiff`, `TauCeti.isClosed_setOf_toStrongDual_mem_clarkeSubdiff`,
  `TauCeti.isClosed_setOf_mem_clarkeSubdiff`: `∂f(x)` is convex and the graph of `∂f` is closed
  for the weak-star and for the norm topology (Clarke, Proposition 10.10, p. 199);
* `TauCeti.clarkeDirDeriv_le_mul_norm`, `TauCeti.neg_mul_norm_le_clarkeDirDeriv`,
  `TauCeti.clarkeDirDeriv_add_le`, `TauCeti.upperSemicontinuousAt_clarkeDirDeriv`: bounds,
  subadditivity and joint upper semicontinuity for `f` Lipschitz near `x`;
* `TauCeti.exists_mem_clarkeSubdiff_coe_apply_eq`, `TauCeti.norm_le_of_mem_clarkeSubdiff`,
  `TauCeti.isCompact_toWeakDual_image_clarkeSubdiff`: support function, norm bound and weak-star
  compactness of `∂f(x)` for `f` Lipschitz near `x`;
* `TauCeti.clarkeDirDeriv_spec`, `TauCeti.clarkeSubdiff_spec`: the bundled statements of Clarke's
  Propositions 10.2 and 10.5.

The bounds and the Hahn–Banach step are adapted from `CKMA/Analysis/Convex/Clarke.lean` of the
project lean-CKMA (`https://github.com/bjbraams/lean-CKMA`).
-/

public section

noncomputable section

namespace TauCeti

open Filter Topology Set Metric
open scoped NNReal

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Clarke's generalized directional derivative
`f°(x; v) = limsup_{y → x, t ↓ 0} (f (y + t • v) - f y) / t`, valued in `EReal`. For `f` Lipschitz
near `x` it is finite (`clarkeDirDeriv_spec`). -/
@[expose] def clarkeDirDeriv (f : E → ℝ) (x v : E) : EReal :=
  limsup (fun p : E × ℝ => (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))

/-- Clarke's generalized gradient: the continuous linear functionals bounded above by the
generalized directional derivative. -/
@[expose] def clarkeSubdiff (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {ζ | ∀ v, ((ζ v : ℝ) : EReal) ≤ clarkeDirDeriv f x v}

/-- Defining equation of `clarkeDirDeriv`. -/
theorem clarkeDirDeriv_def (f : E → ℝ) (x v : E) :
    clarkeDirDeriv f x v =
      limsup (fun p : E × ℝ => (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
  rfl

/-- Membership in the generalized gradient: `ζ v ≤ f°(x; v)` for every direction `v`. -/
theorem mem_clarkeSubdiff_iff {f : E → ℝ} {x : E} {ζ : StrongDual ℝ E} :
    ζ ∈ clarkeSubdiff f x ↔ ∀ v, ((ζ v : ℝ) : EReal) ≤ clarkeDirDeriv f x v :=
  Iff.rfl

/-- The generalized directional derivative in the zero direction is `0`. -/
@[simp]
theorem clarkeDirDeriv_zero (f : E → ℝ) (x : E) : clarkeDirDeriv f x 0 = 0 := by
  simp [clarkeDirDeriv]

/-- The generalized directional derivative is upper semicontinuous in the point, for every
function and every direction. -/
theorem upperSemicontinuous_clarkeDirDeriv (f : E → ℝ) (v : E) :
    UpperSemicontinuous fun u => clarkeDirDeriv f u v := by
  intro x y hy
  obtain ⟨c, hxc, hcy⟩ := exists_between hy
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (eventually_lt_of_limsup_lt hxc)
  filter_upwards [eventually_mem_nhds_iff.2 hs] with u hu
  exact (limsup_le_of_le (by isBoundedDefault)
    (mem_of_superset (prod_mem_prod hu ht) fun p hp => le_of_lt (hst hp))).trans_lt hcy

/-- The generalized gradient is convex, for every function. -/
theorem convex_clarkeSubdiff (f : E → ℝ) (x : E) : Convex ℝ (clarkeSubdiff f x) := by
  intro ζ hζ η hη a b ha hb hab v
  induction h : clarkeDirDeriv f x v with
  | bot => exact absurd (h ▸ hζ v) (EReal.coe_ne_bot _ ∘ le_bot_iff.1)
  | top => exact le_top
  | coe r =>
    have h₁ : ζ v ≤ r := EReal.coe_le_coe_iff.1 (h ▸ hζ v)
    have h₂ : η v ≤ r := EReal.coe_le_coe_iff.1 (h ▸ hη v)
    have hv : (a • ζ + b • η) v = a * ζ v + b * η v := rfl
    refine EReal.coe_le_coe_iff.2 ?_
    have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    rw [hv]
    linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- The graph of the generalized gradient is closed for the weak-star topology on the dual, for
every function: weak-star limits of generalized gradients at points converging to `x` are
generalized gradients at `x`. -/
theorem isClosed_setOf_toStrongDual_mem_clarkeSubdiff (f : E → ℝ) :
    IsClosed {p : E × WeakDual ℝ E | WeakDual.toStrongDual p.2 ∈ clarkeSubdiff f p.1} := by
  have hset : {p : E × WeakDual ℝ E | WeakDual.toStrongDual p.2 ∈ clarkeSubdiff f p.1} =
      ⋂ v, {p : E × WeakDual ℝ E | ((p.2 v : ℝ) : EReal) ≤ clarkeDirDeriv f p.1 v} := by
    ext p
    rw [mem_iInter]
    rfl
  rw [hset]
  refine isClosed_iInter fun v => ?_
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  obtain ⟨c, hc₁, hc₂⟩ := exists_between (not_le.1 (notMem_ofPred_iff.1 hp))
  have hg : Continuous fun q : E × WeakDual ℝ E => ((q.2 v : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (WeakDual.continuous_eval continuous_snd v)
  filter_upwards [(continuous_fst.tendsto p).eventually
    (upperSemicontinuous_clarkeDirDeriv f v p.1 c hc₁),
    hg.continuousAt.eventually (lt_mem_nhds hc₂)] with q hq₁ hq₂
  exact not_le.2 (hq₁.trans hq₂)

omit [AddCommGroup E] [Module ℝ E] in
/-- The maps `(y, t) ↦ (y, b * t)` with `b > 0` send the filter of Clarke's derivative into
itself. -/
private lemma tendsto_rescale (x : E) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun p : E × ℝ => (p.1, b * p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
  have h0 : Tendsto (fun p : E × ℝ => p.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_snd
  refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · simpa using (h0.mono_right nhdsWithin_le_nhds).const_mul b
  · exact (h0.eventually self_mem_nhdsWithin).mono fun p hp => mul_pos hb hp

omit [AddCommGroup E] [Module ℝ E] in
/-- The maps `(y, t) ↦ (y, b * t)` with `b > 0` preserve the filter of Clarke's derivative. -/
private lemma map_rescale (x : E) {b : ℝ} (hb : 0 < b) :
    map (fun p : E × ℝ => (p.1, b * p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
  refine le_antisymm (tendsto_rescale x hb) ?_
  have hid : ((fun p : E × ℝ => (p.1, b * p.2)) ∘ fun p : E × ℝ => (p.1, b⁻¹ * p.2)) = id := by
    funext p
    ext <;> simp [hb.ne']
  calc 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) = map _ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by rw [hid, map_id]
    _ = _ := (map_map).symm
    _ ≤ _ := map_mono (tendsto_rescale x (inv_pos.2 hb))

/-- Clarke's derivative is positively homogeneous in the direction, for every function. -/
theorem clarkeDirDeriv_smul (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 ≤ c) :
    clarkeDirDeriv f x (c • v) = c * clarkeDirDeriv f x v := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have key : ∀ p : E × ℝ, (((f (p.1 + p.2 • c • v) - f p.1) / p.2 : ℝ) : EReal) =
      (c : EReal) * ((fun q : E × ℝ => (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal)) ∘
        fun q : E × ℝ => (q.1, c * q.2)) p := by
    intro p
    simp only [Function.comp_apply, smul_smul, ← EReal.coe_mul]
    congr 1
    rw [mul_comm p.2 c]
    field_simp
  rw [clarkeDirDeriv, funext key,
    EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c),
    limsup_comp, map_rescale x hc, clarkeDirDeriv]

variable [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The shifts `(y, t) ↦ (y + t • a, t)` send the filter of Clarke's derivative into itself. -/
private lemma tendsto_shift (x a : E) :
    Tendsto (fun p : E × ℝ => (p.1 + p.2 • a, p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
  have h0 : Tendsto (fun p : E × ℝ => p.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  refine Tendsto.prodMk ?_ tendsto_snd
  simpa using tendsto_fst.add (h0.smul_const a)

/-- The shifts `(y, t) ↦ (y + t • a, t)` preserve the filter of Clarke's derivative. -/
private lemma map_shift (x a : E) :
    map (fun p : E × ℝ => (p.1 + p.2 • a, p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) =
      𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
  refine le_antisymm (tendsto_shift x a) ?_
  have hid : ((fun p : E × ℝ => (p.1 + p.2 • a, p.2)) ∘
      fun p : E × ℝ => (p.1 + p.2 • -a, p.2)) = id := by
    funext p
    ext <;> simp
  calc 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) = map _ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by rw [hid, map_id]
    _ = _ := (map_map).symm
    _ ≤ _ := map_mono (tendsto_shift x _)

/-- Clarke's derivative of `-f` in the direction `v` is that of `f` in the direction `-v`, for
every function. -/
theorem clarkeDirDeriv_neg (f : E → ℝ) (x v : E) :
    clarkeDirDeriv (-f) x v = clarkeDirDeriv f x (-v) := by
  rw [clarkeDirDeriv, clarkeDirDeriv]
  conv_rhs => rw [← map_shift x v, ← limsup_comp]
  congr 1
  funext p
  simp only [Pi.neg_apply, Function.comp_apply, smul_neg, add_neg_cancel_right]
  congr 2
  ring

end TopologicalVectorSpace

section Lipschitz

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : E} {K : ℝ≥0} {U : Set E}

/-- Near `x`, Clarke's difference quotients of a function Lipschitz of rank `K` on a
neighbourhood of `x` are bounded by `K ‖v‖`. -/
private lemma eventually_abs_quotient_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), |(f (p.1 + p.2 • v) - f p.1) / p.2| ≤ K * ‖v‖ := by
  have h₁ : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), p.1 + p.2 • v ∈ U :=
    (tendsto_fst.comp (tendsto_shift x v)).eventually_mem hU
  have h₂ : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), p.1 ∈ U := tendsto_fst.eventually_mem hU
  have h₃ : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), p.2 ∈ Ioi (0 : ℝ) :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [h₁, h₂, h₃] with p hp₁ hp₂ hp₃
  have h := hf.dist_le_mul _ hp₁ _ hp₂
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (le_of_lt hp₃)] at h
  rw [abs_div, abs_of_pos hp₃, div_le_iff₀ hp₃]
  linarith

/-- For `f` Lipschitz of rank `K` on a neighbourhood of `x`, `f°(x; v) ≤ K ‖v‖`. -/
theorem clarkeDirDeriv_le_mul_norm (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDirDeriv f x v ≤ ((K * ‖v‖ : ℝ) : EReal) :=
  limsup_le_of_le (by isBoundedDefault) ((eventually_abs_quotient_le hU hf v).mono
    fun _ hp => EReal.coe_le_coe_iff.2 (abs_le.1 hp).2)

/-- For `f` Lipschitz of rank `K` on a neighbourhood of `x`, `-(K ‖v‖) ≤ f°(x; v)`. -/
theorem neg_mul_norm_le_clarkeDirDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    ((-(K * ‖v‖) : ℝ) : EReal) ≤ clarkeDirDeriv f x v :=
  le_limsup_of_frequently_le ((eventually_abs_quotient_le hU hf v).mono
    fun _ hp => EReal.coe_le_coe_iff.2 (abs_le.1 hp).1).frequently (by isBoundedDefault)

/-- For `f` Lipschitz on a neighbourhood of `x`, `f°(x; v)` is a real number. -/
private lemma coe_toReal_clarkeDirDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    ((clarkeDirDeriv f x v).toReal : EReal) = clarkeDirDeriv f x v :=
  EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (clarkeDirDeriv_le_mul_norm hU hf v))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (neg_mul_norm_le_clarkeDirDeriv hU hf v))

/-- For `f` Lipschitz on a neighbourhood of `x`, `f°(x; ·)` is subadditive. -/
theorem clarkeDirDeriv_add_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v w : E) :
    clarkeDirDeriv f x (v + w) ≤ clarkeDirDeriv f x v + clarkeDirDeriv f x w := by
  set g : E → E × ℝ → EReal := fun d p => (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal)
  set σ : E × ℝ → E × ℝ := fun p => (p.1 + p.2 • v, p.2)
  have key : g (v + w) = g v + g w ∘ σ := by
    funext p
    simp only [g, σ, Pi.add_apply, Function.comp_apply, ← EReal.coe_add, smul_add,
      add_assoc]
    congr 1
    ring
  have hw : limsup (g w ∘ σ) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = clarkeDirDeriv f x w := by
    rw [limsup_comp, map_shift x v, clarkeDirDeriv]
  have hv : limsup (g v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = clarkeDirDeriv f x v := rfl
  have h₁ := coe_toReal_clarkeDirDeriv hU hf v
  calc clarkeDirDeriv f x (v + w) = limsup (g v + g w ∘ σ) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
        rw [← key]; rfl
    _ ≤ _ := EReal.limsup_add_le (.inl (by rw [hv, ← h₁]; exact EReal.coe_ne_bot _))
          (.inl (by rw [hv, ← h₁]; exact EReal.coe_ne_top _))
    _ = _ := by rw [hv, hw]

/-- For `f` Lipschitz of rank `K` on a neighbourhood of `x`,
`f°(x; w) ≤ f°(x; v) + K ‖w - v‖`. -/
private lemma clarkeDirDeriv_le_add_mul_norm (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v w : E) :
    clarkeDirDeriv f x w ≤ clarkeDirDeriv f x v + ((K * ‖w - v‖ : ℝ) : EReal) := by
  calc clarkeDirDeriv f x w = clarkeDirDeriv f x (v + (w - v)) := by rw [add_sub_cancel]
    _ ≤ _ := clarkeDirDeriv_add_le hU hf v (w - v)
    _ ≤ _ := add_le_add_right (clarkeDirDeriv_le_mul_norm hU hf (w - v)) _

/-- For `f` Lipschitz on a neighbourhood of `x`, `(u, w) ↦ f°(u; w)` is upper semicontinuous at
every `(x, v)`. -/
theorem upperSemicontinuousAt_clarkeDirDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : E) : UpperSemicontinuousAt (fun p : E × E => clarkeDirDeriv f p.1 p.2) (x, v) := by
  intro y hy
  set r := (clarkeDirDeriv f x v).toReal
  have hr : clarkeDirDeriv f x v = r := (coe_toReal_clarkeDirDeriv hU hf v).symm
  obtain ⟨c, hrc, hcy⟩ := EReal.lt_iff_exists_real_btwn.1 (show (r : EReal) < y from hr ▸ hy)
  have hrc' : r < c := EReal.coe_lt_coe_iff.1 hrc
  set ε := (c - r) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have h₁ : ∀ᶠ u in 𝓝 x, clarkeDirDeriv f u v < ((r + ε : ℝ) : EReal) :=
    upperSemicontinuous_clarkeDirDeriv f v x _
      (by beta_reduce; rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  have h₂ : ∀ᶠ u in 𝓝 x, u ∈ interior U := interior_mem_nhds.2 hU
  have h₃ : ∀ᶠ w in 𝓝 v, (K : ℝ) * ‖w - v‖ < ε :=
    Tendsto.eventually_lt_const hε (by simpa using
      ((continuous_sub_right v).norm.const_mul (K : ℝ)).tendsto v)
  rw [nhds_prod_eq]
  filter_upwards [(h₁.and h₂).prod_mk h₃] with p ⟨⟨hp₁, hp₂⟩, hp₃⟩
  calc clarkeDirDeriv f p.1 p.2
      ≤ clarkeDirDeriv f p.1 v + ((K * ‖p.2 - v‖ : ℝ) : EReal) :=
        clarkeDirDeriv_le_add_mul_norm (isOpen_interior.mem_nhds hp₂)
          (hf.mono interior_subset) v p.2
    _ < ((r + ε : ℝ) : EReal) + (ε : EReal) := EReal.add_lt_add hp₁ (EReal.coe_lt_coe_iff.2 hp₃)
    _ = c := by rw [← EReal.coe_add]; congr 1; simp only [ε]; ring
    _ < y := hcy

/-- **Clarke's Proposition 10.2.** For `f` Lipschitz of rank `K` on a neighbourhood of `x`,
`f°(x; ·)` is a real function, bounded by `K ‖v‖`, positively homogeneous, subadditive and
`K`-Lipschitz; `(-f)°(x; v) = f°(x; -v)`; and `f°` is upper semicontinuous jointly in the point
and the direction at every `(x, v)`. -/
theorem clarkeDirDeriv_spec (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    ∃ φ : E → ℝ, (∀ v, clarkeDirDeriv f x v = φ v) ∧ (∀ v, |φ v| ≤ K * ‖v‖) ∧
      (∀ v (t : ℝ), 0 ≤ t → φ (t • v) = t * φ v) ∧ (∀ v w, φ (v + w) ≤ φ v + φ w) ∧
      LipschitzWith K φ ∧ (∀ v, clarkeDirDeriv (-f) x v = φ (-v)) ∧
      ∀ v, UpperSemicontinuousAt (fun p : E × E => clarkeDirDeriv f p.1 p.2) (x, v) := by
  have hφ := coe_toReal_clarkeDirDeriv hU hf
  have hadd (v w : E) : (clarkeDirDeriv f x (v + w)).toReal ≤
      (clarkeDirDeriv f x v).toReal + (clarkeDirDeriv f x w).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, hφ, hφ, hφ]
    exact clarkeDirDeriv_add_le hU hf v w
  have hle (v : E) : (clarkeDirDeriv f x v).toReal ≤ K * ‖v‖ := by
    rw [← EReal.coe_le_coe_iff, hφ]
    exact clarkeDirDeriv_le_mul_norm hU hf v
  refine ⟨fun v => (clarkeDirDeriv f x v).toReal, fun v => (hφ v).symm, fun v => ?_,
    fun v t ht => ?_, hadd, ?_, fun v => by rw [clarkeDirDeriv_neg, hφ],
    upperSemicontinuousAt_clarkeDirDeriv hU hf⟩
  · refine abs_le.2 ⟨?_, hle v⟩
    rw [← EReal.coe_le_coe_iff, hφ]
    exact neg_mul_norm_le_clarkeDirDeriv hU hf v
  · rw [← EReal.coe_eq_coe_iff, hφ, EReal.coe_mul, hφ, clarkeDirDeriv_smul f x v ht]
  · refine LipschitzWith.of_le_add_mul K fun v w => ?_
    have h := hadd w (v - w)
    rw [add_sub_cancel] at h
    rw [dist_eq_norm]
    linarith [hle (v - w)]

/-- **Hahn–Banach for Clarke's derivative.** For `f` Lipschitz on a neighbourhood of `x` and
every direction `v`, some generalized gradient `ζ` attains `ζ v = f°(x; v)`. -/
theorem exists_mem_clarkeSubdiff_coe_apply_eq (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : E) : ∃ ζ ∈ clarkeSubdiff f x, ((ζ v : ℝ) : EReal) = clarkeDirDeriv f x v := by
  obtain ⟨φ, hφ, hbd, hsmul, hadd, -⟩ := clarkeDirDeriv_spec hU hf
  have hzero : φ 0 = 0 := by simpa using hsmul 0 0 le_rfl
  have hle (c : ℝ) : c * φ v ≤ φ (c • v) := by
    rcases le_or_gt 0 c with hc | hc
    · exact (hsmul v c hc).ge
    · have h := hadd (c • v) ((-c) • v)
      rw [← add_smul, add_neg_cancel, zero_smul, hzero, hsmul v (-c) (by linarith)] at h
      linarith
  have H : ∀ c : ℝ, c • v = 0 → c • φ v = 0 := by
    intro c hc
    have h₁ := hle c
    have h₂ := hle (-c)
    rw [hc, hzero] at h₁
    rw [neg_smul, hc, neg_zero, hzero] at h₂
    rw [smul_eq_mul]
    linarith
  let p : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' v (φ v) H
  obtain ⟨g, hg_eq, hg_le⟩ :=
    exists_extension_of_le_sublinear p φ (fun c hc w => hsmul w c hc.le) hadd
    (by
      rintro ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [LinearPMap.mkSpanSingleton'_apply, smul_eq_mul]
      exact hle c)
  have hbound (w : E) : ‖g w‖ ≤ K * ‖w‖ := by
    have h₁ := hg_le (-w)
    have h₂ := (abs_le.1 (hbd (-w))).2
    rw [map_neg] at h₁
    rw [norm_neg] at h₂
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(abs_le.1 (hbd w)).2, hg_le w]
  refine ⟨g.mkContinuous K hbound, fun w => ?_, ?_⟩
  · rw [LinearMap.mkContinuous_apply, hφ]
    exact EReal.coe_le_coe_iff.2 (hg_le w)
  · have hv : v ∈ p.domain := by
      rw [LinearPMap.domain_mkSpanSingleton]
      exact Submodule.mem_span_singleton_self v
    rw [LinearMap.mkContinuous_apply, hφ, ← LinearPMap.mkSpanSingleton'_apply_self v (φ v) H hv,
      ← hg_eq ⟨v, hv⟩]

/-- For `f` Lipschitz of rank `K` on a neighbourhood of `x`, every generalized gradient has norm
at most `K`. -/
theorem norm_le_of_mem_clarkeSubdiff (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    {ζ : StrongDual ℝ E} (hζ : ζ ∈ clarkeSubdiff f x) : ‖ζ‖ ≤ K := by
  have h (w : E) : ζ w ≤ K * ‖w‖ :=
    EReal.coe_le_coe_iff.1 ((hζ w).trans (clarkeDirDeriv_le_mul_norm hU hf w))
  refine ζ.opNorm_le_bound K.coe_nonneg fun w => ?_
  have h' := h (-w)
  rw [map_neg, norm_neg] at h'
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h w]

/-- For `f` Lipschitz on a neighbourhood of `x`, the generalized gradient is compact for the
weak-star topology. -/
theorem isCompact_toWeakDual_image_clarkeSubdiff (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
  have himage : StrongDual.toWeakDual '' clarkeSubdiff f x =
      (fun ζ : WeakDual ℝ E => (x, ζ)) ⁻¹'
        {p : E × WeakDual ℝ E | WeakDual.toStrongDual p.2 ∈ clarkeSubdiff f p.1} := by
    ext ζ
    simp only [mem_image, mem_preimage]
    exact ⟨by rintro ⟨η, hη, rfl⟩; exact hη, fun h => ⟨_, h, rfl⟩⟩
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) K).of_isClosed_subset ?_ ?_
  · rw [himage]
    exact (isClosed_setOf_toStrongDual_mem_clarkeSubdiff f).preimage
      (continuous_const.prodMk continuous_id)
  · rintro _ ⟨ζ, hζ, rfl⟩
    simpa using norm_le_of_mem_clarkeSubdiff hU hf hζ

/-- **Clarke's Proposition 10.5.** For `f` Lipschitz of rank `K` on a neighbourhood of `x`, the
generalized gradient is a nonempty convex weak-star compact subset of the closed ball of radius
`K`, and `f°(x; v)` is the largest value of `ζ v` over it, for every direction `v`. -/
theorem clarkeSubdiff_spec (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    (clarkeSubdiff f x).Nonempty ∧ Convex ℝ (clarkeSubdiff f x) ∧
      clarkeSubdiff f x ⊆ Metric.closedBall 0 K ∧
      IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f x) ∧
      ∀ v, IsGreatest ((fun ζ : StrongDual ℝ E => ((ζ v : ℝ) : EReal)) '' clarkeSubdiff f x)
        (clarkeDirDeriv f x v) := by
  refine ⟨?_, convex_clarkeSubdiff f x, fun ζ hζ => ?_,
    isCompact_toWeakDual_image_clarkeSubdiff hU hf, fun v => ⟨?_, ?_⟩⟩
  · obtain ⟨ζ, hζ, -⟩ := exists_mem_clarkeSubdiff_coe_apply_eq hU hf 0
    exact ⟨ζ, hζ⟩
  · simpa using norm_le_of_mem_clarkeSubdiff hU hf hζ
  · obtain ⟨ζ, hζ, h⟩ := exists_mem_clarkeSubdiff_coe_apply_eq hU hf v
    exact ⟨ζ, hζ, h⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact hζ v

/-- The graph of the generalized gradient is closed for the norm topology on the dual, for every
function. -/
theorem isClosed_setOf_mem_clarkeSubdiff (f : E → ℝ) :
    IsClosed {p : E × StrongDual ℝ E | p.2 ∈ clarkeSubdiff f p.1} :=
  (isClosed_setOf_toStrongDual_mem_clarkeSubdiff f).preimage
    (continuous_fst.prodMk (NormedSpace.Dual.toWeakDual_continuous.comp continuous_snd))

end Lipschitz

end TauCeti
