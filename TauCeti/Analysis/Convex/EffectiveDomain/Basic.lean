/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.Prod
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Algebra.Affine.Segment
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# The effective domain of an extended-real convex function

For a function `f : E → EReal` with convex real epigraph, the effective domain
`{x | f x ≠ ⊤}` is convex. If `f` never takes the value `⊥`, its real representative
`x ↦ (f x).toReal` is convex on that domain and agrees there with `f` by
`EReal.coe_toReal`.

## Main statements

* `TauCeti.convex_epigraph_iff` — convexity of the real epigraph, unfolded into a bound at convex
  combinations;
* `Convex.quasiconvexOn_of_convex_epigraph` — a function with convex real epigraph is quasiconvex;
* `TauCeti.le_coe_of_convex_epigraph` — the epigraph gives a convex-combination bound;
* `Convex.apply_add_le_of_convex_epigraph_of_forall_smul_eq` — a positively homogeneous function
  with convex real epigraph is subadditive wherever the sum on the right does not add `⊥` and `⊤`;
* `Convex.apply_add_smul_le_of_convex_epigraph` and
  `Convex.apply_add_smul_eq_bot_of_convex_epigraph` — along a ray the function lies below its
  chords, and a value `⊥` propagates towards a point where the function is below a real;
* `TauCeti.eventually_forall_apply_add_lt_of_convex_epigraph` — a uniform chord bound for
  functions with convex real epigraphs along sufficiently long rays;
* `Convex.apply_smul_add_smul_eq_bot_of_convex_epigraph` — a value `⊥` propagates along
  segments towards points of the effective domain;
* `TauCeti.bot_lt_of_convex_epigraph` — a function with convex real epigraph that is not `⊥` at
  an interior point of its effective domain is nowhere `⊥`;
* `Convex.apply_ne_bot_of_lowerSemicontinuousAt` — a function with convex real epigraph that is
  finite and lower semicontinuous at one point is nowhere `⊥`;
* `TauCeti.convex_setOf_ne_top` — the effective domain is convex;
* `TauCeti.setOf_iInf_add_comp_add_ne_top` — the effective domain of the value function
  `y ↦ ⨅ x, f x + g (A x + y)` is `dom g - A '' dom f` when neither `f` nor `g` takes the
  value `⊥`;
* `TauCeti.convexOn_toReal` and `TauCeti.convexOn_univ_toReal` — the real representative is
  convex on the effective domain, hence on all of `E` when `f` is finite;
* `TauCeti.convex_epigraph_coe_mul_iff` — scaling by a positive real preserves convexity of the
  epigraph;
* `TauCeti.setOf_ite_ne_top`, `TauCeti.ite_ne_bot` and `TauCeti.convexOn_iff_convex_epigraph_ite`
  — a real function extended by `⊤` off `Ω` has effective domain `Ω`, never takes the value `⊥`,
  and has convex real epigraph exactly when it is convex on `Ω`;
* `ConvexOn.convex_epigraph_coe` — a real function convex on all of `E` has convex real epigraph;
* `EReal.convex_epigraph_const` and `TauCeti.convex_epigraph_zero` — a constant function,
  finite or not, has convex real epigraph; in particular the zero function does.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §4.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f : E → EReal}

/-- The real epigraph of `f : E → EReal` is convex exactly when `f (a • x + b • y) ≤ a * r + b * s`
whenever `f x ≤ r`, `f y ≤ s`, `0 ≤ a`, `0 ≤ b` and `a + b = 1`. -/
theorem convex_epigraph_iff :
    Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ↔ ∀ ⦃x y : E⦄ ⦃r s : ℝ⦄, f x ≤ r → f y ≤ s →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal) := by
  refine ⟨fun hf x y r s hx hy a b ha hb hab ↦ ?_, fun hf ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab ↦ ?_⟩
  · simpa using hf (x := (x, r)) (y := (y, s)) hx hy ha hb hab
  · simpa using hf hx hy ha hb hab

/-- A function `f : E → EReal` with convex real epigraph is quasiconvex: every sublevel set
`{x | f x ≤ c}` with `c : EReal` is convex. The values `⊥` and `⊤` are allowed. -/
theorem _root_.Convex.quasiconvexOn_of_convex_epigraph (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    QuasiconvexOn ℝ univ f := by
  refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ ?_⟩
  obtain ⟨hx, hy⟩ := max_lt_iff.1 ht
  simpa only [← add_mul, hab, one_mul] using convex_epigraph_iff.1 hf hx.le hy.le ha hb hab

/-- A convex real epigraph bounds the value at a convex combination by the corresponding
combination of the real representatives of its endpoint values. -/
theorem le_coe_of_convex_epigraph (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {x y : E} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) :=
  convex_epigraph_iff.1 hf (EReal.le_coe_toReal hx) (EReal.le_coe_toReal hy) ha hb hab

/-- A positively homogeneous function `g` with convex real epigraph is subadditive, unless the two
values on the right are `⊥` and `⊤`. In that case their sum is `⊥` in `EReal` and the inequality
can fail. -/
theorem _root_.Convex.apply_add_le_of_convex_epigraph_of_forall_smul_eq {V : Type*}
    [AddCommMonoid V] [DistribSMul ℝ V] {g : V → EReal} (hg : Convex ℝ {p : V × ℝ | g p.1 ≤ p.2})
    (hsmul : ∀ c : ℝ, 0 < c → ∀ v, g (c • v) = c * g v) {v w : V}
    (h₁ : g v ≠ ⊥ ∨ g w ≠ ⊤) (h₂ : g v ≠ ⊤ ∨ g w ≠ ⊥) : g (v + w) ≤ g v + g w := by
  refine EReal.le_add_of_forall_gt h₁ h₂ fun a ha b hb ↦ ?_
  obtain ⟨r, hvr, hra⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  obtain ⟨s, hws, hsb⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  -- `v + w` is twice the midpoint of `v` and `w`.
  have hmid : g ((2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • w) ≤ ((2⁻¹ * r + 2⁻¹ * s : ℝ) : EReal) :=
    convex_epigraph_iff.1 hg hvr.le hws.le (by norm_num) (by norm_num) (by norm_num)
  rw [← smul_add, hsmul _ (by norm_num), ← mul_add, EReal.coe_mul,
    EReal.coe_mul_le_coe_mul_iff (by norm_num), EReal.coe_add] at hmid
  exact hmid.trans (add_le_add hra.le hsb.le)

/-- Along a ray from `x`, a function with convex epigraph lies below the chord: if `f x ≤ r` and
`f (x + t • d) ≤ c` with `0 ≤ s ≤ t`, then `f (x + s • d) ≤ (1 - s / t) * r + s / t * c`. -/
theorem _root_.Convex.apply_add_smul_le_of_convex_epigraph {V : Type*} [AddCommMonoid V]
    [Module ℝ V] {f : V → EReal} {x d : V} (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2})
    {r c s t : ℝ} (hr : f x ≤ r) (hc : f (x + t • d) ≤ c) (hs : 0 ≤ s) (hst : s ≤ t) :
    f (x + s • d) ≤ (((1 - s / t) * r + s / t * c : ℝ) : EReal) := by
  rcases (hs.trans hst).eq_or_lt with rfl | ht
  · obtain rfl : s = 0 := le_antisymm hst hs
    simpa using hr
  have h := convex_epigraph_iff.1 hf hr hc (sub_nonneg.2 ((div_le_one ht).2 hst))
    (div_nonneg hs ht.le) (by ring)
  have hpt : (1 - s / t) • x + (s / t) • (x + t • d) = x + s • d := by
    rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne']
    module
  rwa [hpt] at h

/-- Along a ray from a point where a function with convex epigraph is below some real number, a
value `⊥` at `x + t • d` propagates to every `x + s • d` with `0 < s ≤ t`. -/
theorem _root_.Convex.apply_add_smul_eq_bot_of_convex_epigraph {V : Type*} [AddCommMonoid V]
    [Module ℝ V] {f : V → EReal} {x d : V} (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2})
    {r s t : ℝ} (hr : f x ≤ r) (hbot : f (x + t • d) = ⊥) (hs : 0 < s) (hst : s ≤ t) :
    f (x + s • d) = ⊥ := by
  have ht : 0 < s / t := div_pos hs (hs.trans_le hst)
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y ↦ ?_
  refine (hf.apply_add_smul_le_of_convex_epigraph hr (hbot ▸ bot_le) hs.le hst
    (c := (y - 1 - (1 - s / t) * r) / (s / t))).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  rw [mul_div_cancel₀ _ ht.ne']
  linarith

/-- **A uniform chord bound.** If `r < c`, then for all large `T`, every function with convex real
epigraph that is at most `r` at `x` and at most `M` at `x + T • d` is below `c` at `x + d`. -/
theorem eventually_forall_apply_add_lt_of_convex_epigraph {V : Type*} [AddCommMonoid V]
    [Module ℝ V] {r M : ℝ} {c : EReal} (hrc : (r : EReal) < c) :
    ∀ᶠ T : ℝ in atTop, ∀ f : V → EReal, Convex ℝ {p : V × ℝ | f p.1 ≤ p.2} →
      ∀ x d : V, f x ≤ r → f (x + T • d) ≤ M → f (x + d) < c := by
  -- The chord bound `(1 - 1 / T) * r + 1 / T * M` tends to `r` as `T → ∞`.
  have h : Tendsto (fun T : ℝ ↦ (((1 - 1 / T) * r + 1 / T * M : ℝ) : EReal)) atTop (𝓝 r) := by
    refine EReal.tendsto_coe.2 ?_
    simpa only [Function.comp_def, AffineMap.lineMap_apply_ring, one_div] using
      (AffineMap.tendsto_lineMap_zero (R := ℝ) r M).comp tendsto_inv_atTop_zero
  filter_upwards [h.eventually_lt_const hrc, eventually_ge_atTop 1] with T hT hT1 f hf x d hx hd
  simpa only [one_smul] using
    (hf.apply_add_smul_le_of_convex_epigraph hx hd zero_le_one hT1).trans_lt hT

/-- A function with convex real epigraph that is `⊥` at `x₁` and not `⊤` at `x₂` is `⊥` at every
convex combination `a • x₁ + b • x₂` with `0 < a`. -/
theorem _root_.Convex.apply_smul_add_smul_eq_bot_of_convex_epigraph {V : Type*}
    [AddCommGroup V] [Module ℝ V] {f : V → EReal}
    (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2}) {x₁ x₂ : V} (h₁ : f x₁ = ⊥) (h₂ : f x₂ ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) : f (a • x₁ + b • x₂) = ⊥ := by
  have h := hf.apply_add_smul_eq_bot_of_convex_epigraph (x := x₂) (d := x₁ - x₂) (t := 1) (s := a)
    (EReal.le_coe_toReal h₂) (by simpa using h₁) ha (by linarith)
  rwa [show x₂ + a • (x₁ - x₂) = a • x₁ + b • x₂ by rw [← sub_eq_of_eq_add' hab.symm]; module] at h

/-- If a function with convex real epigraph is not `⊥` at an interior point of its effective
domain, it is nowhere `⊥`. -/
theorem bot_lt_of_convex_epigraph {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {f : V → EReal} (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2})
    {x : V} (hx : x ∈ interior {z | f z < ⊤}) (hfx : f x ≠ ⊥) (y : V) : ⊥ < f y := by
  refine bot_lt_iff_ne_bot.2 fun hy ↦ hfx ?_
  -- Extend the segment from `y` past `x` while staying in the effective domain.
  have hcont : Tendsto (fun c : ℝ ↦ x + c • (x - y)) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ (x - y)))
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), f (x + c • (x - y)) < ⊤ :=
    nhdsWithin_le_nhds (hcont.eventually (mem_interior_iff_mem_nhds.1 hx))
  obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc1 : 0 < 1 + c := by linarith
  have hab : c / (1 + c) + 1 / (1 + c) = 1 := by rw [← add_div, add_comm, div_self hc1.ne']
  have h := hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hy hc.ne
    (div_pos hc0 hc1) (div_nonneg zero_le_one hc1.le) hab
  have hpt : (c / (1 + c)) • y + (1 / (1 + c)) • (x + c • (x - y)) = x := by
    rw [smul_add, smul_smul, one_div_mul_eq_div, ← sub_eq_of_eq_add hab.symm]
    module
  rwa [hpt] at h

/-- If a function with convex real epigraph is finite and lower semicontinuous at some point `x`,
it is nowhere `⊥`. -/
theorem _root_.Convex.apply_ne_bot_of_lowerSemicontinuousAt {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [SeparatelyContinuousAdd V] [ContinuousSMul ℝ V]
    {f : V → EReal} (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2}) {x : V}
    (hlsc : LowerSemicontinuousAt f x)
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (y : V) : f y ≠ ⊥ := fun hy ↦ by
  -- If `f y = ⊥`, then `f = ⊥` on the segment from `y` to `x`, hence at `x` by semicontinuity.
  have hc := tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) x (y - x)
  obtain ⟨t, ht, ht0, ht1⟩ := ((hc.eventually (hlsc ⊥ (bot_lt_iff_ne_bot.2 hbot))).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ht.ne' (hf.apply_add_smul_eq_bot_of_convex_epigraph (EReal.le_coe_toReal htop)
    (by simpa using hy) ht0 (t := 1) ht1.le)

/-- The effective domain `{x | f x ≠ ⊤}` of a function with convex real epigraph is convex: it is
closed under convex combinations. -/
theorem convex_setOf_ne_top (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {x | f x ≠ ⊤} := fun _ hx _ hy _ _ ha hb hab =>
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (le_coe_of_convex_epigraph hf hx hy ha hb hab)

open scoped Pointwise in
omit [AddCommMonoid E] [SMul ℝ E] in
/-- **The effective domain of a value function.** If neither `f : E → EReal` nor `g : F → EReal`
takes the value `⊥`, then for every map `A : E → F` the effective domain of the value function
`y ↦ ⨅ x, f x + g (A x + y)` is `{z | g z ≠ ⊤} - A '' {x | f x ≠ ⊤}`. -/
theorem setOf_iInf_add_comp_add_ne_top {F : Type*} [AddCommGroup F] {g : F → EReal} (A : E → F)
    (hbf : ∀ x, f x ≠ ⊥) (hbg : ∀ z, g z ≠ ⊥) :
    {y | ⨅ x, f x + g (A x + y) ≠ ⊤} = {z | g z ≠ ⊤} - A '' {x | f x ≠ ⊤} := by
  ext y
  simp only [ne_eq, iInf_eq_top, not_forall, mem_ofPred_eq, Set.mem_sub, mem_image]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hfx, hgx⟩ := (EReal.add_ne_top_iff_ne_top₂ (hbf x) (hbg _)).1 hx
    exact ⟨A x + y, hgx, A x, ⟨x, hfx, rfl⟩, add_sub_cancel_left _ _⟩
  · rintro ⟨z, hz, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, (EReal.add_ne_top_iff_ne_top₂ (hbf x) (hbg _)).2 ⟨hx, ?_⟩⟩
    rwa [add_sub_cancel]

/-- **The real representative of a convex function.** If `f : E → EReal` has convex real epigraph
and never takes the value `⊥`, then `x ↦ (f x).toReal` is convex on the effective domain
`{x | f x ≠ ⊤}`, where it agrees with `f` by `EReal.coe_toReal`. -/
theorem convexOn_toReal (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) :
    ConvexOn ℝ {x | f x ≠ ⊤} fun x => (f x).toReal := by
  refine ⟨convex_setOf_ne_top hf, fun x hx y hy a b ha hb hab => ?_⟩
  simpa only [EReal.toReal_coe, smul_eq_mul] using
    EReal.toReal_le_toReal (le_coe_of_convex_epigraph hf hx hy ha hb hab) (hbot _)
      (EReal.coe_ne_top _)

/-- The real representative of a convex function `f : E → EReal` that takes neither the value `⊥`
nor the value `⊤` is convex on all of `E`. -/
theorem convexOn_univ_toReal (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (htop : ∀ x, f x ≠ ⊤) : ConvexOn ℝ univ fun x => (f x).toReal := by
  rw [← eq_univ_of_forall (s := {x | f x ≠ ⊤}) htop]
  exact convexOn_toReal hf hbot

section Ite

variable {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}

omit [AddCommMonoid E] [SMul ℝ E] in
/-- The effective domain of `u` extended by `⊤` off `Ω` is `Ω`. -/
theorem setOf_ite_ne_top :
    {x | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
  ext
  simp

omit [AddCommMonoid E] [SMul ℝ E] in
/-- A real function extended by `⊤` never takes the value `⊥`. -/
@[simp]
theorem ite_ne_bot (x : E) : (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊥ := by
  split_ifs <;> simp

/-- A real function `u` is convex on `Ω` if and only if its extension by `⊤` off `Ω` has convex
real epigraph. -/
theorem convexOn_iff_convex_epigraph_ite :
    ConvexOn ℝ Ω u ↔ Convex ℝ {p : E × ℝ | (if p.1 ∈ Ω then (u p.1 : EReal) else ⊤) ≤ p.2} := by
  rw [convexOn_iff_convex_epigraph]
  congr! 3 with p
  by_cases hp : p.1 ∈ Ω <;> simp [hp]

end Ite

/-- A real function convex on all of `E` has convex real epigraph when viewed as an extended-real
function. This is the converse of `TauCeti.convexOn_univ_toReal`. -/
theorem _root_.ConvexOn.convex_epigraph_coe {u : E → ℝ} (hu : ConvexOn ℝ univ u) :
    Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2} := by
  simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hu

/-- A constant function `E → EReal`, possibly infinite, has convex real epigraph. -/
theorem _root_.EReal.convex_epigraph_const (c : EReal) : Convex ℝ {p : E × ℝ | c ≤ p.2} := by
  induction c with
  | bot => simpa using convex_univ
  | coe c => exact (convexOn_const c convex_univ).convex_epigraph_coe
  | top => simpa using convex_empty

/-- The zero function `E → EReal` has convex real epigraph. -/
theorem convex_epigraph_zero : Convex ℝ {p : E × ℝ | (0 : E → EReal) p.1 ≤ p.2} :=
  EReal.convex_epigraph_const 0

/-- Scaling an extended-real potential by a positive real number `c` does not change convexity of
its real epigraph: the two epigraphs differ by scaling the height coordinate. -/
theorem convex_epigraph_coe_mul_iff {V : Type*} [AddCommMonoid V] [SMul ℝ V] {c : ℝ}
    (hc : 0 < c) (f : V → EReal) :
    Convex ℝ {p : V × ℝ | (c : EReal) * f p.1 ≤ p.2} ↔ Convex ℝ {p : V × ℝ | f p.1 ≤ p.2} := by
  have hheight (x : V) (t : ℝ) :
      (c : EReal) * f x ≤ ((c * t : ℝ) : EReal) ↔ f x ≤ (t : EReal) := by
    simp only [EReal.coe_mul, EReal.coe_mul_le_coe_mul_iff hc]
  refine ⟨convex_of_height_scale (inv_pos.2 hc).ne' fun x τ ↦ ?_,
    convex_of_height_scale hc.ne' fun x τ ↦ (hheight x τ).symm⟩
  simp only [mem_ofPred_eq]
  rw [← hheight, mul_inv_cancel_left₀ hc.ne']

end TauCeti
