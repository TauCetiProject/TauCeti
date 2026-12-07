/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
import TauCeti.Analysis.Convex.Prod
import TauCeti.Data.EReal.Operations

/-!
# The effective domain of an extended-real convex function

For a function `f : E → EReal` with convex real epigraph, the effective domain
`{x | f x ≠ ⊤}` is convex. If `f` never takes the value `⊥`, its real representative
`x ↦ (f x).toReal` is convex on that domain and agrees there with `f` by
`EReal.coe_toReal`.

## Main statements

* `TauCeti.le_coe_of_convex_epigraph` — the epigraph gives a convex-combination bound;
* `Convex.apply_add_smul_le_of_convex_epigraph` and
  `Convex.apply_add_smul_eq_bot_of_convex_epigraph` — along a ray the function lies below its
  chords, and a value `⊥` propagates towards a point where the function is below a real;
* `Convex.apply_smul_add_smul_eq_bot_of_convex_epigraph` — a value `⊥` propagates along
  segments towards points of the effective domain;
* `TauCeti.convex_setOf_ne_top` — the effective domain is convex;
* `TauCeti.convexOn_toReal` and `TauCeti.convexOn_univ_toReal` — the real representative is
  convex on the effective domain, hence on all of `E` when `f` is finite;
* `TauCeti.convex_epigraph_coe_mul_iff` — scaling by a positive real preserves convexity of the
  epigraph;
* `TauCeti.setOf_ite_ne_top`, `TauCeti.ite_ne_bot` and `TauCeti.convexOn_iff_convex_epigraph_ite`
  — a real function extended by `⊤` off `Ω` has effective domain `Ω`, never takes the value `⊥`,
  and has convex real epigraph exactly when it is convex on `Ω`;
* `ConvexOn.convex_epigraph_coe` — a real function convex on all of `E` has convex real epigraph.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §4.
-/

public section

namespace TauCeti

open Set

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f : E → EReal}

/-- A convex real epigraph bounds the value at a convex combination by the corresponding
combination of the real representatives of its endpoint values. -/
theorem le_coe_of_convex_epigraph (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {x y : E} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) := by
  simpa using hf (x := (x, (f x).toReal)) (y := (y, (f y).toReal))
    (EReal.le_coe_toReal hx) (EReal.le_coe_toReal hy) ha hb hab

/-- Along a ray from `x`, a function with convex epigraph lies below the chord: if `f x ≤ r` and
`f (x + t • d) ≤ c` with `0 ≤ s ≤ t`, then `f (x + s • d) ≤ (1 - s / t) * r + s / t * c`. -/
theorem _root_.Convex.apply_add_smul_le_of_convex_epigraph {V : Type*} [AddCommMonoid V]
    [Module ℝ V] {f : V → EReal} {x d : V} (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2})
    {r c s t : ℝ} (hr : f x ≤ r) (hc : f (x + t • d) ≤ c) (hs : 0 ≤ s) (hst : s ≤ t) :
    f (x + s • d) ≤ (((1 - s / t) * r + s / t * c : ℝ) : EReal) := by
  rcases (hs.trans hst).eq_or_lt with rfl | ht
  · obtain rfl : s = 0 := le_antisymm hst hs
    simpa using hr
  have h := hf (x := (x, r)) (y := (x + t • d, c)) hr hc (sub_nonneg.2 ((div_le_one ht).2 hst))
    (div_nonneg hs ht.le) (by ring)
  have hpt : (1 - s / t) • x + (s / t) • (x + t • d) = x + s • d := by
    rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne']
    module
  simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, hpt] using h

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

/-- A function with convex real epigraph that is `⊥` at `x₁` and not `⊤` at `x₂` is `⊥` at every
convex combination `a • x₁ + b • x₂` with `0 < a`. -/
theorem _root_.Convex.apply_smul_add_smul_eq_bot_of_convex_epigraph {V : Type*}
    [AddCommGroup V] [Module ℝ V] {f : V → EReal}
    (hf : Convex ℝ {p : V × ℝ | f p.1 ≤ p.2}) {x₁ x₂ : V} (h₁ : f x₁ = ⊥) (h₂ : f x₂ ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) : f (a • x₁ + b • x₂) = ⊥ := by
  have h := hf.apply_add_smul_eq_bot_of_convex_epigraph (x := x₂) (d := x₁ - x₂) (t := 1) (s := a)
    (EReal.le_coe_toReal h₂) (by simpa using h₁) ha (by linarith)
  rwa [show x₂ + a • (x₁ - x₂) = a • x₁ + b • x₂ by rw [← sub_eq_of_eq_add' hab.symm]; module] at h

/-- The effective domain `{x | f x ≠ ⊤}` of a function with convex real epigraph is convex: it is
closed under convex combinations. -/
theorem convex_setOf_ne_top (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {x | f x ≠ ⊤} := fun _ hx _ hy _ _ ha hb hab =>
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (le_coe_of_convex_epigraph hf hx hy ha hb hab)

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
