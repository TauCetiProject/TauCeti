/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.EffectiveDomain
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import TauCeti.Data.EReal.Operations

/-!
# Operations preserving convexity of extended-real functions

A function `f : E → EReal` is convex when its real epigraph `{p : E × ℝ | f p.1 ≤ p.2}` is convex.
This file shows that this convexity is preserved by sums in which one summand is never `⊥`, by
precomposition with a linear map, and by partial minimization `y ↦ ⨅ x, h (x, y)`. In a real
topological vector space, a convex function that is bounded above near a point where it is not
`⊥` is nowhere `⊥`.

## Main results

* `TauCeti.apply_smul_add_smul_eq_bot_of_convex_epigraph`: the value `⊥` at one point propagates
  along segments towards points of the effective domain.
* `TauCeti.convex_epigraph_add`: the sum of two convex functions, one of which is never `⊥`, is
  convex.
* `TauCeti.convex_epigraph_comp_linearMap`: precomposition with a linear map preserves
  convexity.
* `TauCeti.convex_epigraph_iInf_prod`: partial minimization of a jointly convex function is
  convex.
* `TauCeti.apply_ne_bot_of_eventually_le`: a convex function bounded above near a point where it
  is not `⊥` takes the value `⊥` nowhere.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorems 5.2, 5.7
  and 7.2.
-/

@[expose] public section

namespace TauCeti

open Set Filter Topology

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A function with convex real epigraph that is `⊥` at `x₁` and not `⊤` at `x₂` is `⊥` at every
convex combination `a • x₁ + b • x₂` with `0 < a`. -/
theorem apply_smul_add_smul_eq_bot_of_convex_epigraph {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x₁ x₂ : E} (h₁ : f x₁ = ⊥) (h₂ : f x₂ ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) : f (a • x₁ + b • x₂) = ⊥ := by
  have h := hf.apply_add_smul_eq_bot_of_convex_epigraph (x := x₂) (d := x₁ - x₂) (t := 1) (s := a)
    (EReal.le_coe_toReal h₂) (by simpa using h₁) ha (by linarith)
  rwa [show x₂ + a • (x₁ - x₂) = a • x₁ + b • x₂ by rw [← sub_eq_of_eq_add' hab.symm]; module] at h

/-- The sum of two functions with convex real epigraphs, one of which never takes the value `⊥`,
has convex real epigraph. -/
theorem convex_epigraph_add {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgb : ∀ x, g x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | f p.1 + g p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at h₁ h₂ ⊢
  have hft {x : E} {r : ℝ} (h : f x + g x ≤ r) : f x ≠ ⊤ := fun h' ↦ by
    rw [h', EReal.top_add_of_ne_bot (hgb x)] at h
    exact EReal.coe_ne_top r (top_le_iff.1 h)
  -- If `f` is `⊥` at an endpoint with positive weight, it is `⊥` at the combination.
  rcases eq_or_ne (f x₁) ⊥ with hb₁ | hb₁
  · rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using h₂
    rw [apply_smul_add_smul_eq_bot_of_convex_epigraph hf hb₁ (hft h₂) ha' hb hab, EReal.bot_add]
    exact bot_le
  rcases eq_or_ne (f x₂) ⊥ with hb₂ | hb₂
  · rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using h₁
    rw [add_comm (a • x₁), apply_smul_add_smul_eq_bot_of_convex_epigraph hf hb₂ (hft h₁) hb' ha
      (by linarith), EReal.bot_add]
    exact bot_le
  have hgt {x : E} {r : ℝ} (hfb : f x ≠ ⊥) (h : f x + g x ≤ r) : g x ≠ ⊤ := fun h' ↦ by
    rw [h', EReal.add_top_of_ne_bot hfb] at h
    exact EReal.coe_ne_top r (top_le_iff.1 h)
  have hreal {x : E} {r : ℝ} (hfb : f x ≠ ⊥) (h : f x + g x ≤ r) :
      (f x).toReal + (g x).toReal ≤ r := by
    have hf' := hft h
    have hg' := hgt hfb h
    rwa [← EReal.coe_toReal hf' hfb, ← EReal.coe_toReal hg' (hgb x), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
  have h₁' := hreal hb₁ h₁
  have h₂' := hreal hb₂ h₂
  calc f (a • x₁ + b • x₂) + g (a • x₁ + b • x₂)
      ≤ ((a * (f x₁).toReal + b * (f x₂).toReal : ℝ) : EReal) +
          ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) :=
        add_le_add (le_coe_of_convex_epigraph hf (hft h₁) (hft h₂) ha hb hab)
          (le_coe_of_convex_epigraph hg (hgt hb₁ h₁) (hgt hb₂ h₂) ha hb hab)
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith

/-- Precomposing a function with convex real epigraph with a linear map gives a function with
convex real epigraph. -/
theorem convex_epigraph_comp_linearMap {g : F → EReal} (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (L : E →ₗ[ℝ] F) : Convex ℝ {p : E × ℝ | g (L p.1) ≤ p.2} :=
  hg.linear_preimage (L.prodMap LinearMap.id)

/-- **Partial minimization.** If `h : E × F → EReal` has convex real epigraph, then so does
`y ↦ ⨅ x, h (x, y)`. -/
theorem convex_epigraph_iInf_prod {h : E × F → EReal}
    (hh : Convex ℝ {p : (E × F) × ℝ | h p.1 ≤ p.2}) :
    Convex ℝ {p : F × ℝ | ⨅ x, h (x, p.1) ≤ p.2} := by
  rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at h₁ h₂ ⊢
  refine EReal.le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨x₁, hx₁⟩ :=
    iInf_lt_iff.1 (h₁.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₁ hε)))
  obtain ⟨x₂, hx₂⟩ :=
    iInf_lt_iff.1 (h₂.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₂ hε)))
  have hmem := hh (x := ((x₁, y₁), r₁ + ε)) (y := ((x₂, y₂), r₂ + ε)) hx₁.le hx₂.le ha hb hab
  simp only [mem_ofPred_eq, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul] at hmem
  calc ⨅ x, h (x, a • y₁ + b • y₂) ≤ h (a • x₁ + b • x₂, a • y₁ + b • y₂) := iInf_le _ _
    _ ≤ ((a * (r₁ + ε) + b * (r₂ + ε) : ℝ) : EReal) := hmem
    _ = ((a * r₁ + b * r₂ : ℝ) : EReal) + ε := by
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linear_combination ε * hab

variable [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- A function with convex real epigraph on a real topological vector space that is bounded above
near a point where it is not `⊥` takes the value `⊥` nowhere. -/
theorem apply_ne_bot_of_eventually_le {f : F → EReal} (hf : Convex ℝ {p : F × ℝ | f p.1 ≤ p.2})
    {x : F} (hx : f x ≠ ⊥) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (y : F) : f y ≠ ⊥ := by
  intro hy
  -- A point `z = x - c • (y - x)` with `c > 0` and `f z ≤ M` lies on the far side of `x`.
  have hcont : Tendsto (fun c : ℝ ↦ x - c • (y - x)) (𝓝 0) (𝓝 x) := by
    simpa using tendsto_const_nhds.sub ((continuous_id.smul continuous_const).tendsto' 0 0
      (zero_smul ℝ (y - x)))
  obtain ⟨c, hcM, hc⟩ :=
    ((hcont.eventually hM).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists
      (f := 𝓝[>] (0 : ℝ))
  have hc : 0 < c := hc
  -- Along the ray from `z` through `y`, the value `⊥` at `y` propagates back to `x`.
  have hbot := hf.apply_add_smul_eq_bot_of_convex_epigraph (x := x - c • (y - x)) (d := y - x)
    (t := 1 + c) (s := c) hcM (by convert hy using 2; module) hc (by linarith)
  exact hx (by convert hbot using 2; module)

end TauCeti
