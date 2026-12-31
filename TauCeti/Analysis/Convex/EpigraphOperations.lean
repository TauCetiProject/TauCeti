/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.EffectiveDomain.Basic

import TauCeti.Data.EReal.Operations

/-!
# Operations preserving convexity of extended-real functions

A function `f : E → EReal` is convex when its real epigraph `{p : E × ℝ | f p.1 ≤ p.2}` is convex.
Pointwise limits preserve this convexity, as do sums in which one summand is never `⊥`,
precomposition with an affine or linear map, and partial minimization `y ↦ ⨅ x, h (x, y)`.

## Main results

* `TauCeti.convex_epigraph_of_tendsto` preserves convexity of the epigraph under pointwise limits.
* `TauCeti.convex_epigraph_add`: the sum of two convex functions, one of which is never `⊥`, is
  convex.
* `Convex.convex_epigraph_add_const`: adding a constant, finite or not, preserves convexity.
* `TauCeti.convex_epigraph_comp_linearMap`: precomposition with a linear map preserves
  convexity.
* `TauCeti.convex_epigraph_comp_affineMap`: precomposition with an affine map preserves
  convexity.
* `TauCeti.convex_epigraph_iInf_prod`: partial minimization of a jointly convex function is
  convex.
* `Convex.convex_epigraph_iInf_add_comp_add`: the value function `y ↦ ⨅ x, f x + g (A x + y)`
  of a perturbed problem is convex.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorems 5.2
  and 5.7.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {E F : Type*}

/-- A pointwise limit of functions `E → EReal` with convex real epigraphs has a convex real
epigraph: if eventually along a nontrivial filter `f i` has a convex real epigraph and
`f i x → g x` for every `x`, then `g` has a convex real epigraph. -/
theorem convex_epigraph_of_tendsto [AddCommMonoid E] [SMul ℝ E] {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → E → EReal}
    {g : E → EReal} (hf : ∀ᶠ i in l, Convex ℝ {p : E × ℝ | f i p.1 ≤ p.2})
    (hg : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := by
  refine convex_epigraph_iff.2 fun x y r s hx hy a b ha hb hab ↦ ?_
  -- It suffices to bound `g (a • x + b • y)` by every real `c > a r + b s`.
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hc
  set δ := c - (a * r + b * s)
  have hlt (v : E) (w : ℝ) (hv : g v ≤ w) : ∀ᶠ i in l, f i v ≤ ((w + δ : ℝ) : EReal) :=
    ((hg v).eventually (gt_mem_nhds (hv.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))))).mono
      fun _ h ↦ h.le
  refine le_of_tendsto (hg _) ?_
  filter_upwards [hf, hlt x r hx, hlt y s hy] with i hi hix hiy
  refine (convex_epigraph_iff.1 hi hix hiy ha hb hab).trans_eq (congrArg _ ?_)
  linear_combination δ * hab

/-- The sum of two functions with convex real epigraphs, one of which never takes the value `⊥`,
has convex real epigraph. -/
theorem convex_epigraph_add [AddCommGroup E] [Module ℝ E] {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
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
    rw [hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hb₁ (hft h₂) ha' hb hab, EReal.bot_add]
    exact bot_le
  rcases eq_or_ne (f x₂) ⊥ with hb₂ | hb₂
  · rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using h₁
    rw [add_comm (a • x₁), hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hb₂ (hft h₁) hb' ha
      (by linarith), EReal.bot_add]
    exact bot_le
  have hgt {x : E} {r : ℝ} (hfb : f x ≠ ⊥) (h : f x + g x ≤ r) : g x ≠ ⊤ := fun h' ↦ by
    rw [h', EReal.add_top_of_ne_bot hfb] at h
    exact EReal.coe_ne_top r (top_le_iff.1 h)
  have hreal {x : E} {r : ℝ} (hfb : f x ≠ ⊥) (h : f x + g x ≤ r) :
      (f x).toReal + (g x).toReal ≤ r := by
    have hf' := hft h
    have hg' := hgt hfb h
    lift f x to ℝ using ⟨hf', hfb⟩ with u hu
    lift g x to ℝ using ⟨hg', hgb x⟩ with v hv
    norm_cast at h ⊢
  have h₁' := hreal hb₁ h₁
  have h₂' := hreal hb₂ h₂
  calc f (a • x₁ + b • x₂) + g (a • x₁ + b • x₂)
      ≤ ((a * (f x₁).toReal + b * (f x₂).toReal : ℝ) : EReal) +
          ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) :=
        add_le_add (le_coe_of_convex_epigraph hf (hft h₁) (hft h₂) ha hb hab)
          (le_coe_of_convex_epigraph hg (hgt hb₁ h₁) (hgt hb₂ h₂) ha hb hab)
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
      norm_cast
      nlinarith

/-- Adding a constant, possibly infinite, to a function with convex real epigraph gives a function
with convex real epigraph. -/
theorem _root_.Convex.convex_epigraph_add_const [AddCommMonoid E] [SMul ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (c : EReal) :
    Convex ℝ {p : E × ℝ | f p.1 + c ≤ p.2} := by
  refine (convex_epigraph_iff (f := fun x ↦ f x + c)).2 fun x y r s hx hy a b ha hb hab ↦ ?_
  induction c with
  | bot => simp
  | coe c =>
    have hshift (v : E) (t : ℝ) : f v + c ≤ t ↔ f v ≤ ((t - c : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
    rw [hshift] at hx hy ⊢
    refine (convex_epigraph_iff.1 hf hx hy ha hb hab).trans_eq (congrArg _ ?_)
    linear_combination -c * hab
  | top =>
    -- Both endpoint values are `⊥`, so `f` lies below every real at the combination.
    have hbot {v : E} {t : ℝ} (h : f v + ⊤ ≤ t) : f v = ⊥ := by
      by_contra hv
      rw [EReal.add_top_of_ne_bot hv] at h
      exact EReal.coe_ne_top t (top_le_iff.1 h)
    have hcomb : f (a • x + b • y) = ⊥ := (EReal.eq_bot_iff_forall_lt _).2 fun t ↦ by
      refine (convex_epigraph_iff.1 hf (r := t - 1) (s := t - 1) (hbot hx ▸ bot_le)
        (hbot hy ▸ bot_le) ha hb hab).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      rw [← add_mul, hab]
      linarith
    simp [hcomb]

/-- Precomposing a function with convex real epigraph with an affine map gives a function with
convex real epigraph. -/
theorem convex_epigraph_comp_affineMap [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {g : F → EReal} (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2}) (A : E →ᵃ[ℝ] F) :
    Convex ℝ {p : E × ℝ | g (A p.1) ≤ p.2} :=
  hg.affine_preimage (A.prodMap (AffineMap.id ℝ ℝ))

variable [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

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

/-- **The value function of a perturbed problem is convex.** If `f : E → EReal` and `g : F → EReal`
have convex real epigraphs, then for every linear `A : E →ₗ[ℝ] F` the value function
`y ↦ ⨅ x, f x + g (A x + y)` has convex real epigraph. -/
theorem _root_.Convex.convex_epigraph_iInf_add_comp_add {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →ₗ[ℝ] F) : Convex ℝ {q : F × ℝ | ⨅ x, f x + g (A x + q.1) ≤ q.2} := by
  -- If `f` takes the value `⊥`, the value function is identically `⊥`.
  by_cases hbf : ∃ x, f x = ⊥
  · obtain ⟨x, hx⟩ := hbf
    have h : {q : F × ℝ | ⨅ x, f x + g (A x + q.1) ≤ q.2} = univ := by
      refine eq_univ_of_forall fun q ↦ ?_
      rw [mem_ofPred_eq]
      exact iInf_le_of_le x (by simp [hx])
    exact h ▸ convex_univ
  push Not at hbf
  have h := convex_epigraph_iInf_prod (h := fun q : E × F ↦ g (A q.1 + q.2) + f q.1) <|
    convex_epigraph_add (f := fun q : E × F ↦ g (A q.1 + q.2)) (g := fun q ↦ f q.1)
      (convex_epigraph_comp_linearMap hg (A.coprod LinearMap.id))
      (convex_epigraph_comp_linearMap hf (LinearMap.fst ℝ E F)) fun _ ↦ hbf _
  simpa only [add_comm (g _)] using h

end TauCeti
