/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.Topology.Instances.EReal

/-!
# Fenchel–Rockafellar duality

Let `E` and `F` be real topological vector spaces, `A : E →L[ℝ] F`, and `f : E → EReal`,
`g : F → EReal`. The *primal value* is `⨅ x, f x + g (A x)` and the *dual objective* at
`u : StrongDual ℝ F` is `-f⋆(-(u ∘ A)) - g⋆(u)`, with Fenchel conjugates for the evaluation
pairings. By the Fenchel–Young inequality every dual value is at most the primal value (weak
duality). If `f` and `g` are convex and `g` is continuous at a point `A x₀` with `f x₀ ≠ ⊤` and
`g (A x₀) ≠ ⊤`, then there is no duality gap and the dual supremum is attained (trivially
so when the primal value is `⊥`).

The proof perturbs the problem: the value function `v y = ⨅ x, f x + g (A x + y)` is convex, and
every continuous linear subgradient `u` of `v` at `0` is a dual solution. By continuity of `g`,
`v` is bounded above near `0`, hence has such a subgradient. The relative-interior form of the
theorem, in finite dimension, is in `TauCeti.Analysis.Convex.FenchelRockafellar.Intrinsic`.

## Main results

* `TauCeti.neg_fenchelConjugate_sub_fenchelConjugate_le`: weak duality for a single dual point
  and a single primal point.
* `TauCeti.iSup_neg_fenchelConjugate_sub_fenchelConjugate_le_iInf`: weak duality.
* `TauCeti.le_neg_fenchelConjugate_sub_fenchelConjugate`: a lower bound for the dual objective
  from an affine minorant of the perturbed objective.
* `TauCeti.convex_epigraph_iInf_add_comp_add`: the value function of the perturbed problem is
  convex.
* `TauCeti.iInf_add_eq_neg_fenchelConjugate_sub_of_mem_subdifferential`: a subgradient of the
  value function at `0` is a dual solution.
* `TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt`: dual attainment under a
  continuity qualification.
* `TauCeti.fenchelRockafellar_of_continuousAt`: **Fenchel–Rockafellar duality** under a
  continuity qualification.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions*, Cambridge University Press, 2010,
  Theorem 4.4.18, p. 177.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Theorem 15.23, p. 255.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., Springer,
  2006, Theorem 3.3.5.

The proof is adapted from `CKMA/Analysis/Convex/Duality/FenchelRockafellar.lean` of the project
[lean-CKMA](https://github.com/bjbraams/lean-CKMA).
-/

public section

namespace TauCeti

open Filter Topology

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- **Weak duality, pointwise.** For every `u : StrongDual ℝ F` and every `x : E`,
`-f⋆(-(u ∘ A)) - g⋆(u) ≤ f x + g (A x)`. -/
theorem neg_fenchelConjugate_sub_fenchelConjugate_le (f : E → EReal) (g : F → EReal)
    (A : E →L[ℝ] F) (u : StrongDual ℝ F) (x : E) :
    -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g u ≤ f x + g (A x) := by
  set Φ := fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A))
  set Ψ := fenchelConjugate (topDualPairing ℝ F).flip g u
  rcases eq_or_ne (f x) ⊥ with hfb | hfb
  · simp [Φ, fenchelConjugate_eq_top_of_eq_bot _ hfb]
  rcases eq_or_ne (g (A x)) ⊥ with hgb | hgb
  · simp [Ψ, fenchelConjugate_eq_top_of_eq_bot _ hgb]
  rcases eq_or_ne (f x) ⊤ with hft | hft
  · simp [hft, EReal.top_add_of_ne_bot hgb]
  rcases eq_or_ne (g (A x)) ⊤ with hgt | hgt
  · simp [hgt, EReal.add_top_of_ne_bot hfb]
  have hΦ : ((-(u (A x)) : ℝ) : EReal) - f x ≤ Φ := by
    simpa using sub_le_fenchelConjugate (topDualPairing ℝ E).flip f x (-(u.comp A))
  have hΨ : ((u (A x) : ℝ) : EReal) - g (A x) ≤ Ψ := by
    simpa using sub_le_fenchelConjugate (topDualPairing ℝ F).flip g (A x) u
  rcases eq_or_ne Φ ⊤ with hΦt | hΦt
  · simp [hΦt]
  rcases eq_or_ne Ψ ⊤ with hΨt | hΨt
  · simp [hΨt]
  have hΦb := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hft (-(u.comp A))
  have hΨb := fenchelConjugate_ne_bot (topDualPairing ℝ F).flip hgt u
  lift f x to ℝ using ⟨hft, hfb⟩ with a ha
  lift g (A x) to ℝ using ⟨hgt, hgb⟩ with b hb
  lift Φ to ℝ using ⟨hΦt, hΦb⟩ with c hc
  lift Ψ to ℝ using ⟨hΨt, hΨb⟩ with d hd
  norm_cast at hΦ hΨ ⊢
  linarith

/-- **Weak duality.** The dual supremum `⨆ u, -f⋆(-(u ∘ A)) - g⋆(u)` is at most the primal value
`⨅ x, f x + g (A x)`, with no hypothesis on `f`, `g` or `A`. -/
theorem iSup_neg_fenchelConjugate_sub_fenchelConjugate_le_iInf (f : E → EReal) (g : F → EReal)
    (A : E →L[ℝ] F) :
    (⨆ u : StrongDual ℝ F, -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g u) ≤ ⨅ x, f x + g (A x) :=
  iSup_le fun u ↦ le_iInf (neg_fenchelConjugate_sub_fenchelConjugate_le f g A u)

/-- **A lower bound for the dual objective.** If `p + u y ≤ f x + g (A x + y)` for all `x` and
`y`, and `f x₀ ≠ ⊤` and `g z₀ ≠ ⊤` for some `x₀`, `z₀`, then `p ≤ -f⋆(-(u ∘ A)) - g⋆(u)`. -/
theorem le_neg_fenchelConjugate_sub_fenchelConjugate {f : E → EReal} {g : F → EReal}
    {A : E →L[ℝ] F} {u : StrongDual ℝ F} {p : ℝ} (h : ∀ x y, (p + u y : ℝ) ≤ f x + g (A x + y))
    {x₀ : E} {z₀ : F} (hfx₀ : f x₀ ≠ ⊤) (hgz₀ : g z₀ ≠ ⊤) :
    (p : EReal) ≤ -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g u := by
  set Φ := fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A))
  set Ψ := fenchelConjugate (topDualPairing ℝ F).flip g u
  have hΦb : Φ ≠ ⊥ := fenchelConjugate_ne_bot _ hfx₀ _
  have hΨb : Ψ ≠ ⊥ := fenchelConjugate_ne_bot _ hgz₀ _
  rw [← EReal.neg_add (.inl hΦb) (.inr hΨb), EReal.le_neg]
  refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
  simp only [Φ, Ψ, fenchelConjugate_apply] at ha hb
  obtain ⟨x, hx⟩ := lt_iSup_iff.1 ha
  obtain ⟨z, hz⟩ := lt_iSup_iff.1 hb
  simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply,
    ContinuousLinearMap.comp_apply] at hx hz
  have hxz := h x (z - A x)
  rw [add_sub_cancel] at hxz
  have hft : f x ≠ ⊤ := fun h' ↦ by simp [h'] at hx
  have hgt : g z ≠ ⊤ := fun h' ↦ by simp [h'] at hz
  have hfb : f x ≠ ⊥ := fun h' ↦ by
    rw [h', EReal.bot_add, le_bot_iff] at hxz
    exact EReal.coe_ne_bot _ hxz
  have hgb : g z ≠ ⊥ := fun h' ↦ by
    rw [h', EReal.add_bot, le_bot_iff] at hxz
    exact EReal.coe_ne_bot _ hxz
  lift f x to ℝ using ⟨hft, hfb⟩ with fx hfx
  lift g z to ℝ using ⟨hgt, hgb⟩ with gz hgz
  have ha' : a ≠ ⊤ := ne_top_of_lt hx
  have hb' : b ≠ ⊤ := ne_top_of_lt hz
  rcases eq_or_ne a ⊥ with rfl | ha''
  · simp
  rcases eq_or_ne b ⊥ with rfl | hb''
  · simp
  lift a to ℝ using ⟨ha', ha''⟩
  lift b to ℝ using ⟨hb', hb''⟩
  norm_cast at hx hz hxz ⊢
  simp only [map_sub] at hxz
  linarith

omit [TopologicalSpace E] [TopologicalSpace F] in
/-- **The value function of the perturbed problem is convex.** If `f : E → EReal` and
`g : F → EReal` have convex real epigraphs and `g` never takes the value `⊥`, then for every linear
`A : E →ₗ[ℝ] F` the value function `y ↦ ⨅ x, f x + g (A x + y)` has convex real epigraph. -/
theorem convex_epigraph_iInf_add_comp_add {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (hbg : ∀ z, g z ≠ ⊥) (A : E →ₗ[ℝ] F) :
    Convex ℝ {q : F × ℝ | ⨅ x, f x + g (A x + q.1) ≤ q.2} :=
  convex_epigraph_iInf_prod (h := fun q : E × F ↦ f q.1 + g (A q.1 + q.2)) <|
    convex_epigraph_add (f := fun q : E × F ↦ f q.1) (g := fun q ↦ g (A q.1 + q.2))
      (convex_epigraph_comp_linearMap hf (LinearMap.fst ℝ E F))
      (convex_epigraph_comp_linearMap hg (A.coprod LinearMap.id)) fun _ ↦ hbg _

/-- **Subgradients of the value function are dual solutions.** If `u : StrongDual ℝ F` is a
subgradient at `0` of the value function `y ↦ ⨅ x, f x + g (A x + y)` of the perturbed problem,
then the primal value `⨅ x, f x + g (A x)` equals the dual objective `-f⋆(-(u ∘ A)) - g⋆(u)` at
`u`. -/
theorem iInf_add_eq_neg_fenchelConjugate_sub_of_mem_subdifferential {f : E → EReal}
    {g : F → EReal} {A : E →L[ℝ] F} {u : StrongDual ℝ F}
    (hu : u ∈ subdifferential (topDualPairing ℝ F).flip (fun y ↦ ⨅ x, f x + g (A x + y)) 0) :
    (⨅ x, f x + g (A x)) =
      -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g u := by
  obtain ⟨hpb, hpt, hle⟩ := (mem_subdifferential_iff _).1 hu
  simp only [add_zero] at hpb hpt hle
  set p := ⨅ x, f x + g (A x)
  -- The primal value is finite, so some `x` has `f x` and `g (A x)` finite.
  obtain ⟨x₀, hx₀⟩ : ∃ x, f x + g (A x) ≠ ⊤ := by simpa [p, iInf_eq_top] using hpt
  have hx₀b : f x₀ + g (A x₀) ≠ ⊥ := fun h ↦ hpb (le_bot_iff.1 (h ▸ iInf_le _ x₀))
  have hfb : f x₀ ≠ ⊥ := fun h ↦ hx₀b (by simp [h])
  have hgb : g (A x₀) ≠ ⊥ := fun h ↦ hx₀b (by simp [h])
  obtain ⟨hfx₀, hgx₀⟩ := (EReal.add_ne_top_iff_ne_top₂ hfb hgb).1 hx₀
  refine le_antisymm ?_ (le_iInf (neg_fenchelConjugate_sub_fenchelConjugate_le f g A u))
  rw [← EReal.coe_toReal hpt hpb]
  refine le_neg_fenchelConjugate_sub_fenchelConjugate (fun x y ↦ ?_) hfx₀ hgx₀
  have h := hle y
  rw [← EReal.coe_toReal hpt hpb] at h
  simpa using h.trans (iInf_le (fun x ↦ f x + g (A x + y)) x)

variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **Dual attainment under a continuity qualification.** Let `f : E → EReal` and `g : F → EReal`
have convex real epigraphs, and `A : E →L[ℝ] F`. If `f x₀ ≠ ⊤`, `g (A x₀) ≠ ⊤` and `g` is
continuous at `A x₀`, then the primal value `⨅ x, f x + g (A x)` equals the dual objective
`-f⋆(-(u ∘ A)) - g⋆(u)` at some `u : StrongDual ℝ F`. -/
theorem exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt {f : E → EReal}
    {g : F → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2}) (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : f x₀ ≠ ⊤)
    (hgx₀ : g (A x₀) ≠ ⊤) (hc : ContinuousAt g (A x₀)) :
    ∃ u : StrongDual ℝ F, (⨅ x, f x + g (A x)) =
      -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g u := by
  set p := ⨅ x, f x + g (A x)
  -- If `p = ⊥`, every dual value is `⊥` by weak duality.
  rcases eq_or_ne p ⊥ with hp | hp
  · exact ⟨0, le_antisymm ((le_of_eq hp).trans bot_le)
      (le_iInf (neg_fenchelConjugate_sub_fenchelConjugate_le f g A 0))⟩
  -- `g` is bounded above near `A x₀`; as `p ≠ ⊥`, neither `f` nor `g` takes the value `⊥`.
  obtain ⟨N, hN⟩ := hc.exists_eventually_le_real_of_ne_top hgx₀
  have hbf (x : E) : f x ≠ ⊥ := fun h ↦ hp (le_bot_iff.1 ((iInf_le _ x).trans (by simp [h])))
  have hbg : ∀ z, g z ≠ ⊥ := apply_ne_bot_of_eventually_le hg
    (fun h ↦ hp (le_bot_iff.1 ((iInf_le _ x₀).trans (by simp [h])))) hN
  -- The value function `v y = ⨅ x, f x + g (A x + y)` of the perturbed problem is bounded above
  -- near `0`, by the bound on `g` near `A x₀`, so it has a subgradient at `0`.
  set v : F → EReal := fun y ↦ ⨅ x, f x + g (A x + y)
  have hv0 : v 0 = p := by simp [v, p]
  have hshift : Tendsto (fun y : F ↦ A x₀ + y) (𝓝 0) (𝓝 (A x₀)) := by
    simpa using (tendsto_const_nhds (x := A x₀)).add (tendsto_id (x := 𝓝 (0 : F)))
  have hM : ∀ᶠ y in 𝓝 (0 : F), v y ≤ ((f x₀).toReal + N : ℝ) := by
    filter_upwards [hshift.eventually hN] with y hy
    refine (iInf_le _ x₀).trans ?_
    rw [EReal.coe_add, ← EReal.coe_toReal hfx₀ (hbf x₀)]
    exact add_le_add_right hy _
  obtain ⟨u, hu⟩ := nonempty_subdifferential_of_eventually_le
    (convex_epigraph_iInf_add_comp_add hf hg hbg A) (hv0 ▸ hp) hM
  exact ⟨u, iInf_add_eq_neg_fenchelConjugate_sub_of_mem_subdifferential hu⟩

/-- **Fenchel–Rockafellar duality under a continuity qualification.** Let `f : E → EReal` and
`g : F → EReal` have convex real epigraphs, and `A : E →L[ℝ] F`. If `f x₀ ≠ ⊤`,
`g (A x₀) ≠ ⊤` and `g` is continuous at `A x₀`, then
`⨅ x, f x + g (A x) = ⨆ u, -f⋆(-(u ∘ A)) - g⋆(u)`, and if this common value is not `⊥` the
supremum is attained. -/
theorem fenchelRockafellar_of_continuousAt {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : f x₀ ≠ ⊤) (hgx₀ : g (A x₀) ≠ ⊤)
    (hc : ContinuousAt g (A x₀)) :
    (⨅ x, f x + g (A x)) = (⨆ u : StrongDual ℝ F,
        -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
          fenchelConjugate (topDualPairing ℝ F).flip g u) ∧
      ((⨅ x, f x + g (A x)) ≠ ⊥ → ∃ u : StrongDual ℝ F, (⨅ x, f x + g (A x)) =
        -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
          fenchelConjugate (topDualPairing ℝ F).flip g u) := by
  obtain ⟨u, hu⟩ := exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt hf hg A hfx₀ hgx₀ hc
  exact ⟨le_antisymm (hu.trans_le (le_iSup_of_le u le_rfl))
    (iSup_neg_fenchelConjugate_sub_fenchelConjugate_le_iInf f g A), fun _ ↦ ⟨u, hu⟩⟩

end TauCeti
