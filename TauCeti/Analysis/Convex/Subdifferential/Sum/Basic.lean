/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelRockafellar

/-!
# The subdifferential of a sum and of a composition with a linear map

Let `f : E → EReal` and `g : F → EReal` have convex real epigraphs on real topological vector
spaces and let `A : E →L[ℝ] F`. Subgradients are taken for the evaluation pairings
`(topDualPairing ℝ E).flip` and `(topDualPairing ℝ F).flip`. If `g` is continuous at a point
`A x₀` with `f x₀ ≠ ⊤` and `g (A x₀) ≠ ⊤`, then at every `x`
`∂(f + g ∘ A)(x) = ∂f(x) + {u ∘ A | u ∈ ∂g(A x)}`
(`TauCeti.subdifferential_add_comp_of_continuousAt`). The case `A = id` is the
Moreau–Rockafellar sum rule and the case `f = 0` is the chain rule for a continuous linear map.

The inclusion `⊇` needs no hypothesis and holds for every pairing. For `⊆`, let `ξ` be a
subgradient of `f + g ∘ A` at `x`. Then `x` minimizes `(f - ξ) + g ∘ A`, the dual problem of
Fenchel–Rockafellar duality has a solution `u`, and equality in the two Fenchel–Young
inequalities shows `-(u ∘ A) ∈ ∂(f - ξ)(x)` and `u ∈ ∂g(A x)`, so `ξ = (ξ - u ∘ A) + u ∘ A`
splits as required.

## Main results

* `TauCeti.add_mem_subdifferential_add` and `TauCeti.subdifferential_add_subdifferential_subset`:
  subgradients of the summands add to a subgradient of the sum, for every pairing and all
  functions.
* `TauCeti.mem_subdifferential_comp_of_forall_apply_eq` and
  `TauCeti.comp_mem_subdifferential_comp`: a subgradient of `g` at `A x` pulls back to a
  subgradient of `g ∘ A` at `x`; for a continuous linear map `A` the pullback is `u ↦ u ∘ A`.
* `TauCeti.mem_subdifferential_comp_fst_add_comp_snd_iff`: the subgradients of
  `(x, y) ↦ f x + g y` are the functionals whose restrictions to the two factors are subgradients
  of `f` and of `g`.
* `TauCeti.mem_subdifferential_zero_iff` and `TauCeti.subdifferential_zero_topDualPairing_flip`:
  the subgradients of the zero function are the elements annihilated by the pairing; for the
  evaluation pairing only `0`.
* `TauCeti.mem_subdifferential_of_add_eq_neg_fenchelConjugate_sub`: a primal point and a dual
  point with equal finite values satisfy the optimality conditions `-(u ∘ A) ∈ ∂f(x)` and
  `u ∈ ∂g(A x)`.
* `TauCeti.subdifferential_add_comp_of_continuousAt`: the rule for `f + g ∘ A`.
* `TauCeti.subdifferential_add_of_continuousAt`: **the sum rule** under a continuity
  qualification.
* `TauCeti.subdifferential_comp_of_continuousAt`: **the chain rule** for a continuous linear map
  under a continuity qualification.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, Theorem 4.1.19, p. 135.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Corollary 16.48, p. 277.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., Springer,
  2006, Theorem 4.1.6 (the source of the proof by dual attainment).

The proof of the sum rule is adapted from `CKMA/Analysis/Convex/Duality/Sum.lean` of
B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>).
-/

public section

namespace TauCeti

open scoped Pointwise

section Pairing

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal} {x : E} {y y₁ y₂ : F}

/-- Subgradients of the summands add to a subgradient of the sum, for every pairing and all
functions. -/
theorem add_mem_subdifferential_add (h₁ : y₁ ∈ subdifferential B f x)
    (h₂ : y₂ ∈ subdifferential B g x) : y₁ + y₂ ∈ subdifferential B (f + g) x := by
  refine (mem_subdifferential_iff B).2 ⟨?_, ?_, fun x' => ?_⟩
  · exact EReal.add_ne_bot_iff.2
      ⟨ne_bot_of_mem_subdifferential B h₁, ne_bot_of_mem_subdifferential B h₂⟩
  · exact EReal.add_ne_top (ne_top_of_mem_subdifferential B h₁)
      (ne_top_of_mem_subdifferential B h₂)
  · have h := add_le_add (add_le_of_mem_subdifferential B h₁ x')
      (add_le_of_mem_subdifferential B h₂ x')
    rw [add_add_add_comm, ← EReal.coe_add, ← map_add] at h
    exact h

/-- The sum of the subdifferentials of two functions at a point is contained in the
subdifferential of their sum, for every pairing and all functions. -/
theorem subdifferential_add_subdifferential_subset (f g : E → EReal) (x : E) :
    subdifferential B f x + subdifferential B g x ⊆ subdifferential B (f + g) x := by
  rintro _ ⟨y₁, h₁, y₂, h₂, rfl⟩
  exact add_mem_subdifferential_add B h₁ h₂

/-- The subgradients of the zero function are the elements that the pairing annihilates. -/
theorem mem_subdifferential_zero_iff :
    y ∈ subdifferential B (0 : E → EReal) x ↔ ∀ z, B z y = 0 := by
  rw [mem_subdifferential_iff]
  refine ⟨fun h z => le_antisymm ?_ ?_, fun h => ⟨EReal.zero_ne_bot, EReal.zero_ne_top,
    fun x' => by simp only [Pi.zero_apply, h, EReal.coe_zero, add_zero, le_refl]⟩⟩
  · simpa using h.2.2 (x + z)
  · simpa using h.2.2 (x - z)

/-- A subgradient of `g` at `A x` gives a subgradient of `g ∘ A` at `x`, for an arbitrary map `A`:
if `y` pairs with `z - x` as `y'` pairs with `A z - A x` for every `z`, and `y'` is a subgradient
of `g` at `A x`, then `y` is a subgradient of `g ∘ A` at `x`. -/
theorem mem_subdifferential_comp_of_forall_apply_eq {E' F' : Type*} [AddCommGroup E']
    [Module ℝ E'] [AddCommMonoid F'] [Module ℝ F'] {B' : E' →ₗ[ℝ] F' →ₗ[ℝ] ℝ} {g : E' → EReal}
    {A : E → E'} {y' : F'} (hA : ∀ z, B (z - x) y = B' (A z - A x) y')
    (h : y' ∈ subdifferential B' g (A x)) : y ∈ subdifferential B (g ∘ A) x := by
  refine (mem_subdifferential_iff B).2 ⟨ne_bot_of_mem_subdifferential B' h,
    ne_top_of_mem_subdifferential B' h, fun x' => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hA]
  exact add_le_of_mem_subdifferential B' h (A x')

end Pairing

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- For the evaluation pairing, the only subgradient of the zero function is `0`. -/
@[simp]
theorem subdifferential_zero_topDualPairing_flip (x : E) :
    subdifferential (topDualPairing ℝ E).flip (0 : E → EReal) x = {0} := by
  ext u
  rw [mem_subdifferential_zero_iff, Set.mem_singleton_iff, ContinuousLinearMap.ext_iff]
  simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply]

/-- For a continuous linear map `A`, a continuous linear subgradient `u` of `g` at `A x` gives the
subgradient `u ∘ A` of `g ∘ A` at `x`, for all functions. -/
theorem comp_mem_subdifferential_comp {g : F → EReal} (A : E →L[ℝ] F) {x : E}
    {u : StrongDual ℝ F} (h : u ∈ subdifferential (topDualPairing ℝ F).flip g (A x)) :
    u.comp A ∈ subdifferential (topDualPairing ℝ E).flip (g ∘ A) x :=
  mem_subdifferential_comp_of_forall_apply_eq _
    (fun z => by simp only [LinearMap.flip_apply, topDualPairing_apply,
      ContinuousLinearMap.comp_apply, LinearMap.sub_apply, map_sub]) h

/-- **Subgradients of a separable sum.** A continuous linear functional `φ` on `E × F` is a
subgradient of `(p ↦ f p.1 + g p.2)` at `(x, y)` exactly when its restrictions `φ ∘ inl` and
`φ ∘ inr` to the two factors are subgradients of `f` at `x` and of `g` at `y`, for all
functions. -/
theorem mem_subdifferential_comp_fst_add_comp_snd_iff {f : E → EReal} {g : F → EReal} {x : E}
    {y : F} {φ : StrongDual ℝ (E × F)} :
    φ ∈ subdifferential (topDualPairing ℝ (E × F)).flip (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) ↔
      φ.comp (ContinuousLinearMap.inl ℝ E F) ∈ subdifferential (topDualPairing ℝ E).flip f x ∧
        φ.comp (ContinuousLinearMap.inr ℝ E F) ∈ subdifferential (topDualPairing ℝ F).flip g y := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨hb, ht, hle⟩ := (mem_subdifferential_iff _).1 h
    simp only [Pi.add_apply, Function.comp_apply] at hb ht hle
    have hfb : f x ≠ ⊥ := fun h' ↦ hb (by rw [h', EReal.bot_add])
    have hgb : g y ≠ ⊥ := fun h' ↦ hb (by rw [h', EReal.add_bot])
    have hft : f x ≠ ⊤ := fun h' ↦ ht (by rw [h', EReal.top_add_of_ne_bot hgb])
    have hgt : g y ≠ ⊤ := fun h' ↦ ht (by rw [h', EReal.add_top_of_ne_bot hfb])
    -- Moving along one factor, cancel the finite value of the other summand.
    have hl {a b c : ℝ} {z : EReal} (h : (a : EReal) + b + c ≤ z + b) : (a : EReal) + c ≤ z := by
      induction z using EReal.rec with
      | bot => simp at h
      | coe z => norm_cast at h ⊢; linarith
      | top => exact le_top
    have hr {a b c : ℝ} {z : EReal} (h : (a : EReal) + b + c ≤ a + z) : (b : EReal) + c ≤ z := by
      induction z using EReal.rec with
      | bot => simp at h
      | coe z => norm_cast at h ⊢; linarith
      | top => exact le_top
    lift f x to ℝ using ⟨hft, hfb⟩ with a ha
    lift g y to ℝ using ⟨hgt, hgb⟩ with b hb'
    refine ⟨(mem_subdifferential_iff _).2 ⟨by simp [← ha], by simp [← ha], fun x' ↦ ?_⟩,
      (mem_subdifferential_iff _).2 ⟨by simp [← hb'], by simp [← hb'], fun y' ↦ ?_⟩⟩
    · have h' := hle (x', y)
      rw [← hb'] at h'
      simp only [← ha, LinearMap.flip_apply, topDualPairing_apply, Prod.mk_sub_mk,
        sub_self] at h' ⊢
      exact hl h'
    · have h' := hle (x, y')
      rw [← ha] at h'
      simp only [← hb', LinearMap.flip_apply, topDualPairing_apply, Prod.mk_sub_mk,
        sub_self] at h' ⊢
      exact hr h'
  · have h := add_mem_subdifferential_add _
      (comp_mem_subdifferential_comp (ContinuousLinearMap.fst ℝ E F) (x := (x, y)) h₁)
      (comp_mem_subdifferential_comp (ContinuousLinearMap.snd ℝ E F) (x := (x, y)) h₂)
    rw [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h
    convert h using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simpa using (φ.comp_inl_add_comp_inr p).symm

/-- **Optimality conditions from equal primal and dual values.** If the primal objective at `x`
equals the dual objective at `u`, `f x + g (A x) = -f⋆(-(u ∘ A)) - g⋆(u)`, and this value is
finite, then `-(u ∘ A)` is a subgradient of `f` at `x` and `u` is a subgradient of `g` at
`A x`. -/
theorem mem_subdifferential_of_add_eq_neg_fenchelConjugate_sub {f : E → EReal} {g : F → EReal}
    {A : E →L[ℝ] F} {u : StrongDual ℝ F} {x : E}
    (h : f x + g (A x) = -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
      fenchelConjugate (topDualPairing ℝ F).flip g u)
    (hb : f x + g (A x) ≠ ⊥) (ht : f x + g (A x) ≠ ⊤) :
    -(u.comp A) ∈ subdifferential (topDualPairing ℝ E).flip f x ∧
      u ∈ subdifferential (topDualPairing ℝ F).flip g (A x) := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq,
    mem_subdifferential_iff_add_fenchelConjugate_eq]
  set Φ := fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A))
  set Ψ := fenchelConjugate (topDualPairing ℝ F).flip g u
  have hfb : f x ≠ ⊥ := fun h' ↦ hb (by rw [h', EReal.bot_add])
  have hgb : g (A x) ≠ ⊥ := fun h' ↦ hb (by rw [h', EReal.add_bot])
  have hft : f x ≠ ⊤ := fun h' ↦ ht (by rw [h', EReal.top_add_of_ne_bot hgb])
  have hgt : g (A x) ≠ ⊤ := fun h' ↦ ht (by rw [h', EReal.add_top_of_ne_bot hfb])
  have hΦb : Φ ≠ ⊥ := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hft (-(u.comp A))
  have hΨb : Ψ ≠ ⊥ := fenchelConjugate_ne_bot (topDualPairing ℝ F).flip hgt u
  have hΦt : Φ ≠ ⊤ := fun h' ↦ hb (by rw [h, h', EReal.neg_top, EReal.bot_sub])
  have hΨt : Ψ ≠ ⊤ := fun h' ↦ hb (by rw [h, h', EReal.sub_top])
  -- The two Fenchel–Young inequalities; their sum is an equality by `h`.
  have hΦ : ((-(u (A x)) : ℝ) : EReal) - f x ≤ Φ := by
    simpa using sub_le_fenchelConjugate (topDualPairing ℝ E).flip f x (-(u.comp A))
  have hΨ : ((u (A x) : ℝ) : EReal) - g (A x) ≤ Ψ := by
    simpa using sub_le_fenchelConjugate (topDualPairing ℝ F).flip g (A x) u
  simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply,
    ContinuousLinearMap.comp_apply]
  lift f x to ℝ using ⟨hft, hfb⟩ with a ha
  lift g (A x) to ℝ using ⟨hgt, hgb⟩ with b hb'
  lift Φ to ℝ using ⟨hΦt, hΦb⟩ with c hc
  lift Ψ to ℝ using ⟨hΨt, hΨb⟩ with d hd
  norm_cast at h hΦ hΨ ⊢
  constructor <;> linarith

variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **The subdifferential of `f + g ∘ A` under a continuity qualification.** Let `f : E → EReal`
and `g : F → EReal` have convex real epigraphs, and `A : E →L[ℝ] F`. If `f x₀ ≠ ⊤`,
`g (A x₀) ≠ ⊤` and `g` is continuous at `A x₀`, then at every `x` the subgradients of
`f + g ∘ A` are the sums of a subgradient of `f` at `x` and of `u ∘ A` for a subgradient `u` of
`g` at `A x`. -/
theorem subdifferential_add_comp_of_continuousAt {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : f x₀ ≠ ⊤) (hgx₀ : g (A x₀) ≠ ⊤)
    (hc : ContinuousAt g (A x₀)) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (f + g ∘ A) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        (fun u : StrongDual ℝ F => u.comp A) ''
          subdifferential (topDualPairing ℝ F).flip g (A x) := by
  refine Set.Subset.antisymm (fun ξ hξ => ?_) ?_
  · set B := (topDualPairing ℝ E).flip
    -- Tilt by `ξ`: then `0` is a subgradient at `x`, so `x` minimizes `(f - ξ) + g ∘ A`.
    have h0 : (0 : StrongDual ℝ E) ∈
        subdifferential B (fun z => (f + g ∘ A) z + ((B z (-ξ) + 0 : ℝ) : EReal)) x :=
      (mem_subdifferential_add_affine_iff B (-ξ) 0).2 (by rwa [zero_sub, neg_neg])
    have hre : (fun z => (f + g ∘ A) z + ((B z (-ξ) + 0 : ℝ) : EReal)) =
        fun z => f z + ((B z (-ξ) + 0 : ℝ) : EReal) + g (A z) :=
      funext fun z => add_right_comm (f z) (g (A z)) _
    rw [hre] at h0
    have hmin : (⨅ z, f z + ((B z (-ξ) + 0 : ℝ) : EReal) + g (A z)) =
        f x + ((B x (-ξ) + 0 : ℝ) : EReal) + g (A x) :=
      le_antisymm (iInf_le _ x) (le_iInf fun z => by
        simpa only [map_zero, EReal.coe_zero, add_zero] using
          add_le_of_mem_subdifferential B h0 z)
    -- A dual solution `u` splits `ξ`.
    obtain ⟨u, hu⟩ := exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt
      (f := fun z => f z + ((B z (-ξ) + 0 : ℝ) : EReal))
      ((convex_epigraph_add_affine_iff B (-ξ) 0).2 hf) hg A
      (EReal.add_ne_top hfx₀ (EReal.coe_ne_top _)) hgx₀ hc
    rw [hmin] at hu
    obtain ⟨h₁, h₂⟩ := mem_subdifferential_of_add_eq_neg_fenchelConjugate_sub
      (f := fun z => f z + ((B z (-ξ) + 0 : ℝ) : EReal)) hu
      (ne_bot_of_mem_subdifferential B h0) (ne_top_of_mem_subdifferential B h0)
    refine ⟨_, (mem_subdifferential_add_affine_iff B (-ξ) 0).1 h₁, _, ⟨u, h₂, rfl⟩, ?_⟩
    beta_reduce
    abel
  · rintro _ ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
    exact add_mem_subdifferential_add _ hu (comp_mem_subdifferential_comp A hv)

/-- **The chain rule for a continuous linear map under a continuity qualification.** Let
`g : F → EReal` have convex real epigraph and `A : E →L[ℝ] F`. If `g` is continuous at a point
`A x₀` with `g (A x₀) ≠ ⊤`, then at every `x` the subgradients of `g ∘ A` are the functionals
`u ∘ A` for `u` a subgradient of `g` at `A x`. -/
theorem subdifferential_comp_of_continuousAt {g : F → EReal}
    (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2}) (A : E →L[ℝ] F) {x₀ : E} (hgx₀ : g (A x₀) ≠ ⊤)
    (hc : ContinuousAt g (A x₀)) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (g ∘ A) x =
      (fun u : StrongDual ℝ F => u.comp A) ''
        subdifferential (topDualPairing ℝ F).flip g (A x) := by
  have h0 : Convex ℝ {p : E × ℝ | (0 : E → EReal) p.1 ≤ p.2} := by
    simpa using (ConvexOn.convex_epigraph_coe (convexOn_const (0 : ℝ) convex_univ))
  have h := subdifferential_add_comp_of_continuousAt h0 hg A (x₀ := x₀) EReal.zero_ne_top hgx₀
    hc x
  rwa [zero_add, subdifferential_zero_topDualPairing_flip, Set.singleton_zero, zero_add] at h

/-- **The sum rule under a continuity qualification** (Moreau–Rockafellar). Let
`f g : E → EReal` have convex real epigraphs on a real topological vector space. If `g` is
continuous at a point `x₀` with `f x₀ ≠ ⊤` and `g x₀ ≠ ⊤`, then at every `x` the
subdifferential of `f + g` is the sum of the subdifferentials of `f` and `g`. -/
theorem subdifferential_add_of_continuousAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) {x₀ : E} (hfx₀ : f x₀ ≠ ⊤) (hgx₀ : g x₀ ≠ ⊤)
    (hc : ContinuousAt g x₀) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (f + g) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        subdifferential (topDualPairing ℝ E).flip g x := by
  have h := subdifferential_add_comp_of_continuousAt hf hg (ContinuousLinearMap.id ℝ E)
    hfx₀ hgx₀ hc x
  simpa only [ContinuousLinearMap.coe_id', Function.comp_id, id_eq, ContinuousLinearMap.comp_id,
    Set.image_id'] using h

end TauCeti
