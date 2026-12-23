/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.ClosedProperConvex
public import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential.Quadratic
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Convex functions of Legendre type

Let `f : E → EReal` be a convex function on a finite-dimensional real inner product space, with
effective domain `{x | f x ≠ ⊤}`, and write `∂f` for its subdifferential for the inner product.

* `f` is *essentially smooth* if the interior of its effective domain is nonempty, `f` is
  differentiable there, and `f` has no subgradient at any other point.
* `f` is *essentially strictly convex* if it is strictly convex on every convex set of points at
  which it has a subgradient.
* `f` is *of Legendre type* if it is both.

Both conditions are statements about the graph of `∂f`. A convex `f` that is finite somewhere is
essentially smooth exactly when every `∂f(x)` has at most one element, and a convex `f` is
essentially strictly convex exactly when distinct points have no common subgradient. For a closed
proper convex `f` the graph of `∂f⋆` is the transpose of the graph of `∂f`, so conjugation
exchanges the two conditions, and `∇f` is a bijection between the interiors of the effective
domains of `f` and `f⋆`, with inverse `∇f⋆`.

Essential smoothness is also a boundary condition: a lower semicontinuous convex `f`, differentiable
on the nonempty interior `D` of its effective domain, is essentially smooth exactly when it is
*steep*, that is, `‖∇f(y)‖ → ∞` as `y ∈ D` tends to a frontier point of `D`. This is the form of the
condition used in the Gärtner–Ellis theorem of large deviations.

## Main definitions

* `TauCeti.IsEssentiallySmooth`, `TauCeti.IsEssentiallyStrictlyConvex`, `TauCeti.IsLegendre`.

## Main statements

* `TauCeti.isEssentiallySmooth_iff_subsingleton_subdifferential` and
  `TauCeti.isEssentiallyStrictlyConvex_iff_forall_eq`: the descriptions by the graph of `∂f`.
* `TauCeti.isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate`: `f` is essentially
  smooth if and only if `f⋆` is essentially strictly convex.
* `TauCeti.isLegendre_fenchelConjugate_iff`, `TauCeti.IsLegendre.bijOn_gradient` and
  `TauCeti.IsLegendre.gradient_fenchelConjugate_gradient`: the Legendre transform.
* `TauCeti.isEssentiallySmooth_iff_tendsto_norm_gradient`: essential smoothness is steepness.
* `TauCeti.isLegendre_half_sq_norm`: `½ ‖·‖²` is of Legendre type.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §26: Lemma 26.2
  and Theorems 26.1, 26.3 and 26.5.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Theorem 11.13.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, §§7.1 and 7.3.
-/

public section

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `f : E → EReal` is *essentially smooth*: the interior of its effective domain is nonempty, `f`
is differentiable there, and `f` has no subgradient at any other point. -/
structure IsEssentiallySmooth (f : E → EReal) : Prop where
  /-- The effective domain has nonempty interior. -/
  interior_nonempty : (interior {x | f x ≠ ⊤}).Nonempty
  /-- The function is differentiable on the interior of its effective domain. -/
  differentiableAt : ∀ x ∈ interior {x | f x ≠ ⊤}, DifferentiableAt ℝ (fun y => (f y).toReal) x
  /-- There is no subgradient outside the interior of the effective domain. -/
  subdifferential_eq_empty : ∀ x ∉ interior {x | f x ≠ ⊤}, subdifferential (innerₗ E) f x = ∅

/-- `f : E → EReal` is *essentially strictly convex*: it is strictly convex on every convex set of
points at which it has a subgradient. -/
structure IsEssentiallyStrictlyConvex (f : E → EReal) : Prop where
  /-- The function is strictly convex on convex subsets of the domain of its subdifferential. -/
  strictConvexOn : ∀ s : Set E, Convex ℝ s →
    s ⊆ {x | (subdifferential (innerₗ E) f x).Nonempty} → StrictConvexOn ℝ s fun x => (f x).toReal

/-- `f : E → EReal` is *of Legendre type*: it is essentially smooth and essentially strictly
convex. -/
structure IsLegendre (f : E → EReal) : Prop where
  /-- A function of Legendre type is essentially smooth. -/
  isEssentiallySmooth : IsEssentiallySmooth f
  /-- A function of Legendre type is essentially strictly convex. -/
  isEssentiallyStrictlyConvex : IsEssentiallyStrictlyConvex f

variable {f : E → EReal}

/-- An essentially smooth function has subgradients only in the interior of its effective
domain. -/
theorem IsEssentiallySmooth.mem_interior_of_mem_subdifferential (hs : IsEssentiallySmooth f)
    {x y : E} (hy : y ∈ subdifferential (innerₗ E) f x) : x ∈ interior {x | f x ≠ ⊤} := by
  by_contra hx
  simp [hs.subdifferential_eq_empty x hx] at hy

/-- **Essential strict convexity by subgradients.** A convex function is essentially strictly convex
if and only if two points with a common subgradient are equal. -/
theorem isEssentiallyStrictlyConvex_iff_forall_eq (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    IsEssentiallyStrictlyConvex f ↔ ∀ ⦃x₁ x₂ y : E⦄, y ∈ subdifferential (innerₗ E) f x₁ →
      y ∈ subdifferential (innerₗ E) f x₂ → x₁ = x₂ := by
  refine ⟨fun h x₁ x₂ y h₁ h₂ => ?_, fun h => ⟨fun s hs hsub => ⟨hs, ?_⟩⟩⟩
  · -- On the convex set of points with subgradient `y`, the function is affine.
    by_contra hne
    have hconv := convex_setOf_mem_subdifferential (innerₗ E) hf y
    have hlt := (h.strictConvexOn _ hconv fun x hx => ⟨y, hx⟩).2 h₁ h₂ hne
      (half_pos one_pos) (half_pos one_pos) (add_halves (1 : ℝ))
    have hm := ne_top_of_mem_subdifferential _
      (hconv h₁ h₂ (half_pos one_pos).le (half_pos one_pos).le (add_halves (1 : ℝ)))
    have h₁' := toReal_add_le_toReal_of_mem_subdifferential _ h₁ hm
    have h₂' := toReal_add_le_toReal_of_mem_subdifferential _ h₂ hm
    simp only [innerₗ_apply_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
      smul_eq_mul] at h₁' h₂' hlt
    linarith
  · -- If strictness fails at `z = a • x₁ + b • x₂`, a subgradient at `z` is one at `x₁` and `x₂`.
    intro x₁ hx₁ x₂ hx₂ hne a b ha hb hab
    obtain ⟨y, hy⟩ := hsub (hs hx₁ hx₂ ha.le hb.le hab)
    obtain ⟨y₁, hy₁⟩ := hsub hx₁
    obtain ⟨y₂, hy₂⟩ := hsub hx₂
    have hbot := apply_ne_bot_of_mem_subdifferential _ hy
    have ht₁ := ne_top_of_mem_subdifferential _ hy₁
    have ht₂ := ne_top_of_mem_subdifferential _ hy₂
    have hb' : b = 1 - a := by linarith
    by_contra! hle
    have h₁ := toReal_add_le_toReal_of_mem_subdifferential _ hy ht₁
    have h₂ := toReal_add_le_toReal_of_mem_subdifferential _ hy ht₂
    simp only [smul_eq_mul] at hle
    refine hne (h (y := y) ?_ ?_)
    all_goals
      refine (mem_subdifferential_iff_forall_toReal_add_le _ hbot ‹_›).2 fun x' hx' => ?_
      have h' := toReal_add_le_toReal_of_mem_subdifferential _ hy hx'
      simp only [innerₗ_apply_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
        at h₁ h₂ h' ⊢
      subst hb'
      nlinarith

end Defs

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal}

/-- For an essentially smooth convex function, `y` is a subgradient at `x` if and only if `x` is an
interior point of the effective domain and `y` is the gradient at `x`. -/
theorem IsEssentiallySmooth.mem_subdifferential_iff (hs : IsEssentiallySmooth f)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) {x y : E} :
    y ∈ subdifferential (innerₗ E) f x ↔
      x ∈ interior {x | f x ≠ ⊤} ∧ gradient (fun z => (f z).toReal) x = y := by
  refine ⟨fun hy => ?_, ?_⟩
  · have hx := hs.mem_interior_of_mem_subdifferential hy
    exact ⟨hx, gradient_toReal_eq_of_mem_subdifferential hy (mem_interior_iff_mem_nhds.1 hx)
      (hs.differentiableAt x hx)⟩
  · rintro ⟨hx, rfl⟩
    exact gradient_toReal_mem_subdifferential hf hbot (interior_subset hx)
      (hs.differentiableAt x hx)

/-- A point at which a convex function has exactly one subgradient is an interior point of the
effective domain. -/
theorem mem_interior_of_subsingleton_subdifferential
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x : E}
    (hne : (subdifferential (innerₗ E) f x).Nonempty)
    (hsub : (subdifferential (innerₗ E) f x).Subsingleton) : x ∈ interior {x | f x ≠ ⊤} := by
  by_contra hx
  obtain ⟨y, hy⟩ := hne
  -- Otherwise a nonzero outer normal of the effective domain can be added to the subgradient.
  obtain ⟨v, hv0, hv⟩ := (convex_setOf_ne_top hf).exists_ne_zero_forall_closure_inner_sub_nonpos
    ⟨x, ne_top_of_mem_subdifferential _ hy⟩ hx
  exact hv0 (left_eq_add.1 (hsub hy (add_mem_subdifferential_of_forall_apply_sub_nonpos _ hy
    fun x' hx' => hv x' (subset_closure hx'))))

/-- **Essential smoothness by subgradients** (Rockafellar, *Convex Analysis*, Theorem 26.1). A
convex function that is never `⊥` and finite somewhere is essentially smooth if and only if it has
at most one subgradient at every point. -/
theorem isEssentiallySmooth_iff_subsingleton_subdifferential
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤) :
    IsEssentiallySmooth f ↔ ∀ x, (subdifferential (innerₗ E) f x).Subsingleton := by
  refine ⟨fun hs x y hy z hz => ?_, fun h => ⟨?_, fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [← ((hs.mem_subdifferential_iff hf hbot).1 hy).2,
      ← ((hs.mem_subdifferential_iff hf hbot).1 hz).2]
  · obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_setOf_ne_top hf) hdom
    exact ⟨x, mem_interior_of_subsingleton_subdifferential hf
      (nonempty_subdifferential_of_mem_intrinsicInterior hf (hbot _) hx) (h x)⟩
  · exact (differentiableAt_toReal_iff_subsingleton_subdifferential hf hbot hx).2 (h x)
  · exact not_nonempty_iff_eq_empty.1 fun hne =>
      hx (mem_interior_of_subsingleton_subdifferential hf hne (h x))

/-! ### Conjugation -/

/-- The graph of the subdifferential of the conjugate is the transpose of the graph of the
subdifferential. -/
private theorem mem_subdifferential_fenchelConjugate_innerₗ_iff (hf : ClosedProperConvex f)
    {x y : E} : x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) f) y ↔
      y ∈ subdifferential (innerₗ E) f x := by
  have h := mem_subdifferential_fenchelConjugate_iff (innerₗ E) (f := f) (x := x) (y := y)
  rw [flip_innerₗ] at h
  exact h (congrFun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot) x)

/-- **Strict–smooth duality** (Rockafellar, *Convex Analysis*, Theorem 26.3). A closed proper convex
function is essentially smooth if and only if its conjugate is essentially strictly convex. -/
theorem isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate
    (hf : ClosedProperConvex f) :
    IsEssentiallySmooth f ↔ IsEssentiallyStrictlyConvex (fenchelConjugate (innerₗ E) f) := by
  rw [isEssentiallySmooth_iff_subsingleton_subdifferential hf.convex_epigraph hf.ne_bot
      hf.exists_ne_top,
    isEssentiallyStrictlyConvex_iff_forall_eq (convex_epigraph_fenchelConjugate _ f)]
  simp only [mem_subdifferential_fenchelConjugate_innerₗ_iff hf]
  exact ⟨fun h _ _ x h₁ h₂ => h x h₁ h₂, fun h x _ h₁ _ h₂ => h h₁ h₂⟩

/-- **Strict–smooth duality**, for the conjugate. The conjugate of a closed proper convex function
is essentially smooth if and only if the function is essentially strictly convex. -/
theorem isEssentiallySmooth_fenchelConjugate_iff (hf : ClosedProperConvex f) :
    IsEssentiallySmooth (fenchelConjugate (innerₗ E) f) ↔ IsEssentiallyStrictlyConvex f := by
  rw [isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate
      hf.fenchelConjugate_innerₗ,
    fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph hf.lowerSemicontinuous
      hf.ne_bot]

/-- The conjugate of a closed proper convex function is of Legendre type if and only if the function
is. -/
theorem isLegendre_fenchelConjugate_iff (hf : ClosedProperConvex f) :
    IsLegendre (fenchelConjugate (innerₗ E) f) ↔ IsLegendre f :=
  ⟨fun ⟨hs, hc⟩ => ⟨(isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate hf).2 hc,
      (isEssentiallySmooth_fenchelConjugate_iff hf).1 hs⟩,
    fun ⟨hs, hc⟩ => ⟨(isEssentiallySmooth_fenchelConjugate_iff hf).2 hc,
      (isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate hf).1 hs⟩⟩

/-- For a closed proper convex function `f` of Legendre type, `x` is an interior point of the
effective domain of `f` with gradient `y` if and only if `y` is an interior point of the effective
domain of `f⋆` with gradient `x`. -/
theorem IsLegendre.gradient_eq_iff (hL : IsLegendre f) (hf : ClosedProperConvex f) {x y : E} :
    x ∈ interior {x | f x ≠ ⊤} ∧ gradient (fun z => (f z).toReal) x = y ↔
      y ∈ interior {y | fenchelConjugate (innerₗ E) f y ≠ ⊤} ∧
        gradient (fun z => (fenchelConjugate (innerₗ E) f z).toReal) y = x := by
  have hf' := hf.fenchelConjugate_innerₗ
  rw [← hL.isEssentiallySmooth.mem_subdifferential_iff hf.convex_epigraph hf.ne_bot,
    ← ((isLegendre_fenchelConjugate_iff hf).2 hL).isEssentiallySmooth.mem_subdifferential_iff
      hf'.convex_epigraph hf'.ne_bot, mem_subdifferential_fenchelConjugate_innerₗ_iff hf]

/-- **The Legendre transform inverts the gradient.** For a closed proper convex function `f` of
Legendre type, `∇f⋆(∇f(x)) = x` at every interior point `x` of the effective domain. -/
theorem IsLegendre.gradient_fenchelConjugate_gradient (hL : IsLegendre f)
    (hf : ClosedProperConvex f) {x : E} (hx : x ∈ interior {x | f x ≠ ⊤}) :
    gradient (fun z => (fenchelConjugate (innerₗ E) f z).toReal)
      (gradient (fun z => (f z).toReal) x) = x :=
  ((hL.gradient_eq_iff hf).1 ⟨hx, rfl⟩).2

/-- **The Legendre transform** (Rockafellar, *Convex Analysis*, Theorem 26.5). For a closed proper
convex function `f` of Legendre type, the gradient is a bijection from the interior of the effective
domain of `f` onto the interior of the effective domain of the conjugate. -/
theorem IsLegendre.bijOn_gradient (hL : IsLegendre f) (hf : ClosedProperConvex f) :
    BijOn (gradient fun z => (f z).toReal) (interior {x | f x ≠ ⊤})
      (interior {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}) := by
  refine ⟨fun x hx => ((hL.gradient_eq_iff hf).1 ⟨hx, rfl⟩).1, fun x₁ h₁ x₂ h₂ h => ?_,
    fun y hy => ⟨_, (hL.gradient_eq_iff hf).2 ⟨hy, rfl⟩⟩⟩
  rw [← hL.gradient_fenchelConjugate_gradient hf h₁, h,
    hL.gradient_fenchelConjugate_gradient hf h₂]

/-! ### Steepness -/

omit [FiniteDimensional ℝ E] in
/-- Subgradients of `f` along the segment from a point `x` with a subgradient `u` to the centre of a
ball on which `f` is bounded above by `M` are bounded, uniformly along the segment. -/
private theorem mul_norm_le_of_mem_subdifferential_add_smul {x x₀ u q : E} {r t M : ℝ}
    (hu : u ∈ subdifferential (innerₗ E) f x)
    (hq : q ∈ subdifferential (innerₗ E) f (x + t • (x₀ - x))) (hr : 0 ≤ r) (ht : 0 < t)
    (ht1 : t ≤ 1) (hM : ∀ w ∈ closedBall x₀ r, f w ≤ M) :
    r * ‖q‖ ≤ M - (f x).toReal - ⟪x₀ - x, u⟫ := by
  -- Compare `f` at `x + t • (x₀ - x)` with its value at the point of the ball in direction `q`.
  have hw : x₀ + (r / ‖q‖) • q ∈ closedBall x₀ r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
      Real.norm_of_nonneg hr]
    rcases eq_or_ne q 0 with rfl | hq0
    · simpa using hr
    · exact (div_mul_cancel₀ r (norm_ne_zero_iff.2 hq0)).le
  have hqq : r / ‖q‖ * ⟪q, q⟫ = r * ‖q‖ := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.2 hq0]
  have hwt := ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM _ hw)
  have h₁ := toReal_add_le_toReal_of_mem_subdifferential _ hq hwt
  have h₂ := toReal_add_le_toReal_of_mem_subdifferential _ hu
    (ne_top_of_mem_subdifferential _ hq)
  have h₃ := apply_le_apply_of_mem_subdifferential _ hu hq
  have h₄ := EReal.toReal_le_toReal (hM _ hw)
    (apply_ne_bot_of_mem_subdifferential _ hu _) (EReal.coe_ne_top M)
  have hsplit : x₀ + (r / ‖q‖) • q - (x + t • (x₀ - x)) =
      (1 - t) • (x₀ - x) + (r / ‖q‖) • q := by module
  rw [hsplit] at h₁
  simp only [innerₗ_apply_apply, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
    EReal.toReal_coe, hqq] at h₁ h₂ h₃ h₄
  have h₅ : ⟪x₀ - x, u⟫ ≤ ⟪x₀ - x, q⟫ := le_of_mul_le_mul_left h₃ ht
  nlinarith [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.2 ht1)]

/-- **Essentially smooth functions are steep.** The norm of the gradient of an essentially smooth,
lower semicontinuous convex function tends to infinity at every frontier point of the interior of
the effective domain. -/
theorem IsEssentiallySmooth.tendsto_norm_gradient (hs : IsEssentiallySmooth f)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hlsc : LowerSemicontinuous f) {x : E} (hx : x ∈ frontier (interior {x | f x ≠ ⊤})) :
    Tendsto (fun y => ‖gradient (fun z => (f z).toReal) y‖) (𝓝[interior {x | f x ≠ ⊤}] x)
      atTop := by
  by_contra h
  simp only [Filter.tendsto_atTop, not_forall, not_eventually, not_le] at h
  obtain ⟨R, hR⟩ := h
  -- Otherwise a limit of bounded gradients is a subgradient at the frontier point `x`.
  obtain ⟨y, hy, hyR⟩ := exists_seq_forall_of_frequently
    (hR.and_eventually eventually_mem_nhdsWithin)
  obtain ⟨u, hu⟩ := nonempty_subdifferential_of_tendsto hlsc
    (hy.mono_right nhdsWithin_le_nhds)
    (fun n => (hs.mem_subdifferential_iff hf hbot).2 ⟨(hyR n).2, rfl⟩) fun n => (hyR n).1.le
  rw [isOpen_interior.frontier_eq] at hx
  exact hx.2 (hs.mem_interior_of_mem_subdifferential hu)

/-- **Essential smoothness is steepness.** A lower semicontinuous convex function that is never `⊥`
is essentially smooth if and only if the interior of its effective domain is nonempty, it is
differentiable there, and the norm of its gradient tends to infinity at every frontier point of that
interior. Rockafellar takes the right-hand side as the definition of essential smoothness. -/
theorem isEssentiallySmooth_iff_tendsto_norm_gradient
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hlsc : LowerSemicontinuous f) :
    IsEssentiallySmooth f ↔ (interior {x | f x ≠ ⊤}).Nonempty ∧
      (∀ x ∈ interior {x | f x ≠ ⊤}, DifferentiableAt ℝ (fun y => (f y).toReal) x) ∧
      ∀ x ∈ frontier (interior {x | f x ≠ ⊤}),
        Tendsto (fun y => ‖gradient (fun z => (f z).toReal) y‖) (𝓝[interior {x | f x ≠ ⊤}] x)
          atTop := by
  refine ⟨fun hs => ⟨hs.interior_nonempty, hs.differentiableAt,
      fun _ hx => hs.tendsto_norm_gradient hf hbot hlsc hx⟩,
    fun ⟨hne, hd, hsteep⟩ => ⟨hne, hd, fun x hx => eq_empty_of_forall_notMem fun u hu => ?_⟩⟩
  have hconv := convex_setOf_ne_top hf
  have hxt : x ∈ {x | f x ≠ ⊤} := ne_top_of_mem_subdifferential _ hu
  have hxfr : x ∈ frontier (interior {x | f x ≠ ⊤}) := by
    rw [isOpen_interior.frontier_eq, hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact ⟨subset_closure hxt, hx⟩
  -- `f` is bounded above on a ball about some interior point `x₀` of the effective domain.
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hx₀)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((convexOn_toReal hf hbot).continuousOn_interior.mono hball)
  have hM' (w : E) (hw : w ∈ closedBall x₀ r) : f w ≤ M := by
    rw [← EReal.coe_toReal (interior_subset (hball hw)) (hbot w), EReal.coe_le_coe_iff]
    exact (le_abs_self _).trans (hM w hw)
  -- Move from `x` towards `x₀`: the gradients are bounded, which contradicts steepness at `x`.
  have hmem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : x + t • (x₀ - x) ∈ interior {x | f x ≠ ⊤} :=
    hconv.add_smul_sub_mem_interior hxt hx₀ ht
  have hlim : Tendsto (fun t : ℝ => x + t • (x₀ - x)) (𝓝[>] 0)
      (𝓝[interior {x | f x ≠ ⊤}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun _ => hmem⟩
  obtain ⟨t, htlt, ht⟩ := (((hsteep x hxfr).comp hlim).eventually_gt_atTop
    ((M - (f x).toReal - ⟪x₀ - x, u⟫) / r) |>.and (Ioc_mem_nhdsGT one_pos)).exists
  have hle := mul_norm_le_of_mem_subdifferential_add_smul hu
    (gradient_toReal_mem_subdifferential hf hbot (interior_subset (hmem ht)) (hd _ (hmem ht)))
    hr.le ht.1 ht.2 hM'
  rw [Function.comp_apply, div_lt_iff₀ hr] at htlt
  linarith

/-! ### The quadratic example -/

/-- The function `½ ‖·‖²` is of Legendre type. -/
theorem isLegendre_half_sq_norm : IsLegendre fun x : E => ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  have hc : ConvexOn ℝ univ fun x : E => ‖x‖ ^ 2 / 2 :=
    (convexOn_mul_norm_sq_add convex_univ zero_le_one 0).congr fun x _ => by ring
  have hf := hc.convex_epigraph_coe
  have key {x y : E} : y ∈ subdifferential (innerₗ E)
      (fun x : E => ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) x ↔ y = x := by
    rw [mem_subdifferential_innerₗ_iff, mem_subdifferential_half_sq_norm_iff, innerSL_inj]
  refine ⟨(isEssentiallySmooth_iff_subsingleton_subdifferential hf (fun _ => EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩).2 fun x y hy z hz => ?_,
    (isEssentiallyStrictlyConvex_iff_forall_eq hf).2 fun x₁ x₂ y h₁ h₂ => ?_⟩
  · rw [key.1 hy, key.1 hz]
  · rw [← key.1 h₁, ← key.1 h₂]

end FiniteDimensional

end TauCeti
