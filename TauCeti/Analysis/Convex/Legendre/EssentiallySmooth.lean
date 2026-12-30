/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Convex functions of Legendre type

Let `f : E → EReal` be a convex function on a finite-dimensional real inner product space, with
effective domain `{x | f x ≠ ⊤}`, and write `∂f` for its subdifferential for the inner product. The
definitions, and the results that do not need it, are stated without finite-dimensionality.

* `f` is *essentially smooth* if the interior of its effective domain is nonempty, `f` is
  differentiable there, and `f` has no subgradient at any other point.
* `f` is *essentially strictly convex* if it is strictly convex on every convex set of points at
  which it has a subgradient.
* `f` is *of Legendre type* if it is both.

Both conditions are statements about the graph of `∂f`. A convex `f` that is never `⊥` and is finite
somewhere is essentially smooth exactly when every `∂f(x)` has at most one element, and a convex `f`
is essentially strictly convex exactly when distinct points have no common subgradient. For a closed
proper convex `f` the graph of `∂f⋆` is the transpose of the graph of `∂f`, so conjugation
exchanges the two conditions. If moreover `f` is of Legendre type, then `∇f` is a bijection from the
interior of the effective domain of `f` onto that of `f⋆`, with inverse `∇f⋆`.

Essential smoothness is also a boundary condition: a lower semicontinuous convex `f` that is never
`⊥` and is differentiable on the nonempty interior `D` of its effective domain is essentially smooth
exactly when it is *steep*, that is, `‖∇f(y)‖ → ∞` as `y ∈ D` tends to a frontier point of `D`. This
is the form of the condition used in the Gärtner–Ellis theorem of large deviations
(`TauCeti.Probability.IsEssentiallySmoothSteep`).

## Main definitions

* `TauCeti.IsEssentiallySmooth`, `TauCeti.IsEssentiallyStrictlyConvex`, `TauCeti.IsLegendre`.

## Main statements

* `TauCeti.isEssentiallySmooth_iff_subsingleton_subdifferential` and
  `TauCeti.isEssentiallyStrictlyConvex_iff_forall_eq`: the descriptions by the graph of `∂f`.
* `TauCeti.isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate`: `f` is essentially
  smooth if and only if `f⋆` is essentially strictly convex.
* `TauCeti.isLegendre_fenchelConjugate_iff`, `TauCeti.IsLegendre.bijOn_gradient` and
  `TauCeti.IsLegendre.gradient_fenchelConjugate_gradient`: the Legendre transform, collected in
  `TauCeti.IsLegendre.fenchelConjugate_and_bijOn_gradient`.
* `TauCeti.isEssentiallySmooth_iff_tendsto_norm_gradient`: essential smoothness is steepness. One
  direction is `TauCeti.mem_interior_of_mem_subdifferential_of_tendsto_norm_gradient`, which holds
  on every complete real inner product space.
* `TauCeti.isLegendre_ite`: a differentiable strictly convex function on a nonempty open set,
  extended by `⊤`, is of Legendre type. In particular so are differentiable strictly convex real
  functions (`TauCeti.isLegendre_coe`) and `½ ‖·‖²` (`TauCeti.isLegendre_half_sq_norm`).
* `TauCeti.gradient_toReal_ite`: extension by `⊤` does not change the gradient at interior points.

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
  nonempty_interior : (interior {x | f x ≠ ⊤}).Nonempty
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
  refine ⟨fun h x₁ x₂ y h₁ h₂ => ?_, fun h => ⟨fun s hs hsub => ?_⟩⟩
  · -- On the convex set of points with subgradient `y`, an affine minorant touches `f` only once.
    by_contra hne
    have hlt := (h.strictConvexOn _ (convex_setOf_mem_subdifferential (innerₗ E) hf y)
      fun x hx => ⟨y, hx⟩).add_lt_of_forall_add_le (ℓ := (innerₗ E).flip y) h₁
        (fun z hz => toReal_add_le_toReal_of_mem_subdifferential _ h₁
          (ne_top_of_mem_subdifferential _ hz)) h₂ (Ne.symm hne)
    have hle := toReal_add_le_toReal_of_mem_subdifferential _ h₂
      (ne_top_of_mem_subdifferential _ h₁)
    simp only [map_sub, LinearMap.flip_apply, LinearMap.sub_apply] at hlt hle
    linarith
  · -- If the plane with slope `y ∈ ∂f(x)` touches `f` at `z`, then `y ∈ ∂f(z)`, so `z = x`.
    refine hs.strictConvexOn_of_forall_exists_add_lt fun x hx => ?_
    obtain ⟨y, hy⟩ := hsub hx
    refine ⟨(innerₗ E).flip y, fun z hz hne => ?_⟩
    have hzt := ne_top_of_mem_subdifferential _ (hsub hz).some_mem
    refine (toReal_add_le_toReal_of_mem_subdifferential _ hy hzt).lt_of_ne fun heq => hne (h ?_ hy)
    refine (mem_subdifferential_iff_forall_toReal_add_le _
      (apply_ne_bot_of_mem_subdifferential _ hy) hzt).2 fun w hw => ?_
    have hle := toReal_add_le_toReal_of_mem_subdifferential _ hy hw
    simp only [map_sub, LinearMap.sub_apply] at heq hle ⊢
    linarith

end Defs

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → EReal}

/-- For an essentially smooth convex function that never takes the value `⊥`, `y` is a subgradient
at `x` if and only if `x` is an interior point of the effective domain and `y` is the gradient at
`x`. -/
@[simp high] -- Apply before `mem_subdifferential_iff` expands the subgradient inequality.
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

/-- **Steep convex functions have subgradients only at interior points.** Let `f` be convex and
differentiable on the nonempty interior of its effective domain, and let the norm of its gradient
tend to infinity at every frontier point of that interior. Then every point at which `f` has a
subgradient is an interior point of the effective domain. -/
theorem mem_interior_of_mem_subdifferential_of_tendsto_norm_gradient
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hne : (interior {x | f x ≠ ⊤}).Nonempty)
    (hd : ∀ x ∈ interior {x | f x ≠ ⊤}, DifferentiableAt ℝ (fun y => (f y).toReal) x)
    (hsteep : ∀ x ∈ frontier (interior {x | f x ≠ ⊤}),
      Tendsto (fun y => ‖gradient (fun z => (f z).toReal) y‖) (𝓝[interior {x | f x ≠ ⊤}] x) atTop)
    {x u : E} (hu : u ∈ subdifferential (innerₗ E) f x) : x ∈ interior {x | f x ≠ ⊤} := by
  by_contra hx
  have hbot := apply_ne_bot_of_mem_subdifferential _ hu
  have hconv := convex_setOf_ne_top hf
  have hxt : x ∈ {x | f x ≠ ⊤} := ne_top_of_mem_subdifferential _ hu
  have hxfr : x ∈ frontier (interior {x | f x ≠ ⊤}) := by
    rw [isOpen_interior.frontier_eq, hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact ⟨subset_closure hxt, hx⟩
  -- `f` is bounded above on a ball about some interior point `x₀` of the effective domain.
  obtain ⟨x₀, hx₀⟩ := hne
  set M := (f x₀).toReal + 1
  have hM : ∀ᶠ w in 𝓝 x₀, f w ≤ M := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx₀,
      (hd x₀ hx₀).continuousAt.eventually (gt_mem_nhds (lt_add_one _))] with w hw hw'
    rw [← EReal.coe_toReal hw (hbot w)]
    exact EReal.coe_le_coe_iff.2 hw'.le
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hM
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
    hr.le ht.1 ht.2 fun w hw => hball hw
  rw [Function.comp_apply, div_lt_iff₀ hr] at htlt
  linarith

end Complete

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal}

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

/-- **Strict–smooth duality** (Rockafellar, *Convex Analysis*, Theorem 26.3). A closed proper convex
function is essentially smooth if and only if its conjugate is essentially strictly convex. -/
theorem isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate
    (hf : ClosedProperConvex f) :
    IsEssentiallySmooth f ↔ IsEssentiallyStrictlyConvex (fenchelConjugate (innerₗ E) f) := by
  rw [isEssentiallySmooth_iff_subsingleton_subdifferential hf.convex_epigraph hf.ne_bot
      hf.exists_ne_top,
    isEssentiallyStrictlyConvex_iff_forall_eq (convex_epigraph_fenchelConjugate _ f)]
  simp only [mem_subdifferential_fenchelConjugate_innerₗ_iff hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot]
  exact ⟨fun h _ _ x h₁ h₂ => h x h₁ h₂, fun h x _ h₁ _ h₂ => h h₁ h₂⟩

/-- **Strict–smooth duality**, read from the conjugate. The conjugate of a closed proper convex
function is essentially strictly convex if and only if the function is essentially smooth. -/
@[simp]
theorem isEssentiallyStrictlyConvex_fenchelConjugate_iff (hf : ClosedProperConvex f) :
    IsEssentiallyStrictlyConvex (fenchelConjugate (innerₗ E) f) ↔ IsEssentiallySmooth f :=
  (isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate hf).symm

/-- **Strict–smooth duality**, for the conjugate. The conjugate of a closed proper convex function
is essentially smooth if and only if the function is essentially strictly convex. -/
@[simp]
theorem isEssentiallySmooth_fenchelConjugate_iff (hf : ClosedProperConvex f) :
    IsEssentiallySmooth (fenchelConjugate (innerₗ E) f) ↔ IsEssentiallyStrictlyConvex f := by
  rw [isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate
      hf.fenchelConjugate_innerₗ,
    fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph hf.lowerSemicontinuous
      hf.ne_bot]

/-- The conjugate of a closed proper convex function is of Legendre type if and only if the function
is. -/
@[simp]
theorem isLegendre_fenchelConjugate_iff (hf : ClosedProperConvex f) :
    IsLegendre (fenchelConjugate (innerₗ E) f) ↔ IsLegendre f :=
  ⟨fun ⟨hs, hc⟩ => ⟨(isEssentiallyStrictlyConvex_fenchelConjugate_iff hf).1 hc,
      (isEssentiallySmooth_fenchelConjugate_iff hf).1 hs⟩,
    fun ⟨hs, hc⟩ => ⟨(isEssentiallySmooth_fenchelConjugate_iff hf).2 hc,
      (isEssentiallyStrictlyConvex_fenchelConjugate_iff hf).2 hs⟩⟩

/-- The conjugate of a closed proper convex function of Legendre type is of Legendre type. -/
theorem IsLegendre.fenchelConjugate (hL : IsLegendre f) (hf : ClosedProperConvex f) :
    IsLegendre (TauCeti.fenchelConjugate (innerₗ E) f) :=
  (isLegendre_fenchelConjugate_iff hf).2 hL

/-- For a closed proper convex function `f` of Legendre type, `x` is an interior point of the
effective domain of `f` with gradient `y` if and only if `y` is an interior point of the effective
domain of `f⋆` with gradient `x`. -/
theorem IsLegendre.gradient_eq_iff (hL : IsLegendre f) (hf : ClosedProperConvex f) {x y : E} :
    x ∈ interior {x | f x ≠ ⊤} ∧ gradient (fun z => (f z).toReal) x = y ↔
      y ∈ interior {y | TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤} ∧
        gradient (fun z => (TauCeti.fenchelConjugate (innerₗ E) f z).toReal) y = x := by
  have hf' := hf.fenchelConjugate_innerₗ
  rw [← hL.isEssentiallySmooth.mem_subdifferential_iff hf.convex_epigraph hf.ne_bot,
    ← (hL.fenchelConjugate hf).isEssentiallySmooth.mem_subdifferential_iff
      hf'.convex_epigraph hf'.ne_bot,
    mem_subdifferential_fenchelConjugate_innerₗ_iff hf.convex_epigraph hf.lowerSemicontinuous
      hf.ne_bot]

/-- **The Legendre transform inverts the gradient.** For a closed proper convex function `f` of
Legendre type, `∇f⋆(∇f(x)) = x` at every interior point `x` of the effective domain. -/
@[simp]
theorem IsLegendre.gradient_fenchelConjugate_gradient (hL : IsLegendre f)
    (hf : ClosedProperConvex f) {x : E} (hx : x ∈ interior {x | f x ≠ ⊤}) :
    gradient (fun z => (TauCeti.fenchelConjugate (innerₗ E) f z).toReal)
      (gradient (fun z => (f z).toReal) x) = x :=
  ((hL.gradient_eq_iff hf).1 ⟨hx, rfl⟩).2

/-- **The Legendre transform** (Rockafellar, *Convex Analysis*, Theorem 26.5). For a closed proper
convex function `f` of Legendre type, the gradient is a bijection from the interior of the effective
domain of `f` onto the interior of the effective domain of the conjugate. -/
theorem IsLegendre.bijOn_gradient (hL : IsLegendre f) (hf : ClosedProperConvex f) :
    BijOn (gradient fun z => (f z).toReal) (interior {x | f x ≠ ⊤})
      (interior {y | TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤}) := by
  refine ⟨fun x hx => ((hL.gradient_eq_iff hf).1 ⟨hx, rfl⟩).1, fun x₁ h₁ x₂ h₂ h => ?_,
    fun y hy => ⟨_, (hL.gradient_eq_iff hf).2 ⟨hy, rfl⟩⟩⟩
  rw [← hL.gradient_fenchelConjugate_gradient hf h₁, h,
    hL.gradient_fenchelConjugate_gradient hf h₂]

/-- **The Legendre transform of a function of Legendre type.** For a closed proper convex function
`f` of Legendre type, the conjugate `f⋆` is of Legendre type, and `∇f` is a bijection between the
interiors of the effective domains of `f` and `f⋆` with left inverse `∇f⋆`. -/
theorem IsLegendre.fenchelConjugate_and_bijOn_gradient (hL : IsLegendre f)
    (hf : ClosedProperConvex f) :
    IsLegendre (TauCeti.fenchelConjugate (innerₗ E) f) ∧
      BijOn (gradient fun z => (f z).toReal) (interior {x | f x ≠ ⊤})
        (interior {y | TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤}) ∧
      ∀ x ∈ interior {x | f x ≠ ⊤},
        gradient (fun z => (TauCeti.fenchelConjugate (innerₗ E) f z).toReal)
          (gradient (fun z => (f z).toReal) x) = x :=
  ⟨hL.fenchelConjugate hf, hL.bijOn_gradient hf,
    fun _ hx => hL.gradient_fenchelConjugate_gradient hf hx⟩

/-! ### Steepness -/

/-- **Essentially smooth functions are steep.** Let `f` be an essentially smooth convex function
that never takes the value `⊥`. The norm of its gradient tends to infinity at every frontier point
of the interior of the effective domain at which `f` is lower semicontinuous. -/
theorem IsEssentiallySmooth.tendsto_norm_gradient (hs : IsEssentiallySmooth f)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {x : E} (hlsc : LowerSemicontinuousAt f x) (hx : x ∈ frontier (interior {x | f x ≠ ⊤})) :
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
  refine ⟨fun hs => ⟨hs.nonempty_interior, hs.differentiableAt,
      fun x hx => hs.tendsto_norm_gradient hf hbot (hlsc x) hx⟩,
    fun ⟨hne, hd, hsteep⟩ => ⟨hne, hd, fun _ hx => eq_empty_of_forall_notMem fun _ hu =>
      hx (mem_interior_of_mem_subdifferential_of_tendsto_norm_gradient hf hne hd hsteep hu)⟩⟩

end FiniteDimensional

/-! ### Strictly convex functions on open sets -/

section Ite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ}

/-- At an interior point of `Ω` the extension of `u` by `⊤` off `Ω` has the gradient of `u`. -/
theorem gradient_toReal_ite [CompleteSpace E] {Ω : Set E} [DecidablePred (· ∈ Ω)] {x : E}
    (hx : Ω ∈ 𝓝 x) :
    gradient (fun y => (if y ∈ Ω then (u y : EReal) else ⊤).toReal) x = gradient u x := by
  refine Filter.EventuallyEq.gradient_eq ?_
  filter_upwards [hx] with y hy
  rw [ite_eq_left hy, EReal.toReal_coe]

/-- A function that is differentiable and strictly convex on a nonempty open set `Ω`, extended by
`⊤` off `Ω`, is of Legendre type. -/
theorem isLegendre_ite {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hd : DifferentiableOn ℝ u Ω) (hc : StrictConvexOn ℝ Ω u) :
    IsLegendre fun x => if x ∈ Ω then (u x : EReal) else ⊤ := by
  have hint : interior {x | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
    rw [setOf_ite_ne_top, hΩ.interior_eq]
  have hsub {x y : E} (hy : y ∈ subdifferential (innerₗ E)
      (fun x => if x ∈ Ω then (u x : EReal) else ⊤) x) : x ∈ Ω := by
    simpa using ne_top_of_mem_subdifferential _ hy
  have heq : EqOn u (fun x => (if x ∈ Ω then (u x : EReal) else ⊤).toReal) Ω :=
    fun x hx => by simp [hx]
  refine ⟨⟨by rwa [hint], fun x hx => ?_, fun x hx => ?_⟩, ⟨fun s hs hsΩ => ?_⟩⟩
  · rw [hint] at hx
    exact (hd.differentiableAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq
      (heq.symm.eventuallyEq_of_mem (hΩ.mem_nhds hx))
  · exact eq_empty_of_forall_notMem fun y hy => hx (hint.symm ▸ hsub hy)
  · have hs' : s ⊆ Ω := fun x hx => (hsΩ hx).elim fun _ hy => hsub hy
    exact (hc.subset hs' hs).congr (heq.mono hs')

/-- A differentiable strictly convex real function on a real inner product space is of Legendre
type. -/
theorem isLegendre_coe (hd : Differentiable ℝ u) (hc : StrictConvexOn ℝ univ u) :
    IsLegendre fun x => (u x : EReal) := by
  classical
  simpa using isLegendre_ite isOpen_univ univ_nonempty hd.differentiableOn hc

/-- The function `½ ‖·‖²` is of Legendre type, on every real inner product space. -/
theorem isLegendre_half_sq_norm : IsLegendre fun x : E => ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  have hd : Differentiable ℝ fun x : E => ‖x‖ ^ 2 := differentiable_id.norm_sq ℝ
  refine isLegendre_coe (by simpa only [div_eq_mul_inv] using hd.mul_const (2 : ℝ)⁻¹) ?_
  refine StrongConvexOn.strictConvexOn (m := 1) (strongConvexOn_iff_convex.2 ?_) one_pos
  exact (convexOn_const 0 convex_univ).congr fun x _ => by ring

end Ite

end TauCeti
