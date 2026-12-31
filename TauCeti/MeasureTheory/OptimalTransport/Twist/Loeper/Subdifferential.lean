/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FrechetSubdifferential
public import TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper.Sufficiency
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FrechetSubdifferential.Danskin
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Loeper's theorem: connected and convex `c`-subdifferentials

Let `c` be a cost on `U × V`, with `U` an open set of source points in a real normed space `E` and
`V` an open set of target points in a real normed space `F`. In the De Philippis–Figalli survey a
function `ψ` on `U` is `c`-convex when `ψ x = sup_y (ψᶜ y - c (x, y))`, and its
`c`-subdifferential at `x₀` is the set `∂ᶜψ(x₀)` of the `y ∈ V` such that `ψ + c (·, y)` is
minimal at `x₀` on `U`. In Tau Ceti's convention these are `ψ = -φ` for a potential `φ` on `U` that
is `c`-concave (`TauCeti.IsCConcave`) for the cost restricted to `U × V`, and the fibre at `x₀` of
its `c`-superdifferential (`TauCeti.cSuperdifferential`). The momenta of `∂ᶜψ(x₀)` are the image of
this set under `y ↦ -Dₓ c (x₀, y)`, the map that the `c`-exponential `TauCeti.cExp` inverts on `V`
for a twisted cost.

This file proves Loeper's theorem in the form of Theorem 4.6 of the survey
(`TauCeti.satisfiesLoeperMaximumPrinciple_tfae`): for a nondegenerate cost of class `C⁴`, twisted in
both variables, with `V` `c`-convex with respect to `U` and `U` `c*`-convex with respect to `V`,
and `E` finite-dimensional, the following are equivalent:

* (i) every `c`-subdifferential of a `c`-convex function is preconnected;
* (ii) for every function `ψ` that is `c`-convex with respect to a compact set of targets, the
  momenta of every `∂ᶜψ(x₀)` form a convex set, equal to the Fréchet subdifferential of `ψ` at `x₀`;
* (iii) Loeper's maximum principle (4.12), `TauCeti.SatisfiesLoeperMaximumPrinciple`;
* (iv) the weak Ma–Trudinger–Wang condition (A3w), `TauCeti.SatisfiesWeakMTW`.

The equivalence (iii) ⇔ (iv) is `TauCeti.satisfiesLoeperMaximumPrinciple_iff_satisfiesWeakMTW`.
The Danskin-type Fréchet superdifferential bounds for finite and compact target sets are in
`TauCeti.Analysis.Calculus.FrechetSubdifferential.Danskin`.

Three features of the formulation matter on open domains: `∂ᶜψ(x₀)` may be empty, so connectedness
is preconnectedness; the equality with the Fréchet subdifferential in (ii) requires `ψ` to be
`c`-convex with respect to a compact subset `K ⊆ V`, so that the supremum defining `ψ` is attained;
and (iii) ⇒ (i), (ii) at `x₀` require the momenta of `V` at `x₀` to form a convex set, that is, `V`
to be `c`-convex with respect to `{x₀}` (survey, arXiv p. 40), while
`U` `c*`-convex with respect to `V` comes from (iv) ⇒ (iii).

## Main statements

* `TauCeti.SatisfiesLoeperMaximumPrinciple.convex_image_cSuperdifferential` and
  `TauCeti.SatisfiesLoeperMaximumPrinciple.isPreconnected_cSuperdifferential` — Loeper's principle
  makes the momenta of `c`-subdifferentials convex, and `c`-subdifferentials preconnected;
* `TauCeti.SatisfiesLoeperMaximumPrinciple.image_cSuperdifferential_eq_frechetSubdifferential` —
  under Loeper's principle the momenta of `∂ᶜψ(x₀)` equal the Fréchet subdifferential of `ψ` at
  `x₀`;
* `TauCeti.satisfiesLoeperMaximumPrinciple_of_isPreconnected_cSuperdifferential` and
  `TauCeti.satisfiesLoeperMaximumPrinciple_of_convex_image_cSuperdifferential` — the converses;
* `IsOpen.satisfiesWeakMTW_of_isPreconnected_cSuperdifferential` — if every `c`-subdifferential is
  preconnected, then the cost satisfies A3w;
* `IsOpen.exists_closedBall_not_isPreconnected_cSuperdifferential` — if the cost fails A3w, then for
  the cost restricted to some closed ball of targets some `c`-subdifferential is not preconnected;
* `TauCeti.satisfiesLoeperMaximumPrinciple_tfae` — Loeper's theorem, the survey's Theorem 4.6.

## References

* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241–283.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  (3.7)–(3.12) (arXiv pp. 29–30) and Theorem 4.6 (arXiv pp. 38–40).
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapter 12.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology Pointwise

namespace TauCeti

/-! ### Two-point test potentials -/

section TestPotential

variable {X Y : Type*} {c : X × Y → ℝ}

/-- The minimum of two cost sections normalized at `x₀`, `x ↦ min (c (x, y₀) - c (x₀, y₀))
(c (x, y₁) - c (x₀, y₁))`, is `c`-concave on `U` for the cost restricted to `U × {y₀, y₁}`. Its
negative is the function `ψ_{x₀,y₀,y₁}` of the De Philippis–Figalli survey (arXiv p. 38). -/
private theorem isCConcave_min (U : Set X) (x₀ : X) (y₀ y₁ : Y) :
    IsCConcave (fun z : U × ({y₀, y₁} : Set Y) ↦ c (z.1, z.2)) fun x : U ↦
      ((min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) : ℝ) : EReal) := by
  suffices (fun x : U ↦ ((min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) : ℝ) : EReal)) =
      cTransformSymm (fun z : U × ({y₀, y₁} : Set Y) ↦ c (z.1, z.2))
        fun y ↦ (c (x₀, y) : EReal) from
    this ▸ isCConcave_cTransformSymm _ _
  funext x
  rw [cTransformSymm_apply,
    iInf_subtype'' ({y₀, y₁} : Set Y) fun y ↦ (c (x, y) : EReal) - (c (x₀, y) : EReal), iInf_pair,
    EReal.coe_strictMono.monotone.map_min, EReal.coe_sub, EReal.coe_sub]

/-- Membership in the `c`-superdifferential at `x₀` of the minimum of two cost sections normalized
at `x₀`, for the cost restricted to `U × V`. -/
private theorem mk_mem_cSuperdifferential_min_iff {U : Set X} {V : Set Y} {x₀ : U} {y₀ y₁ : Y}
    {y : V} :
    (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) (fun x : U ↦
      ((min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) : ℝ) : EReal)) ↔
      ∀ z ∈ U, min (c (z, y₀) - c (x₀, y₀)) (c (z, y₁) - c (x₀, y₁)) - c (z, y) ≤ -c (x₀, y) := by
  rw [mk_mem_cSuperdifferential_coe_iff]
  simp [Subtype.forall]

/-- Both points `y₀, y₁ ∈ V` lie in the `c`-superdifferential at `x₀` of the minimum of the two cost
sections normalized at `x₀`. -/
private theorem mk_mem_cSuperdifferential_min {U : Set X} {V : Set Y} (x₀ : U) {y₀ y₁ : Y}
    (hy₀ : y₀ ∈ V) (hy₁ : y₁ ∈ V) :
    (x₀, (⟨y₀, hy₀⟩ : V)) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) (fun x : U ↦
      ((min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) : ℝ) : EReal)) ∧
    (x₀, (⟨y₁, hy₁⟩ : V)) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) (fun x : U ↦
      ((min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) : ℝ) : EReal)) := by
  refine ⟨mk_mem_cSuperdifferential_min_iff.2 fun z _ ↦ ?_,
    mk_mem_cSuperdifferential_min_iff.2 fun z _ ↦ ?_⟩
  · linarith [min_le_left (c (z, y₀) - c (x₀, y₀)) (c (z, y₁) - c (x₀, y₁))]
  · linarith [min_le_right (c (z, y₀) - c (x₀, y₀)) (c (z, y₁) - c (x₀, y₁))]

end TestPotential

/-! ### Loeper's maximum principle, convexity, connectedness and Fréchet subdifferentials -/

section TopologicalTarget

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty Y] {c : E × Y → ℝ}
  {U : Set E} {V : Set Y}

/-- **Loeper's maximum principle makes `c`-subdifferentials `c`-convex** (De Philippis–Figalli
survey, Theorem 4.6, (iii) ⇒ convexity in (ii), arXiv p. 38). Let `x₀ ∈ U`. If `V` is `c`-convex
with respect to `{x₀}` and the cost satisfies Loeper's maximum principle on `U × V`, then for every
potential `φ` on `U` the momenta `-Dₓ c (x₀, y)` of the points `y` of the `c`-superdifferential of
`φ` at `x₀`, for the cost restricted to `U × V`, form a convex set.

The `c`-convexity of `V` cannot be dropped: for `c (x, y) = -x * y` on `U = ℝ` and
`V = (-2, -1) ∪ (1, 2)` Loeper's principle holds, while for `φ = -3 |·| / 2` the momenta of the
`c`-superdifferential at `0` form `[-3/2, -1) ∪ (1, 3/2]`. -/
theorem SatisfiesLoeperMaximumPrinciple.convex_image_cSuperdifferential
    (h : SatisfiesLoeperMaximumPrinciple c U V) (x₀ : U) (hV : IsCConvexSet c {x₀.val} V)
    (φ : U → EReal) :
    Convex ℝ ((fun y : V ↦ -fderiv ℝ (fun x ↦ c (x, y)) x₀) ''
      {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) φ}) := by
  rintro _ ⟨y₀, hy₀, rfl⟩ _ ⟨y₁, hy₁, rfl⟩ a t ha ht0 hat
  obtain rfl : a = 1 - t := eq_sub_of_add_eq hat
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, by linarith⟩
  obtain ⟨b, -, hb, -, -⟩ := exists_coe_of_mem_contactSet (cSuperdifferential_def _ _ ▸ hy₀)
  have h₀ := (mk_mem_cSuperdifferential_iff_forall_sub_le hb).1 hy₀
  have h₁ := (mk_mem_cSuperdifferential_iff_forall_sub_le hb).1 hy₁
  refine ⟨⟨cSegment c V x₀ y₀ y₁ t, hV.cSegment_mem (mem_singleton _) y₀.property y₁.property ht⟩,
    (mk_mem_cSuperdifferential_iff_forall_sub_le hb).2 fun x ↦ ?_,
    hV.neg_fderiv_cSegment (mem_singleton _) y₀.property y₁.property ht⟩
  have hL := satisfiesLoeperMaximumPrinciple_iff.1 h x₀ x₀.property y₀ y₀.property y₁
    y₁.property ((hV.convex (mem_singleton _)).segment_subset (mem_image_of_mem _ y₀.property)
    (mem_image_of_mem _ y₁.property)) x x.property t ht
  have h₀x := h₀ x
  have h₁x := h₁ x
  rw [hb] at h₀x h₁x ⊢
  cases hxφ : φ x using EReal.rec with
  | bot =>
    rw [← EReal.coe_sub]
    simp only [sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top, le_top]
  | top =>
    rw [hxφ, EReal.sub_top, ← EReal.coe_sub] at h₀x
    exact absurd (le_bot_iff.1 h₀x) (EReal.coe_ne_bot _)
  | coe r =>
    simp only [hxφ, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h₀x h₁x ⊢
    have hmin : r - b ≤ min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) :=
      le_min (by linarith) (by linarith)
    linarith

/-- **Loeper's maximum principle makes `c`-subdifferentials preconnected** (De Philippis–Figalli
survey, Theorem 4.6, (iii) ⇒ (i), arXiv p. 38). Let `x₀ ∈ U`. If `V` is `c`-convex with respect to
`{x₀}`, the cost satisfies Loeper's maximum principle on `U × V` and is twisted on `V` at `x₀`, and
`cExp c V x₀` is continuous on the momentum image of `V`, then for every potential `φ` on `U` the
`c`-superdifferential of `φ` at `x₀` is preconnected. -/
theorem SatisfiesLoeperMaximumPrinciple.isPreconnected_cSuperdifferential [TopologicalSpace Y]
    (h : SatisfiesLoeperMaximumPrinciple c U V) (x₀ : U) (hVc : IsCConvexSet c {x₀.val} V)
    (φ : U → EReal) (htw : InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x₀) V)
    (hcont : ContinuousOn (cExp c V x₀) ((fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V)) :
    IsPreconnected {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) φ} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have hS : Subtype.val '' {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) φ} =
      cExp c V x₀ '' ((fun y : V ↦ -fderiv ℝ (fun x ↦ c (x, y)) x₀) ''
        {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) φ}) := by
    rw [image_image]
    exact image_congr fun y _ ↦ (cExp_neg_fderiv htw y.property).symm
  rw [hS]
  refine (h.convex_image_cSuperdifferential x₀ hVc φ).isPreconnected.image _ (hcont.mono ?_)
  rintro _ ⟨y, -, rfl⟩
  exact mem_image_of_mem _ y.property

/-- A contact point at `x₀` of the minimum of two cost sections normalized at `x₀`, whose momentum
is the convex combination with weights `1 - t, t` of the momenta of `y₀` and `y₁`, satisfies
Loeper's inequality (4.12) at time `t`. -/
private theorem min_sub_le_sub_cSegment_of_contact {x₀ : E}
    (htw : InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x₀) V) {y₀ y₁ y : Y} (hy : y ∈ V) {t : ℝ}
    (hmom : -fderiv ℝ (fun x' ↦ c (x', y)) x₀ = (1 - t) • -fderiv ℝ (fun x' ↦ c (x', y₀)) x₀ +
      t • -fderiv ℝ (fun x' ↦ c (x', y₁)) x₀) {x : E}
    (hcon : min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) - c (x, y) ≤ -c (x₀, y)) :
    min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) ≤
      c (x, cSegment c V x₀ y₀ y₁ t) - c (x₀, cSegment c V x₀ y₀ y₁ t) := by
  rw [cSegment_def, ← hmom, cExp_neg_fderiv htw hy]
  linarith

/-- **Convex `c`-subdifferentials give Loeper's maximum principle** (De Philippis–Figalli survey,
Theorem 4.6, (ii) ⇒ (iii), arXiv p. 38). For a cost twisted on `V`, if for every potential
`c`-concave with respect to a finite set `K ⊆ V` the momenta of every `c`-subdifferential form a
convex set, then Loeper's maximum principle holds. -/
theorem satisfiesLoeperMaximumPrinciple_of_convex_image_cSuperdifferential
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (h : ∀ K ⊆ V, K.Finite → ∀ φ : E → ℝ,
      IsCConcave (fun z : U × K ↦ c (z.1, z.2)) (fun x : U ↦ (φ x : EReal)) → ∀ x₀ : U,
        Convex ℝ ((fun y : V ↦ -fderiv ℝ (fun x ↦ c (x, y)) x₀) ''
          {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
            fun x : U ↦ (φ x : EReal)})) :
    SatisfiesLoeperMaximumPrinciple c U V := by
  rw [satisfiesLoeperMaximumPrinciple_iff]
  intro x₀ hx₀ y₀ hy₀ y₁ hy₁ _ x hx t ht
  obtain ⟨hS₀, hS₁⟩ := mk_mem_cSuperdifferential_min (c := c) ⟨x₀, hx₀⟩ hy₀ hy₁
  obtain ⟨y, hyS, hy⟩ := h {y₀, y₁} (pair_subset hy₀ hy₁) (toFinite _)
    (fun x ↦ min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁))) (isCConcave_min U x₀ y₀ y₁)
    ⟨x₀, hx₀⟩ (mem_image_of_mem _ hS₀) (mem_image_of_mem _ hS₁) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)
  exact min_sub_le_sub_cSegment_of_contact (htw x₀ hx₀) y.property hy
    ((mk_mem_cSuperdifferential_min_iff (c := c) (x₀ := ⟨x₀, hx₀⟩)).1 hyS x hx)

/-- **Preconnected `c`-subdifferentials give Loeper's maximum principle** (De Philippis–Figalli
survey, Theorem 4.6, (i) ⇒ (iii), arXiv p. 38). Let `U ⊆ E` be open and `V ⊆ Y` a subset of a
topological space such that each `x' ↦ c (x', y)` (`y ∈ V`) is differentiable at every `x ∈ U`,
the derivative `y ↦ Dₓ c (x, y)` is continuous on `V`, and `c` is twisted on `V`. If for every real
potential `c`-concave with respect to a finite set `K ⊆ V` every `c`-subdifferential, for the cost
restricted to `U × V`, is preconnected, then Loeper's maximum principle holds. -/
theorem satisfiesLoeperMaximumPrinciple_of_isPreconnected_cSuperdifferential [TopologicalSpace Y]
    (hU : IsOpen U) (hc : ∀ x ∈ U, ∀ y ∈ V, DifferentiableAt ℝ (fun x' ↦ c (x', y)) x)
    (hcont : ∀ x ∈ U, ContinuousOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (h : ∀ K ⊆ V, K.Finite → ∀ φ : E → ℝ,
      IsCConcave (fun z : U × K ↦ c (z.1, z.2)) (fun x : U ↦ (φ x : EReal)) → ∀ x₀ : U,
        IsPreconnected {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
          fun x : U ↦ (φ x : EReal)}) :
    SatisfiesLoeperMaximumPrinciple c U V := by
  rw [satisfiesLoeperMaximumPrinciple_iff]
  intro x₀ hx₀ y₀ hy₀ y₁ hy₁ _ x hx t ht
  set φ : E → ℝ := fun x' ↦ min (c (x', y₀) - c (x₀, y₀)) (c (x', y₁) - c (x₀, y₁))
  set S := {y : V | (⟨x₀, hx₀⟩, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
    fun x' : U ↦ (φ x' : EReal)}
  have hS : IsPreconnected S := h {y₀, y₁} (pair_subset hy₀ hy₁) (toFinite _) φ
    (isCConcave_min U x₀ y₀ y₁) ⟨x₀, hx₀⟩
  obtain ⟨hS₀, hS₁⟩ := mk_mem_cSuperdifferential_min (c := c) ⟨x₀, hx₀⟩ hy₀ hy₁
  let g : V → StrongDual ℝ E := fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x₀
  have hg : ContinuousOn g S :=
    ((hcont x₀ hx₀).comp_continuous continuous_subtypeVal Subtype.prop).continuousOn
  have hsub : g '' S ⊆ segment ℝ (g ⟨y₀, hy₀⟩) (g ⟨y₁, hy₁⟩) := by
    rintro _ ⟨y, hyS, rfl⟩
    have hmax : ∀ z ∈ U, φ z - c (z, y) ≤ φ x₀ - c (x₀, y) := by
      simpa only [φ, sub_self, min_self, zero_sub] using
        (mk_mem_cSuperdifferential_min_iff (c := c) (x₀ := ⟨x₀, hx₀⟩)).1 hyS
    have hP : g y ∈ frechetSuperdifferential φ x₀ :=
      IsLocalMax.mem_frechetSuperdifferential (eventually_of_mem (hU.mem_nhds hx₀) hmax)
        (hc x₀ hx₀ y y.property).hasFDerivAt
    have hmem := frechetSuperdifferential_subset_convexHull_of_finite (hU.mem_nhds hx₀)
      (toFinite {y₀, y₁}) (fun y' hy' ↦ hc x₀ hx₀ y' (pair_subset hy₀ hy₁ hy'))
      (fun x' hx' _ hε ↦ by
        obtain ⟨⟨y', hy'⟩, h'⟩ :=
          (isCConcave_min U x₀ y₀ y₁).exists_forall_sub_le_sub_add ⟨x', hx'⟩ hε
        exact ⟨y', hy', fun z hz ↦ h' ⟨z, hz⟩⟩) hP
    dsimp only [g]
    rw [← convexHull_pair, ← image_pair (f := fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x₀)]
    exact convexHull_mono (image_mono (sep_subset _ _)) hmem
  have hseg := (hS.image g hg).segment_subset (mem_image_of_mem g hS₀) (mem_image_of_mem g hS₁) hsub
  obtain ⟨y, hyS, hy⟩ := hseg (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
  exact min_sub_le_sub_cSegment_of_contact (htw x₀ hx₀) y.property
    (by dsimp only [g] at hy; rw [hy]; module)
    ((mk_mem_cSuperdifferential_min_iff (c := c) (x₀ := ⟨x₀, hx₀⟩)).1 hyS x hx)

/-- **Loeper's maximum principle identifies `c`-subdifferentials with Fréchet subdifferentials**
(De Philippis–Figalli survey, Theorem 4.6, (iii) ⇒ (ii), arXiv p. 38). Let `E` be
finite-dimensional, `Y` a topological space, `U ∈ 𝓝 x₀`, `V ⊆ Y` `c`-convex with respect to `{x₀}`,
and `c` a cost satisfying Loeper's maximum principle on `U × V`. Assume `K ⊆ V` is compact, each
`y ↦ c (z, y)` (`z ∈ U`) is continuous on `K`, each `c (·, y)` (`y ∈ V`) is differentiable at `x₀`,
the functions `c (·, y)`, `y ∈ K`, are all differentiable on one neighbourhood of `x₀`, independent
of `y`, and `(x', y) ↦ Dₓ c (x', y)` is continuous within `univ ×ˢ K` at every `(x₀, y)`
(`y ∈ K`). If `ψ = -φ` is `c`-convex with respect to `K`, then the momenta `-Dₓ c (x₀, y)` of the
points `y` of the `c`-subdifferential of `ψ` at `x₀` (for the cost restricted to `U × V`) equal the
Fréchet subdifferential of `ψ` at `x₀`.

The compactness of `K` cannot be dropped: for `c (x, y) = -x * y` on `U = V = (-1, 1)`, which
satisfies all the other hypotheses, `ψ = |·|` is `c`-convex with respect to `V`, its Fréchet
subdifferential at `1 / 2` is `{1}`, while its `c`-subdifferential there is empty, since the slope
`1` is not a point of `V`. -/
theorem SatisfiesLoeperMaximumPrinciple.image_cSuperdifferential_eq_frechetSubdifferential
    [FiniteDimensional ℝ E] [TopologicalSpace Y] (h : SatisfiesLoeperMaximumPrinciple c U V)
    (x₀ : U) (hVc : IsCConvexSet c {x₀.val} V) {K : Set Y} (hK : IsCompact K) (hKV : K ⊆ V)
    {φ : E → ℝ} (hφ : IsCConcave (fun z : U × K ↦ c (z.1, z.2)) fun x : U ↦ (φ x : EReal))
    (hU : U ∈ 𝓝 x₀.val) (hc_cont : ∀ z ∈ U, ContinuousOn (fun y ↦ c (z, y)) K)
    (hc_diff_V : ∀ y ∈ V, DifferentiableAt ℝ (fun w ↦ c (w, y)) x₀)
    (hc_diff_K : ∀ᶠ x' in 𝓝 x₀.val, ∀ y ∈ K, DifferentiableAt ℝ (fun w ↦ c (w, y)) x')
    (hc_deriv : ∀ y ∈ K, ContinuousWithinAt (fun p : E × Y ↦ fderiv ℝ (fun w ↦ c (w, p.2)) p.1)
      (univ ×ˢ K) (x₀, y)) :
    (fun y : V ↦ -fderiv ℝ (fun x ↦ c (x, y)) x₀) ''
        {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
          fun x : U ↦ (φ x : EReal)} =
      frechetSubdifferential (fun x ↦ -φ x) x₀ := by
  set S := {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
    fun x : U ↦ (φ x : EReal)}
  have hS (y : V) : y ∈ S ↔ ∀ z ∈ U, φ z - c (z, y) ≤ φ x₀ - c (x₀, y) := by
    simp only [S, mem_ofPred_eq, mk_mem_cSuperdifferential_coe_iff, Subtype.forall]
  rw [frechetSubdifferential_neg]
  ext p
  rw [Set.mem_neg]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [neg_neg]
    exact IsLocalMax.mem_frechetSuperdifferential (eventually_of_mem hU ((hS y).1 hy))
      (hc_diff_V y y.property).hasFDerivAt
  intro hp
  have hneg : (fun y : V ↦ fderiv ℝ (fun x ↦ c (x, y)) x₀) '' S =
      -((fun y : V ↦ -fderiv ℝ (fun x ↦ c (x, y)) x₀) '' S) := by
    ext q
    simp only [mem_image, Set.mem_neg, neg_eq_iff_eq_neg, neg_neg]
  have hconv : Convex ℝ ((fun y : V ↦ fderiv ℝ (fun x ↦ c (x, y)) x₀) '' S) :=
    hneg ▸ (h.convex_image_cSuperdifferential x₀ hVc fun x : U ↦ (φ x : EReal)).neg
  have hsub : (fun y ↦ fderiv ℝ (fun x ↦ c (x, y)) x₀) ''
      {y ∈ K | ∀ z ∈ U, φ z - c (z, y) ≤ φ x₀ - c (x₀, y)} ⊆
      (fun y : V ↦ fderiv ℝ (fun x ↦ c (x, y)) x₀) '' S := by
    rintro _ ⟨y, ⟨hyK, hyc⟩, rfl⟩
    exact ⟨⟨y, hKV hyK⟩, (hS _).2 hyc, rfl⟩
  obtain ⟨y, hy, hyp⟩ := convexHull_min hsub hconv (frechetSuperdifferential_subset_convexHull hU
    hK hc_cont hc_diff_K hc_deriv (fun x' hx' _ hε ↦ by
      obtain ⟨⟨y', hy'⟩, h'⟩ := hφ.exists_forall_sub_le_sub_add ⟨x', hx'⟩ hε
      exact ⟨y', hy', fun z hz ↦ h' ⟨z, hz⟩⟩) hp)
  exact ⟨y, hy, by dsimp only at hyp ⊢; rw [hyp, neg_neg]⟩

end TopologicalTarget

/-! ### Loeper's theorem -/

section Loeper

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {c : E × F → ℝ} {U : Set E} {V : Set F}

/-- **Preconnected `c`-subdifferentials give A3w** (De Philippis–Figalli survey, Theorem 4.6,
(i) ⇒ (iv), arXiv p. 38). Let `U` be an open subset of a real Banach space, `V` a subset of a real
normed space, and `c` a cost of class `C⁴` on `U × V`, twisted on `V` and nondegenerate on
`U × interior V`. If for every real potential `c`-concave with respect to a finite set `K ⊆ V` every
`c`-subdifferential, for the cost restricted to `U × V`, is preconnected, then `c` satisfies the
weak Ma–Trudinger–Wang condition on `U × V`. Neither set needs to be `c`-convex with respect to the
other.

The source `U` must be open: the cost `c (x, y) = -⟪x, y⟫ + x₁² y₂² / 2` on `ℝ² × ℝ²` fails A3w at
`x = 0`, while for `U = {0}` every `c`-subdifferential is `V` itself. -/
theorem _root_.IsOpen.satisfiesWeakMTW_of_isPreconnected_cSuperdifferential [CompleteSpace E]
    (hU : IsOpen U) (hc : ContDiffOn ℝ 4 c (U ×ˢ V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (h : ∀ K ⊆ V, K.Finite → ∀ φ : E → ℝ,
      IsCConcave (fun z : U × K ↦ c (z.1, z.2)) (fun x : U ↦ (φ x : EReal)) → ∀ x₀ : U,
        IsPreconnected {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
          fun x : U ↦ (φ x : EReal)}) :
    SatisfiesWeakMTW c U V := by
  refine satisfiesWeakMTW_iff.2 fun x hx y hy ξ η hηξ ↦ ?_
  -- Nondegeneracy makes `F` complete.
  have : CompleteSpace F := ContinuousLinearMap.completeSpace_of_isInvertible (hnd x hx y hy)
  have hdiff (x : E) (hx : x ∈ U) (y : F) (hy : y ∈ V) :
      DifferentiableAt ℝ (fun x' ↦ c (x', y)) x :=
    ((hc.comp (contDiffOn_id.prodMk contDiffOn_const) fun x' hx' ↦ ⟨hx', hy⟩).contDiffAt
      (hU.mem_nhds hx)).differentiableAt four_ne_zero
  have hcont (x : E) (hx : x ∈ U) : ContinuousOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V :=
    (ContDiffOn.fderiv_left (f := fun x y ↦ c (x, y)) (n := 0) hU
      (hc.of_le (by norm_num))).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩
  exact ((satisfiesLoeperMaximumPrinciple_of_isPreconnected_cSuperdifferential hU hdiff hcont htw
    h).satisfiesWeakMTW hU (hc.mono (prod_mono_right interior_subset)) htw hnd).mtwTensor_nonneg
      hx hy hηξ

/-- **Failure of A3w gives a disconnected `c`-subdifferential on a closed ball of targets.** Let
`U` be an open subset of a real Banach space, `V` a subset of a real normed space, and `c` a cost of
class `C⁴` on `U × interior V`, twisted on `V` and nondegenerate on `U × interior V`. If `c` fails
A3w on `U × V`, there are a closed ball `Y ⊆ interior V` of positive radius and a real potential on
`U` one of whose `c`-superdifferential sections, for the cost restricted to `U × Y`, is not
preconnected. -/
theorem _root_.IsOpen.exists_closedBall_not_isPreconnected_cSuperdifferential [CompleteSpace E]
    (hU : IsOpen U) (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (h : ¬SatisfiesWeakMTW c U V) :
    ∃ y₀ : F, ∃ r > 0, closedBall y₀ r ⊆ interior V ∧ ∃ φ : E → ℝ, ∃ x₀ : U,
      ¬IsPreconnected {y : closedBall y₀ r | (x₀, y) ∈ cSuperdifferential
        (fun z : U × closedBall y₀ r ↦ c (z.1, z.2)) fun x : U ↦ (φ x : EReal)} := by
  by_contra! hcon
  refine h (satisfiesWeakMTW_iff.2 fun x hx y hy ξ η hηξ ↦ ?_)
  obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have hcs : ContDiffOn ℝ 4 c (U ×ˢ ball y s) := hc.mono (prod_mono_right hsV)
  have htws (x : E) (hx : x ∈ U) : InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) (ball y s) :=
    (htw x hx).mono (hsV.trans interior_subset)
  -- Any two points of a section over `ball y s` lie in the section over a smaller closed ball.
  have hA3 : SatisfiesWeakMTW c U (ball y s) := by
    refine hU.satisfiesWeakMTW_of_isPreconnected_cSuperdifferential hcs htws
      (fun x hx y hy ↦ hnd x hx y (hsV (interior_subset hy))) fun _ _ _ φ _ x₀ ↦
        isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
    obtain ⟨r, hr, hrs⟩ := exists_between (max_lt (mem_ball.1 a.property) (mem_ball.1 b.property))
    have hY : closedBall y r ⊆ ball y s := closedBall_subset_ball hrs
    have hpre := (hcon y r ((dist_nonneg.trans (le_max_left _ _)).trans_lt hr) (hY.trans hsV)
      φ x₀).image _ (continuous_inclusion hY).continuousOn
    simp only [mem_ofPred_eq, mk_mem_cSuperdifferential_coe_iff] at ha hb hpre ⊢
    refine ⟨_, image_subset_iff.2 fun _ ↦ id, ?_, ?_, hpre⟩
    · exact ⟨⟨a, ((le_max_left _ _).trans_lt hr).le⟩, ha, rfl⟩
    · exact ⟨⟨b, ((le_max_right _ _).trans_lt hr).le⟩, hb, rfl⟩
  -- The tensor at `(x, y)` is the same with respect to `ball y s` and to `V`.
  obtain ⟨L, hL⟩ := hnd x hx y hy
  have hO : IsOpen (U ×ˢ ball y s) := hU.prod isOpen_ball
  have hD : ContDiffAt ℝ 1 (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y :=
    ((ContDiffOn.fderiv_partial_of_isOpen (hcs.of_le (by norm_num)) hO).contDiffAt
      (hO.mem_nhds ⟨hx, mem_ball_self hs⟩)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hyb : ball y s ∈ nhds y := ball_mem_nhds y hs
  rw [← (htws x hx).mtwTensor_eq_of_mem_nhds hyb (htw x hx) (mem_interior_iff_mem_nhds.1 hy)
    (hL ▸ hD.hasStrictFDerivAt_fderiv one_ne_zero)]
  exact hA3.mtwTensor_nonneg hx (mem_interior_iff_mem_nhds.2 hyb) hηξ

/-- **Loeper's theorem** (De Philippis–Figalli survey, Theorem 4.6, arXiv p. 38). Let `E` be a
finite-dimensional real normed space, `F` a real normed space, `U ⊆ E` and `V ⊆ F` open, and `c` a
cost of class `C⁴` on `U × V`, twisted in both variables and nondegenerate (the survey's (C0)–(C3)),
with `V` `c`-convex with respect to `U` and `U` `c*`-convex with respect to `V`. Nondegeneracy asks
that the derivative of `y ↦ Dₓ c (x, y)` be invertible at every point of `U × V`; since `E` is
finite-dimensional, the derivative of `x ↦ D_y c (x, y)` is then invertible there too, and `F` is
finite-dimensional when `U × V` is nonempty. Writing the survey's `c`-convex functions `ψ` on `U`
as `-φ` for `φ` `c`-concave for the cost restricted to `U × V`, and their `c`-subdifferentials
`∂ᶜψ(x₀)` as the fibres at `x₀` of `TauCeti.cSuperdifferential`, the following are equivalent:

1. (i) every `c`-subdifferential `∂ᶜψ(x₀)` of a `c`-convex `ψ` is preconnected;
2. (ii) for every `ψ` that is `c`-convex with respect to a compact set `K ⊆ V` of targets and every
   `x₀ ∈ U`, the momenta `-Dₓ c (x₀, y)` of the points `y ∈ ∂ᶜψ(x₀)` form a convex set, equal to the
   Fréchet subdifferential of `ψ` at `x₀`;
3. (iii) Loeper's maximum principle (4.12);
4. (iv) the weak Ma–Trudinger–Wang condition (A3w), (4.13).

For counterexamples showing the necessity of these hypotheses, see
`SatisfiesLoeperMaximumPrinciple.convex_image_cSuperdifferential` (for `V` `c`-convex),
`SatisfiesLoeperMaximumPrinciple.image_cSuperdifferential_eq_frechetSubdifferential` (for compact
`K`, and for the empty subdifferential behind preconnectedness), and the module docstring of
`TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper.Sufficiency` (for `U` `c*`-convex). -/
theorem satisfiesLoeperMaximumPrinciple_tfae [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hV : IsOpen V) (hc : ContDiffOn ℝ 4 c (U ×ˢ V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (htw' : ∀ y ∈ V, InjOn (fun x ↦ fderiv ℝ (fun y' ↦ c (x, y')) y) U)
    (hnd : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (hVU : IsCConvexSet c U V) (hUV : IsCConvexSet (fun z ↦ c z.swap) V U) :
    List.TFAE [
      ∀ φ : U → EReal, IsCConcave (fun z : U × V ↦ c (z.1, z.2)) φ → ∀ x₀ : U,
        IsPreconnected {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2)) φ},
      ∀ K ⊆ V, IsCompact K → ∀ φ : E → ℝ,
        IsCConcave (fun z : U × K ↦ c (z.1, z.2)) (fun x : U ↦ (φ x : EReal)) → ∀ x₀ : U,
          Convex ℝ ((fun y : V ↦ -fderiv ℝ (fun x ↦ c (x, y)) x₀) ''
            {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
              fun x : U ↦ (φ x : EReal)}) ∧
          (fun y : V ↦ -fderiv ℝ (fun x ↦ c (x, y)) x₀) ''
            {y : V | (x₀, y) ∈ cSuperdifferential (fun z : U × V ↦ c (z.1, z.2))
              fun x : U ↦ (φ x : EReal)} = frechetSubdifferential (fun x ↦ -φ x) x₀,
      SatisfiesLoeperMaximumPrinciple c U V,
      SatisfiesWeakMTW c U V] := by
  have hc₁ : ContDiffOn ℝ 1 c (U ×ˢ V) := hc.of_le (by norm_num)
  have hc₂ : ContDiffOn ℝ 2 c (U ×ˢ V) := hc.of_le (by norm_num)
  have hdiff (x : E) (hx : x ∈ U) (y : F) (hy : y ∈ V) :
      DifferentiableAt ℝ (fun x' ↦ c (x', y)) x :=
    ((hc₁.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩)).differentiableAt one_ne_zero).comp x
      (differentiableAt_id.prodMk (differentiableAt_const y))
  have hderiv := (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hc₁)
    (hU.prod hV)).continuousOn
  tfae_have 1 → 4 := fun h ↦ hU.satisfiesWeakMTW_of_isPreconnected_cSuperdifferential hc htw
    (fun x hx y hy ↦ hnd x hx y (interior_subset hy)) fun _ hKV _ _ hφ ↦
      h _ (hφ.of_comp_right (c := fun z : U × V ↦ c (z.1, z.2)) (Set.inclusion hKV))
  tfae_have 3 → 1 := fun h φ _ x₀ ↦
    h.isPreconnected_cSuperdifferential x₀ (hVU.mono (singleton_subset_iff.2 x₀.property)) φ
      (htw x₀ x₀.property) fun _ ⟨y, hy, hyEq⟩ ↦ by
      obtain ⟨L, hL⟩ := hnd x₀ x₀.property y hy
      rw [← hyEq]
      exact ((hc₂.contDiffAt ((hU.prod hV).mem_nhds ⟨x₀.property, hy⟩)).hasStrictFDerivAt_cExp
        hL (htw x₀ x₀.property) (hV.mem_nhds hy)).continuousAt.continuousWithinAt
  tfae_have 3 → 2 := fun h K hKV hK φ hφ x₀ ↦
    ⟨h.convex_image_cSuperdifferential x₀ (hVU.mono (singleton_subset_iff.2 x₀.property)) _,
      h.image_cSuperdifferential_eq_frechetSubdifferential x₀
        (hVU.mono (singleton_subset_iff.2 x₀.property)) hK hKV hφ (hU.mem_nhds x₀.property)
        (fun z hz ↦ hc₁.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ ⟨hz, hKV hy⟩)
        (fun y hy ↦ hdiff x₀ x₀.property y hy)
        (eventually_of_mem (hU.mem_nhds x₀.property) fun x' hx' y hy ↦ hdiff x' hx' y (hKV hy))
        fun y hy ↦ (hderiv (x₀, y) ⟨x₀.property, hKV hy⟩).mono_of_mem_nhdsWithin <| by
          rw [nhdsWithin_prod_eq, nhdsWithin_univ]
          exact Filter.prod_mem_prod (hU.mem_nhds x₀.property)
            (nhdsWithin_le_nhds (hV.mem_nhds (hKV hy)))⟩
  tfae_have 2 → 3 := fun h ↦ satisfiesLoeperMaximumPrinciple_of_convex_image_cSuperdifferential htw
    fun K hKV hK φ hφ x₀ ↦ (h K hKV hK.isCompact φ hφ x₀).1
  tfae_have 3 ↔ 4 := by
    rcases (U ×ˢ V).eq_empty_or_nonempty with h0 | ⟨⟨x, y⟩, hx, hy⟩
    · have h0' (x : E) (hx : x ∈ U) (y : F) (hy : y ∈ V) : False :=
        (h0 ▸ mk_mem_prod hx hy : (x, y) ∈ (∅ : Set (E × F)))
      exact iff_of_true
        (satisfiesLoeperMaximumPrinciple_iff.2 fun x hx y hy ↦ (h0' x hx y hy).elim)
        (satisfiesWeakMTW_iff.2 fun x hx y hy ↦ (h0' x hx y (interior_subset hy)).elim)
    -- Nondegeneracy makes `F` complete and gives nondegeneracy in the other variable.
    have : CompleteSpace F := ContinuousLinearMap.completeSpace_of_isInvertible (hnd x hx y hy)
    exact satisfiesLoeperMaximumPrinciple_iff_satisfiesWeakMTW hU hV hc htw htw' hnd
      (fun x hx y hy ↦ (hasFDerivAt_spatialFDeriv (𝕜 := ℝ) (by
        simpa using hc₂.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩))).fderiv ▸
          (hnd x hx y hy).flip) hUV
  tfae_finish

end Loeper

end TauCeti
