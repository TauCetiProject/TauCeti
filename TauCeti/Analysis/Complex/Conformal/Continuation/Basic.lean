/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.LocallyConstant.Preconnected
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Analytic continuation along a path

An **analytic continuation along a path** `γ` is the classical device that turns a single
holomorphic germ into a multi-valued function: one carries the germ along `γ`, re-expanding it at
each parameter time. This file introduces that notion and proves its fundamental property, that a
continuation is **determined by its initial germ**.

A continuation is recorded as a family `f : X → ℂ → E` of functions indexed by the path parameter,
subject to the requirement that `f t` be analytic at `γ t` and that the germ of `f u` at `γ u`
agree with the germ of `f t` at `γ u` for all `u` near `t`. Equivalently — and this is the way to
read the definition — the assignment `t ↦ (germ of f t at γ t)` is a *continuous lift* of `γ` to
the étale space of holomorphic germs — literally so, by
`TauCeti.isAnalyticContinuationAlong_iff_continuousOn_germPoint` of
`Conformal/Continuation/Etale.lean`. The classical "chain of overlapping discs" definition is the
same condition written with explicit discs; the germ formulation avoids carrying the discs around.

The parameter space `X` is an arbitrary topological space, and the parameter set `s : Set X` is
constrained only by `IsPreconnected` where the mathematics needs it. Nothing here uses the order or
the field structure of the reals, so the usual `X = ℝ` with `s = Set.Icc 0 1` and Mathlib's
`Path`, whose parameter space is `unitInterval`, are both directly available.

## Generality

The germs carried are germs of maps `ℂ → E` into a complex normed space `E`. The generality is
free rather than speculative: every analytic fact this file consumes is one Mathlib already states
for maps into an arbitrary normed space, so the scalar case is not one line shorter. The
uniqueness theorem rests on Mathlib's identity principle
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` and on the openness of the analyticity locus
`AnalyticAt.exists_ball_analyticOnNhd`; `DifferentiableOn.analyticOnNhd` produces continuations
from holomorphy; and the closure lemmas below consume `AnalyticAt.deriv`, `.add` and `.neg`, and
`AnalyticAt.mul` and `.pow` for the two that multiply germs. These are inputs consumed from Mathlib
at whatever generality Mathlib provides; the conformal-mapping theorems that consume this file —
the monodromy theorem (`Conformal/Monodromy.lean`) and global branches
(`Conformal/GlobalBranch.lean`) — are scalar and stay scalar, instantiating `E = ℂ`.

Completeness of `E` is asked for only where the Mathlib inputs ask for it: the derivative closure
`TauCeti.IsAnalyticContinuationAlong.deriv`, the construction from holomorphy
`TauCeti.IsAnalyticContinuationAlong.of_differentiableOn` (with their `ContinuesAlong` and
`ContinuesInside` counterparts), and the comparison lemma
`TauCeti.IsAnalyticContinuationAlong.eventuallyEq_of_mapsTo`. The definition itself, the gluing and
reparametrisation lemmas, the closure under sums and products, and the whole uniqueness theorem
`TauCeti.IsAnalyticContinuationAlong.eventuallyEq` with its consequences hold for every complex
normed space `E`: the uniqueness argument passes to `UniformSpace.Completion E`, which is complete
and into which `E` embeds injectively, so that `AnalyticAt.exists_ball_analyticOnNhd` applies to the
composites with the embedding.

The *domain* stays `ℂ`: a path in a higher-dimensional domain is not the object the monodromy
theorem and its consumers are about, and `deriv` — under which continuations are closed below — is
one-dimensional. The two closure lemmas that multiply germs,
`TauCeti.IsAnalyticContinuationAlong.mul` and `.pow`, ask for a complex normed algebra `A` in place
of `E`, again the generality at which Mathlib states `AnalyticAt.mul`.

## The uniqueness theorem

`TauCeti.IsAnalyticContinuationAlong.eventuallyEq`: two continuations along the same path over a
preconnected parameter set whose germs agree at one parameter time agree at every parameter time.

The proof is the standard connectedness argument. Germ agreement is a *locally constant* property
of the parameter: at a time `t`, both `f t` and `g t`, composed with the embedding into the
completion of `E`, are analytic on a common disc `D` about `γ t`, so by the identity principle
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) their germs agree at one point of `D` exactly
when they agree at every point of `D` (the embedding is injective, so agreement of the composites is
agreement of the germs) — and for `u` near `t` the point `γ u` lies in `D` while the germs of
`f u, g u` at `γ u` are those of `f t, g t`.
A locally constant property on a preconnected parameter set is constant
(`IsLocallyConstant.apply_eq_of_preconnectedSpace`).

## Continuability as a property of the initial germ

A continuation is determined by its initial germ, so *being continuable* is a property of that
germ alone. `TauCeti.ContinuesAlong` records it for a single path of the unit interval, and
`TauCeti.ContinuesInside` for every path inside a domain issuing from a base point; both transport
across eventual equality of the initial function (`TauCeti.continuesAlong_congr`,
`TauCeti.continuesInside_congr`). `TauCeti.ContinuesInside` is the hypothesis of the monodromy
theorem for a simply connected domain (`Conformal/GlobalBranch.lean`).

Both predicates are closed under the additive and the ring operations and under differentiation,
because a continuation of a combination of germs is the corresponding combination of continuations
of the parts: the closure lemmas of `TauCeti.IsAnalyticContinuationAlong` transport to them
verbatim, with no choice of continuation to reconcile. A function analytic at every point of a
continuous path continues along it via the constant family
(`TauCeti.ContinuesAlong.of_analyticAt`), so
continuability is a condition one may check on the pieces of a germ built from simpler ones.
They are also closed under concatenating paths, which `Continuation/Trans.lean` proves.

## Relation to the monodromy theorem

This is the prerequisite that the monodromy theorem needs: uniqueness of the continuation along a
*fixed* path. The monodromy theorem itself compares continuations along *homotopic* paths, and in
the étale-space picture is an instance of Mathlib's abstract `IsLocalHomeomorph.monodromy_theorem`
(`Mathlib/Topology/Homotopy/Lifting.lean`), whose docstring describes exactly this application; the
uniqueness proved here is the concrete form of the separatedness hypothesis that abstract theorem
consumes. That étale space is built in `TauCeti/Analysis/Complex/HolomorphicSheaf.lean`, and
`Conformal/Continuation/Etale.lean` supplies the continuation/lift correspondence needed to apply
the abstract theorem to it.

## Main definitions and results

* `TauCeti.IsAnalyticContinuationAlong` — `f` is an analytic continuation along `γ` over the
  parameter set `s`.
* `TauCeti.IsAnalyticContinuationAlong.const`, `.of_differentiableOn` — a holomorphic function
  continues itself along any path in its domain.
* `TauCeti.IsAnalyticContinuationAlong.congr`, `.congr_path` — only the carried germs matter, and
  only the values of the path on the parameter set.
* `TauCeti.IsAnalyticContinuationAlong.union`, `.extend_Iic` — continuations glue over two
  **closed** parameter sets, and an initial-segment continuation extends across `[t₁, t₂]` by any
  continuation over `[t₁, t₂]` matching its terminal germ.
* `TauCeti.IsAnalyticContinuationAlong.deriv`, `.add`, `.mul`, `.neg`, `.sub`, `.pow`,
  `.analyticAt_comp`, `.comp_analyticAt`, `.eval`, `.pi`, `.castLE` — continuations are closed
  under the germ-wise operations, analytic post- and pre-composition, and finite-product projection,
  assembly, and truncation.
* `TauCeti.IsAnalyticContinuationAlong.reparam` — a continuation transports along any
  reparametrisation of the path by a continuous map into its parameter set, of which restriction
  to a smaller parameter set (`TauCeti.IsAnalyticContinuationAlong.mono`) is the identity case.
* `TauCeti.IsAnalyticContinuationAlong.eventuallyEq` — **uniqueness**: a continuation over a
  preconnected parameter set is determined by its germ at a single time.
* `TauCeti.IsAnalyticContinuationAlong.eventuallyEq_of_mapsTo` — continuing a holomorphic function
  along a path that stays inside its domain gives that function back.
* `TauCeti.exists_isAnalyticContinuationAlong_of_forall_exists_nhds` — a germ with a property that
  extends locally continues along a path, keeping the property. The property may depend on the
  parameter time (`TauCeti.exists_isAnalyticContinuationAlong_of_forall_exists_nhds_parameter`).
* `TauCeti.ContinuesAlong`, `TauCeti.ContinuesInside` — continuability of a germ along one path,
  and along every path inside a domain. Neither body is exposed; downstream files use them through
  `TauCeti.continuesAlong_iff_exists`, `TauCeti.ContinuesInside.continuesAlong` and
  `TauCeti.ContinuesInside.of_forall`.
* `TauCeti.ContinuesInside.of_forall_exists_nhds` — a germ with a property that extends locally
  continues inside a domain.
* `TauCeti.ContinuesAlong.add`, `.mul`, `.neg`, `.sub`, `.pow`, `.deriv`,
  `.analyticOnNhd_univ_comp`, `.comp_analyticAt`, `.eval`, `.pi`, `.castLE` and their
  `TauCeti.ContinuesInside` counterparts (with `.comp_analyticOnNhd`) — continuability of a germ
  is inherited by sums, products, differences, powers, derivatives, analytic post- and
  pre-composition, and finite-product projection, assembly, and truncation.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 8 §1.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX §2–3.
* W. Rudin, *Real and Complex Analysis*, Ch. 16.
-/

public section

namespace TauCeti

open Filter Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] {f g : X → ℂ → E} {γ : X → ℂ} {s : Set X}

/-! ### Germ agreement is a locally constant property -/

/-- Two functions analytic on a ball whose germs agree at one point of the ball have equal germs
at every point of the ball. This is the identity principle in germ form: the ball is preconnected,
so agreement near one of its points propagates to all of it, and the ball is open, so agreement on
it is agreement near each of its points. -/
theorem eventuallyEq_nhds_of_analyticOnNhd_ball {F G : ℂ → E} {c : ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball c r)) (hG : AnalyticOnNhd ℂ G (ball c r)) {z w : ℂ}
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) (h : F =ᶠ[𝓝 z] G) :
    F =ᶠ[𝓝 w] G :=
  eventually_of_mem (isOpen_ball.mem_nhds hw)
    (hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball c r).isPreconnected hz h)

/-- **Germ agreement is locally constant.** If `F` and `G` are both analytic at `z`, then for all
`w` near `z` the germs of `F` and `G` agree at `w` exactly when they agree at `z`. -/
theorem eventually_eventuallyEq_iff_of_analyticAt {F G : ℂ → E} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z) :
    ∀ᶠ w in 𝓝 z, ((F =ᶠ[𝓝 w] G) ↔ (F =ᶠ[𝓝 z] G)) := by
  -- pass to the completion, which is complete, and use that the embedding is injective
  let e : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hiff : ∀ w, (F =ᶠ[𝓝 w] G) ↔ (e ∘ F =ᶠ[𝓝 w] e ∘ G) := fun w =>
    ⟨fun h => h.mono fun _ hx => congrArg e hx,
      fun h => h.mono fun _ hx => UniformSpace.Completion.coe_injective E hx⟩
  obtain ⟨r₁, hr₁, hF'⟩ := (e.analyticAt (F z) |>.comp hF).exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hG'⟩ := (e.analyticAt (G z) |>.comp hG).exists_ball_analyticOnNhd
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hFr : AnalyticOnNhd ℂ (e ∘ F) (ball z (min r₁ r₂)) :=
    hF'.mono (ball_subset_ball (min_le_left _ _))
  have hGr : AnalyticOnNhd ℂ (e ∘ G) (ball z (min r₁ r₂)) :=
    hG'.mono (ball_subset_ball (min_le_right _ _))
  have hz : z ∈ ball z (min r₁ r₂) := mem_ball_self hr
  filter_upwards [ball_mem_nhds z hr] with w hw
  rw [hiff, hiff]
  exact ⟨fun h => eventuallyEq_nhds_of_analyticOnNhd_ball hFr hGr hw hz h,
    fun h => eventuallyEq_nhds_of_analyticOnNhd_ball hFr hGr hz hw h⟩

/-! ### Analytic continuation along a path -/

/-- `IsAnalyticContinuationAlong f γ s` says that the family `f` is an **analytic continuation
along the path `γ`** over the parameter set `s`: for each parameter time `t ∈ s` the function `f t`
is analytic at the point `γ t`, and the germ carried at time `t` is locally constant in `t`, in the
sense that `f u` and `f t` have the same germ at `γ u` for every `u ∈ s` close enough to `t`.

Only the germ of `f t` at `γ t` matters; the values of `f t` away from `γ t` are unconstrained.
Reading the germs as points of the étale space of holomorphic germs over `ℂ`, the condition says
precisely that `t ↦ (germ of f t at γ t)` is a continuous lift of `γ`; that is
`TauCeti.isAnalyticContinuationAlong_iff_continuousOn_germPoint`. -/
structure IsAnalyticContinuationAlong (f : X → ℂ → E) (γ : X → ℂ) (s : Set X) : Prop where
  /-- The path is continuous on the parameter set. -/
  continuousOn : ContinuousOn γ s
  /-- At each parameter time the carried function is analytic at the corresponding path point. -/
  analyticAt : ∀ t ∈ s, AnalyticAt ℂ (f t) (γ t)
  /-- The carried germ varies continuously: nearby parameter times carry the same germ. -/
  locallyEq : ∀ t ∈ s, ∀ᶠ u in 𝓝[s] t, f u =ᶠ[𝓝 (γ u)] f t

namespace IsAnalyticContinuationAlong

/-- **A continuation transports along a reparametrisation of the path.** Precomposing both the
family and the path with a map `φ` of parameters that is continuous on `s'` and sends `s'` into `s`
again gives a continuation, over `s'` and along the reparametrised path `γ ∘ φ`.

Nothing further is asked of `φ` — it need not be injective, monotone, or cover `s` — so this
covers restriction (`TauCeti.IsAnalyticContinuationAlong.mono`, the case `φ = id`), reversal of a
path, and the passage between the parameter conventions `X = ℝ` with `s = Icc 0 1` and
`X = unitInterval` with `s = univ` that this file's two layers use. Only this direction is claimed:
if `φ '' s'` fails to cover `s` then part of the original path is dropped, so continuing along
`γ ∘ φ` does not in general continue along `γ`. The germ carried at a reparametrised time is by
construction the germ carried at the original time, so no uniqueness argument is needed: the
conclusion is about the *same* family, read along `φ`. -/
theorem reparam {Y : Type*} [TopologicalSpace Y] {φ : Y → X} {s' : Set Y}
    (hf : IsAnalyticContinuationAlong f γ s) (hφ : ContinuousOn φ s')
    (hmaps : Set.MapsTo φ s' s) :
    IsAnalyticContinuationAlong (f ∘ φ) (γ ∘ φ) s' where
  continuousOn := hf.continuousOn.comp hφ hmaps
  analyticAt t ht := hf.analyticAt (φ t) (hmaps ht)
  locallyEq t ht :=
    ((hφ t ht).tendsto_nhdsWithin hmaps).eventually (hf.locallyEq (φ t) (hmaps ht))

/-- A continuation restricts to any smaller parameter set: the case `φ = id` of
`TauCeti.IsAnalyticContinuationAlong.reparam`. -/
theorem mono (hf : IsAnalyticContinuationAlong f γ s) {s' : Set X} (hs' : s' ⊆ s) :
    IsAnalyticContinuationAlong f γ s' :=
  hf.reparam (φ := id) continuousOn_id hs'

/-- **Continuations glue over closed parameter sets.** One family of germs that is a continuation
along `γ` over each of two closed parameter sets is a continuation over their union.

Closedness is essential rather than cosmetic. At a parameter time outside the closure of `s` the
locality condition over `s` is vacuous, so it says nothing about how the germ carried there
relates to the germs carried on `s`; taking both sets closed makes every parameter time of the
union cling only to the piece it already lies in. -/
theorem union {s' : Set X} (hf : IsAnalyticContinuationAlong f γ s)
    (hf' : IsAnalyticContinuationAlong f γ s') (hs : IsClosed s) (hs' : IsClosed s') :
    IsAnalyticContinuationAlong f γ (s ∪ s') where
  continuousOn := hf.continuousOn.union_of_isClosed hf'.continuousOn hs hs'
  analyticAt u hu := hu.elim (hf.analyticAt u) (hf'.analyticAt u)
  locallyEq u _ := by
    rw [nhdsWithin_union, eventually_sup]
    constructor
    · by_cases hus : u ∈ s
      · exact hf.locallyEq u hus
      · have hcl : u ∉ closure s := by rwa [hs.closure_eq]
        rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hcl]
        exact eventually_bot
    · by_cases hus' : u ∈ s'
      · exact hf'.locallyEq u hus'
      · have hcl : u ∉ closure s' := by rwa [hs'.closure_eq]
        rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hcl]
        exact eventually_bot

/-- The constant family is a continuation: a function analytic at every point of the path
continues itself along it. -/
theorem const {F : ℂ → E} (hγ : ContinuousOn γ s) (hF : ∀ t ∈ s, AnalyticAt ℂ F (γ t)) :
    IsAnalyticContinuationAlong (fun _ => F) γ s where
  continuousOn := hγ
  analyticAt := hF
  locallyEq _ _ := .of_forall fun _ => .rfl

/-- A holomorphic function on an open set continues itself along any path that stays in that
set. This is the source of the continuations that a single-valued function admits. -/
theorem of_differentiableOn [CompleteSpace E] {U : Set ℂ} {F : ℂ → E} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hγ : ContinuousOn γ s) (hmem : ∀ t ∈ s, γ t ∈ U) :
    IsAnalyticContinuationAlong (fun _ => F) γ s :=
  const hγ fun t ht => hF.analyticOnNhd hU _ (hmem t ht)

/-- **A continuation depends only on the germs it carries.** Replacing each `f t` by a function
with the same germ at `γ t` again gives a continuation along `γ`. -/
protected theorem congr (hf : IsAnalyticContinuationAlong f γ s) {f' : X → ℂ → E}
    (h : ∀ t ∈ s, f' t =ᶠ[𝓝 (γ t)] f t) : IsAnalyticContinuationAlong f' γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).congr (h t ht).symm
  locallyEq t ht := by
    have hball := eventually_eventuallyEq_iff_of_analyticAt
      ((hf.analyticAt t ht).congr (h t ht).symm) (hf.analyticAt t ht)
    filter_upwards [(hf.continuousOn t ht).eventually hball, hf.locallyEq t ht,
      self_mem_nhdsWithin] with u hiff hfu hu
    exact ((h u hu).trans hfu).trans (hiff.mpr (h t ht)).symm

/-- **Extending an initial-segment continuation across `[t₁, t₂]`.** In a linearly ordered space
with order-closed topology, continuations `f` over `Set.Iic t₁` and `g` over `Set.Icc t₁ t₂`
matching as germs at `t₁` glue to a continuation over `Set.Iic t₂`. -/
theorem extend_Iic [LinearOrder X] [OrderClosedTopology X] {t₁ t₂ : X}
    (hf : IsAnalyticContinuationAlong f γ (Set.Iic t₁))
    (hg : IsAnalyticContinuationAlong g γ (Set.Icc t₁ t₂)) (hmatch : f t₁ =ᶠ[𝓝 (γ t₁)] g t₁) :
    IsAnalyticContinuationAlong (fun t => if t ≤ t₁ then f t else g t) γ (Set.Iic t₂) := by
  let g' : X → ℂ → E := fun t => if t ≤ t₁ then f t else g t
  rcases le_total t₁ t₂ with ht₁₂ | ht₂₁
  · have hleft : IsAnalyticContinuationAlong g' γ (Set.Iic t₁) :=
      hf.congr fun t ht => by simp [g', Set.mem_Iic.mp ht]
    have hright : IsAnalyticContinuationAlong g' γ (Set.Icc t₁ t₂) :=
      hg.congr fun t ht => by
        if hle : t ≤ t₁ then obtain rfl : t = t₁ := le_antisymm hle ht.1; simpa [g'] using hmatch
        else simp [g', hle]
    exact Set.Iic_union_Icc_eq_Iic ht₁₂ ▸ hleft.union hright isClosed_Iic isClosed_Icc
  · exact (hf.mono (Set.Iic_subset_Iic.mpr ht₂₁)).congr fun t ht => by
      simp [(Set.mem_Iic.mp ht).trans ht₂₁]

/-- **A continuation depends on the path only through its values on the parameter set.** This is
the path-level companion of `TauCeti.IsAnalyticContinuationAlong.congr`, which says the same for
the family of germs. -/
theorem congr_path (hf : IsAnalyticContinuationAlong f γ s) {γ' : X → ℂ} (h : Set.EqOn γ' γ s) :
    IsAnalyticContinuationAlong f γ' s where
  continuousOn := hf.continuousOn.congr h
  analyticAt u hu := by rw [h hu]; exact hf.analyticAt u hu
  locallyEq u hu := by
    filter_upwards [hf.locallyEq u hu, self_mem_nhdsWithin] with v hv hvs
    rwa [h hvs]

/-- Differentiating a continuation term by term gives a continuation of the derivative germ. -/
protected theorem deriv [CompleteSpace E] (hf : IsAnalyticContinuationAlong f γ s) :
    IsAnalyticContinuationAlong (fun t => _root_.deriv (f t)) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).deriv
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.deriv

/-- Continuations add: the pointwise sum family `f + g` continues along `γ` as well. -/
protected theorem add (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) :
    IsAnalyticContinuationAlong (f + g) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).add (hg.analyticAt t ht)
  locallyEq t ht := by
    filter_upwards [hf.locallyEq t ht, hg.locallyEq t ht] with u hu hu' using hu.add hu'

/-- Continuations negate: the pointwise negation family `-f` continues along `γ` as well. -/
protected theorem neg (hf : IsAnalyticContinuationAlong f γ s) :
    IsAnalyticContinuationAlong (-f) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).neg
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.neg

/-- Continuations subtract: the pointwise difference family `f - g` continues along `γ` as
well. -/
protected theorem sub (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) :
    IsAnalyticContinuationAlong (f - g) γ s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {f g : X → ℂ → A}

/-- Continuations multiply: the pointwise product family `f * g` continues along `γ` as well.

The germs are allowed to take values in any complex normed algebra, which is the generality at
which Mathlib's `AnalyticAt.mul` is stated. -/
protected theorem mul (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) :
    IsAnalyticContinuationAlong (f * g) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).mul (hg.analyticAt t ht)
  locallyEq t ht := by
    filter_upwards [hf.locallyEq t ht, hg.locallyEq t ht] with u hu hu' using hu.mul hu'

/-- Continuations take powers: the pointwise power family `f ^ n` continues along `γ` as well. -/
protected theorem pow (hf : IsAnalyticContinuationAlong f γ s) (n : ℕ) :
    IsAnalyticContinuationAlong (f ^ n) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).pow n
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.pow_const n

end Algebra

/-- **Continuations compose with analytic maps.** Post-composing each carried function `f t` with a
map `Φ : E → F` that is complex analytic at `f t (γ t)` produces a continuation of the composite
germ along `γ`. -/
theorem analyticAt_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hf : IsAnalyticContinuationAlong f γ s) {Φ : E → F}
    (hΦ : ∀ t ∈ s, AnalyticAt ℂ Φ (f t (γ t))) :
    IsAnalyticContinuationAlong (fun t z => Φ (f t z)) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hΦ t ht).comp (hf.analyticAt t ht)
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.fun_comp Φ

/-- **Continuations pull back along analytic argument maps.** Precomposing each carried function
`f t` with a map `ψ : ℂ → ℂ` analytic at `γ t` turns a continuation along `ψ ∘ γ` into a
continuation along `γ`. -/
theorem comp_analyticAt {ψ : ℂ → ℂ} (hf : IsAnalyticContinuationAlong f (ψ ∘ γ) s)
    (hγ : ContinuousOn γ s) (hψ : ∀ t ∈ s, AnalyticAt ℂ ψ (γ t)) :
    IsAnalyticContinuationAlong (fun t z => f t (ψ z)) γ s where
  continuousOn := hγ
  analyticAt t ht := (hf.analyticAt t ht).comp (f := ψ) (hψ t ht)
  locallyEq t ht := by
    filter_upwards [hf.locallyEq t ht, self_mem_nhdsWithin] with u hu hus
    exact (hψ u hus).continuousAt.eventually hu

/-- Evaluating a finite-product continuation at coordinate `i` yields a continuation. -/
theorem eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f : X → ℂ → ∀ i, F i} (hf : IsAnalyticContinuationAlong f γ s) (i : ι) :
    IsAnalyticContinuationAlong (fun t z => f t z i) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := analyticAt_pi_iff.1 (hf.analyticAt t ht) i
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.mono fun _ hz => congrFun hz i

/-- Assembling coordinatewise continuations along `γ` yields a finite-product continuation. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f : X → ℂ → ∀ i, F i} (hγ : ContinuousOn γ s)
    (hf : ∀ i, IsAnalyticContinuationAlong (fun t z => f t z i) γ s) :
    IsAnalyticContinuationAlong f γ s where
  continuousOn := hγ
  analyticAt t ht := analyticAt_pi_iff.2 fun i => (hf i).analyticAt t ht
  locallyEq t ht := (eventually_all.mpr fun i => (hf i).locallyEq t ht).mono fun _ hu =>
    (eventually_all.mpr hu).mono fun _ => funext

/-- Truncating a `Fin n`-indexed continuation along `Fin.castLE h` gives a `Fin m` continuation. -/
theorem castLE {m n : ℕ} (h : m ≤ n) {F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f : X → ℂ → ∀ i, F i} (hf : IsAnalyticContinuationAlong f γ s) :
    IsAnalyticContinuationAlong (fun t z (i : Fin m) => f t z (Fin.castLE h i)) γ s :=
  .pi hf.continuousOn fun i => hf.eval (Fin.castLE h i)

/-! ### Uniqueness -/

/-- Agreement of two continuations along the same path is a locally constant property of the
parameter. This is the local step of the uniqueness theorem. -/
theorem eventually_eventuallyEq_iff (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) {t : X} (ht : t ∈ s) :
    ∀ᶠ u in 𝓝[s] t, ((f u =ᶠ[𝓝 (γ u)] g u) ↔ (f t =ᶠ[𝓝 (γ t)] g t)) := by
  have hball := eventually_eventuallyEq_iff_of_analyticAt (hf.analyticAt t ht) (hg.analyticAt t ht)
  filter_upwards [(hf.continuousOn t ht).eventually hball, hf.locallyEq t ht, hg.locallyEq t ht]
    with u hiff hfu hgu
  exact ⟨fun h => hiff.mp (hfu.symm.trans (h.trans hgu)),
    fun h => hfu.trans ((hiff.mpr h).trans hgu.symm)⟩

/-- **Uniqueness of analytic continuation along a path.** Two analytic continuations along the same
path, over a preconnected parameter set, that carry the same germ at one parameter time carry the
same germ at every parameter time.

Preconnectedness of the parameter set cannot be dropped: over a two-point parameter set the
hypotheses put no relation at all between the germs carried at its two points. -/
theorem eventuallyEq (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) (hs : IsPreconnected s) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) (hab : f a =ᶠ[𝓝 (γ a)] g a) :
    f b =ᶠ[𝓝 (γ b)] g b :=
  -- the germ-agreement predicate is locally constant along `s`, hence constant on it
  (hs.apply_eq_of_eventually_eq (f := fun t => f t =ᶠ[𝓝 (γ t)] g t)
    (fun _ ht => ((hf.eventually_eventuallyEq_iff hg ht).mono fun _ h => propext h)) ha hb) ▸ hab

/-- Two continuations along the same path that carry the same germ at one parameter time take the
same value at every parameter time. -/
theorem eq_of_eventuallyEq (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) (hs : IsPreconnected s) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) (hab : f a =ᶠ[𝓝 (γ a)] g a) :
    f b (γ b) = g b (γ b) :=
  (hf.eventuallyEq hg hs ha hb hab).eq_of_nhds

/-- **A single-valued function is its own continuation.** If a path stays inside an open set on
which `F` is holomorphic, then any continuation along that path which starts at the germ of `F`
carries the germ of `F` throughout. So continuing a holomorphic function inside its domain never
produces a new branch: new branches can only appear once the path leaves the domain. -/
theorem eventuallyEq_of_mapsTo [CompleteSpace E] {U : Set ℂ} {F : ℂ → E}
    (hf : IsAnalyticContinuationAlong f γ s) (hs : IsPreconnected s) (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U)
    (hmem : ∀ t ∈ s, γ t ∈ U) {a b : X} (ha : a ∈ s) (hb : b ∈ s) (hab : f a =ᶠ[𝓝 (γ a)] F) :
    f b =ᶠ[𝓝 (γ b)] F :=
  hf.eventuallyEq (of_differentiableOn hU hF hf.continuousOn hmem) hs ha hb hab

end IsAnalyticContinuationAlong

section Germ

open unitInterval

variable {U : Set ℂ} {z₀ : ℂ} {f₀ g₀ : ℂ → E} {c : I → ℂ}

/-! ### Continuation by local extension -/

/-- **Continuation along a path by local extension, for a condition that varies along the path.**
Let `P t f` be a condition on a function `f` near `c t` which implies that `f` is analytic at `c t`.
Suppose every parameter time has a neighbourhood `V` such that each `f` with `P u f` at some `u ∈ V`
agrees near `c u` with a function satisfying `P` at every time in `V`. Then a function satisfying
`P` at time `0` continues along the path by functions satisfying `P`.

If the condition depends on `t` only through the point `c t`, this is
`TauCeti.exists_isAnalyticContinuationAlong_of_forall_exists_nhds`. -/
theorem exists_isAnalyticContinuationAlong_of_forall_exists_nhds_parameter
    {P : I → (ℂ → E) → Prop} (hP : ∀ t f, P t f → AnalyticAt ℂ f (c t))
    (hext : ∀ t, ∃ V ∈ 𝓝 t, ∀ u ∈ V, ∀ f, P u f → ∃ g, g =ᶠ[𝓝 (c u)] f ∧ ∀ u' ∈ V, P u' g)
    (hc : Continuous c) (hf₀ : P 0 f₀) :
    ∃ F : I → ℂ → E, IsAnalyticContinuationAlong F c Set.univ ∧ F 0 =ᶠ[𝓝 (c 0)] f₀ ∧
      ∀ t, P t (F t) := by
  choose V hV hVext using hext
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, htsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i ↦ isOpen_interior (s := V i))
      (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, mem_interior_iff_mem_nhds.mpr (hV u)⟩)
  -- extend over the initial segments `[0, t k]` one at a time
  have hind : ∀ k, ∃ F : I → ℂ → E, IsAnalyticContinuationAlong F c (Set.Iic (t k)) ∧
      (∀ u ≤ t k, P u (F u)) ∧ F 0 =ᶠ[𝓝 (c 0)] f₀ := by
    intro k
    induction k with
    | zero =>
      have hlocal : ∀ u ≤ t 0, P u f₀ := fun u hu ↦ by
        rwa [le_antisymm (hu.trans_eq ht0) unitInterval.nonneg']
      exact ⟨fun _ ↦ f₀, .const hc.continuousOn fun u hu ↦ hP _ _ (hlocal u hu), hlocal, .rfl⟩
    | succ k ih =>
      obtain ⟨F, hF, hFP, hF0⟩ := ih
      obtain ⟨i, hi⟩ := htsub k
      obtain ⟨g, hgF, hg⟩ := hVext i _ (interior_subset (hi ⟨le_rfl, htmono k.le_succ⟩)) _
        (hFP (t k) le_rfl)
      have hgP : ∀ u ∈ Set.Icc (t k) (t (k + 1)), P u g := fun u hu ↦
        hg _ (interior_subset (hi hu))
      refine ⟨fun u ↦ if u ≤ t k then F u else g, hF.extend_Iic
        (.const hc.continuousOn fun u hu ↦ hP _ _ (hgP u hu)) hgF.symm, fun u hu ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with huk
        · exact hFP u huk
        · exact hgP u ⟨le_of_not_ge huk, hu⟩
      · simpa [unitInterval.nonneg'] using hF0
  obtain ⟨F, hF, hFP, hF0⟩ := hind m
  have hIic : Set.Iic (t m) = Set.univ := by
    rw [hm m le_rfl]
    exact Set.eq_univ_of_forall fun _ ↦ unitInterval.le_one'
  exact ⟨F, hIic ▸ hF, hF0, fun u ↦ hFP u (hIic.ge (Set.mem_univ u))⟩

/-- **Continuation along a path by local extension.** Let `P z f` be a condition on a function `f`
near `z` which implies that `f` is analytic at `z`. Suppose every point of `U` has a neighbourhood
`V` such that each `f` with `P w f` at some `w ∈ V` agrees near `w` with a function satisfying `P`
at every point of `V`. Then a function satisfying `P` at the starting point of a path in `U`
continues along the path by functions satisfying `P`. -/
theorem exists_isAnalyticContinuationAlong_of_forall_exists_nhds {P : ℂ → (ℂ → E) → Prop}
    (hP : ∀ z f, P z f → AnalyticAt ℂ f z)
    (hext : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ f, P w f → ∃ g, g =ᶠ[𝓝 w] f ∧ ∀ w' ∈ V, P w' g)
    (hc : Continuous c) (hcU : ∀ t, c t ∈ U) (hf₀ : P (c 0) f₀) :
    ∃ F : I → ℂ → E, IsAnalyticContinuationAlong F c Set.univ ∧ F 0 =ᶠ[𝓝 (c 0)] f₀ ∧
      ∀ t, P (c t) (F t) := by
  refine exists_isAnalyticContinuationAlong_of_forall_exists_nhds_parameter
    (P := fun t f ↦ P (c t) f) (fun t ↦ hP (c t)) (fun t ↦ ?_) hc hf₀
  obtain ⟨V, hV, hVext⟩ := hext (c t) (hcU t)
  exact ⟨c ⁻¹' V, hc.continuousAt.preimage_mem_nhds hV, fun u hu f hf ↦
    let ⟨g, hgf, hg⟩ := hVext (c u) hu f hf
    ⟨g, hgf, fun u' hu' ↦ hg (c u') hu'⟩⟩

/-! ### Continuation along a path, as a property of the initial germ -/

/-- The germ of `f₀` at `c 0` **continues along the path `c`**: there is an analytic continuation
along `c` whose germ at the initial time is that of `f₀`.

Only the germ of `f₀` at `c 0` enters, so this is a property of that germ rather than of `f₀`
(`TauCeti.continuesAlong_congr`). -/
def ContinuesAlong (f₀ : ℂ → E) (c : I → ℂ) : Prop :=
  ∃ f : I → ℂ → E, IsAnalyticContinuationAlong f c Set.univ ∧ f 0 =ᶠ[𝓝 (c 0)] f₀

/-- **The defining property of `TauCeti.ContinuesAlong`**: a germ continues along `c` exactly when
some analytic continuation along `c` starts at it. This is the introduction and elimination rule
for the predicate, whose body is not exposed. -/
theorem continuesAlong_iff_exists :
    ContinuesAlong f₀ c ↔
      ∃ f : I → ℂ → E, IsAnalyticContinuationAlong f c Set.univ ∧ f 0 =ᶠ[𝓝 (c 0)] f₀ :=
  Iff.rfl

namespace ContinuesAlong

/-- A germ that continues along a path is a germ of an analytic function at the initial point. -/
theorem analyticAt (h : ContinuesAlong f₀ c) : AnalyticAt ℂ f₀ (c 0) := by
  obtain ⟨f, hf, h0⟩ := h
  exact (hf.analyticAt 0 (Set.mem_univ 0)).congr h0

/-- **Continuability along a path depends only on the initial germ.** -/
protected theorem congr (h : ContinuesAlong f₀ c) (hfg : f₀ =ᶠ[𝓝 (c 0)] g₀) :
    ContinuesAlong g₀ c :=
  let ⟨f, hf, h0⟩ := h
  ⟨f, hf, h0.trans hfg⟩

/-- A function analytic at every point of a path continues itself along it: the constant family is
the continuation. -/
theorem of_analyticAt (hc : Continuous c) (hf₀ : ∀ x, AnalyticAt ℂ f₀ (c x)) :
    ContinuesAlong f₀ c :=
  ⟨fun _ => f₀, .const hc.continuousOn fun t _ => hf₀ t, .rfl⟩

/-- A function holomorphic on an open set continues along every path that stays in that set. -/
theorem of_differentiableOn [CompleteSpace E] (hUo : IsOpen U) (hf₀ : DifferentiableOn ℂ f₀ U)
    (hc : Continuous c) (hcU : ∀ x, c x ∈ U) : ContinuesAlong f₀ c :=
  of_analyticAt hc fun x => hf₀.analyticOnNhd hUo _ (hcU x)

/-! #### Closure under the germ-wise operations

Continuing two germs along one path and combining the results is the same as combining first and
continuing after: the operations act on the carried germs time by time
(`TauCeti.IsAnalyticContinuationAlong.add` and its companions), so a continuation of the combination
is obtained from continuations of the parts, with no new choices to make. -/

/-- The sum of two germs that continue along a path continues along it. -/
protected theorem add (h : ContinuesAlong f₀ c) (h' : ContinuesAlong g₀ c) :
    ContinuesAlong (f₀ + g₀) c :=
  let ⟨f, hf, hf0⟩ := h
  let ⟨g, hg, hg0⟩ := h'
  ⟨f + g, hf.add hg, hf0.add hg0⟩

/-- The negation of a germ that continues along a path continues along it. -/
protected theorem neg (h : ContinuesAlong f₀ c) : ContinuesAlong (-f₀) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨-f, hf.neg, hf0.neg⟩

/-- The difference of two germs that continue along a path continues along it. -/
protected theorem sub (h : ContinuesAlong f₀ c) (h' : ContinuesAlong g₀ c) :
    ContinuesAlong (f₀ - g₀) c := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- The derivative of a germ that continues along a path continues along it. -/
protected theorem deriv [CompleteSpace E] (h : ContinuesAlong f₀ c) :
    ContinuesAlong (_root_.deriv f₀) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t => _root_.deriv (f t), hf.deriv, hf0.deriv⟩

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {f₀ g₀ : ℂ → A}

/-- The product of two germs that continue along a path continues along it. -/
protected theorem mul (h : ContinuesAlong f₀ c) (h' : ContinuesAlong g₀ c) :
    ContinuesAlong (f₀ * g₀) c :=
  let ⟨f, hf, hf0⟩ := h
  let ⟨g, hg, hg0⟩ := h'
  ⟨f * g, hf.mul hg, hf0.mul hg0⟩

/-- A power of a germ that continues along a path continues along it. -/
protected theorem pow (h : ContinuesAlong f₀ c) (n : ℕ) : ContinuesAlong (f₀ ^ n) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨f ^ n, hf.pow n, hf0.pow_const n⟩

end Algebra

/-- Post-composing a continuable germ with an entire map `Φ` preserves `ContinuesAlong`. -/
theorem analyticOnNhd_univ_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : ContinuesAlong f₀ c) {Φ : E → F} (hΦ : AnalyticOnNhd ℂ Φ Set.univ) :
    ContinuesAlong (Φ ∘ f₀) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t z => Φ (f t z), hf.analyticAt_comp fun _ _ => hΦ _ (Set.mem_univ _), hf0.fun_comp Φ⟩

/-- Pulling back a continuable germ along an argument map analytic at the path points preserves
`ContinuesAlong`. -/
theorem comp_analyticAt {ψ : ℂ → ℂ} (h : ContinuesAlong f₀ (ψ ∘ c)) (hc : Continuous c)
    (hψ : ∀ x, AnalyticAt ℂ ψ (c x)) : ContinuesAlong (f₀ ∘ ψ) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t z => f t (ψ z), hf.comp_analyticAt hc.continuousOn fun t _ => hψ t,
    (hψ 0).continuousAt.eventually hf0⟩

/-- Evaluating a finite-product-valued germ at coordinate `i` preserves continuability along `c`. -/
theorem eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (h : ContinuesAlong f₀ c) (i : ι) : ContinuesAlong (fun z => f₀ z i) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t z => f t z i, hf.eval i, hf0.mono fun _ hz => congrFun hz i⟩

/-- Assembling coordinatewise continuable germs along continuous `c` gives `ContinuesAlong`. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (hc : Continuous c) (h : ∀ i, ContinuesAlong (fun z => f₀ z i) c) :
    ContinuesAlong f₀ c := by
  choose f hf hf0 using h
  exact ⟨fun t z i => f i t z, .pi hc.continuousOn hf,
    (eventually_all.mpr hf0).mono fun _ hz => funext hz⟩

/-- Truncating a `Fin n`-indexed continuable germ along `Fin.castLE h` preserves
`ContinuesAlong`. -/
theorem castLE {m n : ℕ} (h : m ≤ n) {F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (hf₀ : ContinuesAlong f₀ c) :
    ContinuesAlong (fun z (i : Fin m) => f₀ z (Fin.castLE h i)) c :=
  let ⟨f, hf, hf0⟩ := hf₀
  ⟨fun t z i => f t z (Fin.castLE h i), hf.castLE h,
    hf0.mono fun _ hz => funext fun i => congrFun hz (Fin.castLE h i)⟩

end ContinuesAlong

/-- Continuability along a path is a property of the germ of `f₀` at the initial point. -/
theorem continuesAlong_congr (h : f₀ =ᶠ[𝓝 (c 0)] g₀) : ContinuesAlong f₀ c ↔ ContinuesAlong g₀ c :=
  ⟨fun hf => hf.congr h, fun hg => hg.congr h.symm⟩

/-! ### Continuation inside a domain -/

/-- The germ of `f₀` at `z₀` **continues inside `U`**: it continues along every path that starts
at `z₀` and stays in `U`.

This is the hypothesis of the monodromy theorem. It is a condition on the germ
(`TauCeti.continuesInside_congr`) and on the domain jointly: the germ of `Complex.log` at `1`
continues inside `ℂ \ {0}`, and continues inside the slit plane, but is single-valued only on the
latter. -/
def ContinuesInside (f₀ : ℂ → E) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ c : I → ℂ, Continuous c → (∀ x, c x ∈ U) → c 0 = z₀ → ContinuesAlong f₀ c

namespace ContinuesInside

/-- **Elimination for `TauCeti.ContinuesInside`**: a germ that continues inside `U` continues
along each individual path that starts at `z₀` and stays in `U`. -/
theorem continuesAlong (H : ContinuesInside f₀ U z₀) (hc : Continuous c) (hcU : ∀ x, c x ∈ U)
    (hc0 : c 0 = z₀) : ContinuesAlong f₀ c :=
  H c hc hcU hc0

/-- **Introduction for `TauCeti.ContinuesInside`**: a germ that continues along every path
starting at `z₀` and staying in `U` continues inside `U`. -/
theorem of_forall
    (h : ∀ c : I → ℂ, Continuous c → (∀ x, c x ∈ U) → c 0 = z₀ → ContinuesAlong f₀ c) :
    ContinuesInside f₀ U z₀ :=
  h

/-- A germ that continues inside `U` is analytic at the base point, as witnessed by the constant
path. -/
theorem analyticAt (H : ContinuesInside f₀ U z₀) (hz₀ : z₀ ∈ U) : AnalyticAt ℂ f₀ z₀ :=
  (H.continuesAlong (c := fun _ => z₀) continuous_const (fun _ => hz₀) rfl).analyticAt

/-- **Continuability inside a domain depends only on the germ at the base point.** -/
protected theorem congr (H : ContinuesInside f₀ U z₀) (hfg : f₀ =ᶠ[𝓝 z₀] g₀) :
    ContinuesInside g₀ U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).congr (hc0 ▸ hfg)

/-- A function holomorphic on an open set continues inside that set from each of its points. -/
theorem of_differentiableOn [CompleteSpace E] (hUo : IsOpen U) (hf₀ : DifferentiableOn ℂ f₀ U) :
    ContinuesInside f₀ U z₀ :=
  of_forall fun _ hc hcU _ => .of_differentiableOn hUo hf₀ hc hcU

/-- **Continuation inside a domain by local extension.** Let `P z f` be a condition on a function
`f` near `z` which implies that `f` is analytic at `z`. If every point of `U` has a neighbourhood
`V` such that each `f` with `P w f` at some `w ∈ V` agrees near `w` with a function satisfying `P`
at every point of `V`, then every germ satisfying `P` continues inside `U`. -/
theorem of_forall_exists_nhds {P : ℂ → (ℂ → E) → Prop} (hP : ∀ z f, P z f → AnalyticAt ℂ f z)
    (hext : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ f, P w f → ∃ g, g =ᶠ[𝓝 w] f ∧ ∀ w' ∈ V, P w' g)
    (hf₀ : P z₀ f₀) : ContinuesInside f₀ U z₀ :=
  of_forall fun c hc hcU hc0 ↦ by
    obtain ⟨F, hF, hF0, -⟩ :=
      exists_isAnalyticContinuationAlong_of_forall_exists_nhds hP hext hc hcU (hc0 ▸ hf₀)
    exact continuesAlong_iff_exists.mpr ⟨F, hF, hF0⟩

/-! #### Closure under the germ-wise operations

Continuability inside `U` is continuability along each path of `U` at once, so it inherits the
closure properties of `TauCeti.ContinuesAlong` path by path. Read through the monodromy theorem for
a simply connected domain (`Conformal/GlobalBranch.lean`), these are the statements that a germ
assembled from germs extending to `U` extends to `U` itself. -/

/-- The sum of two germs that continue inside a domain continues inside it. -/
protected theorem add (H : ContinuesInside f₀ U z₀) (H' : ContinuesInside g₀ U z₀) :
    ContinuesInside (f₀ + g₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).add (H'.continuesAlong hc hcU hc0)

/-- The negation of a germ that continues inside a domain continues inside it. -/
protected theorem neg (H : ContinuesInside f₀ U z₀) : ContinuesInside (-f₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).neg

/-- The difference of two germs that continue inside a domain continues inside it. -/
protected theorem sub (H : ContinuesInside f₀ U z₀) (H' : ContinuesInside g₀ U z₀) :
    ContinuesInside (f₀ - g₀) U z₀ := by
  simpa only [sub_eq_add_neg] using H.add H'.neg

/-- **The derivative of a germ that continues inside a domain continues inside it.** If `U` is open
and simply connected and contains `z₀`, the derivative therefore has a branch of its own on `U`
(`TauCeti.ContinuesInside.exists_analyticOnNhd`). -/
protected theorem deriv [CompleteSpace E] (H : ContinuesInside f₀ U z₀) :
    ContinuesInside (_root_.deriv f₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).deriv

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {f₀ g₀ : ℂ → A}

/-- The product of two germs that continue inside a domain continues inside it. -/
protected theorem mul (H : ContinuesInside f₀ U z₀) (H' : ContinuesInside g₀ U z₀) :
    ContinuesInside (f₀ * g₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).mul (H'.continuesAlong hc hcU hc0)

/-- A power of a germ that continues inside a domain continues inside it. -/
protected theorem pow (H : ContinuesInside f₀ U z₀) (n : ℕ) : ContinuesInside (f₀ ^ n) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).pow n

end Algebra

/-- Post-composing a germ continuing in `U` with an entire map `Φ` preserves `ContinuesInside`. -/
theorem analyticOnNhd_univ_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (H : ContinuesInside f₀ U z₀) {Φ : E → F} (hΦ : AnalyticOnNhd ℂ Φ Set.univ) :
    ContinuesInside (Φ ∘ f₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).analyticOnNhd_univ_comp hΦ

/-- Pulling back a germ continuing in `V` along a map `ψ : ℂ → ℂ` analytic on `U` and mapping `U`
into `V` preserves `ContinuesInside`. -/
theorem comp_analyticOnNhd {V : Set ℂ} {ψ : ℂ → ℂ} (H : ContinuesInside f₀ V (ψ z₀))
    (hψ : AnalyticOnNhd ℂ ψ U) (hmaps : Set.MapsTo ψ U V) :
    ContinuesInside (f₀ ∘ ψ) U z₀ :=
  of_forall fun _ hc hcU hc0 =>
    (H.continuesAlong (hψ.continuousOn.comp_continuous hc hcU) (fun x => hmaps (hcU x))
      (hc0 ▸ rfl)).comp_analyticAt hc fun x => hψ _ (hcU x)

/-- Evaluating a finite-product-valued germ at coordinate `i` preserves `ContinuesInside`. -/
theorem eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (H : ContinuesInside f₀ U z₀) (i : ι) :
    ContinuesInside (fun z => f₀ z i) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).eval i

/-- Assembling coordinatewise continuable germs inside `U` gives `ContinuesInside`. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (H : ∀ i, ContinuesInside (fun z => f₀ z i) U z₀) :
    ContinuesInside f₀ U z₀ :=
  of_forall fun _ hc hcU hc0 => .pi hc fun i => (H i).continuesAlong hc hcU hc0

/-- Truncating a `Fin n`-indexed continuable germ along `Fin.castLE h` preserves
`ContinuesInside`. -/
theorem castLE {m n : ℕ} (h : m ≤ n) {F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (H : ContinuesInside f₀ U z₀) :
    ContinuesInside (fun z (i : Fin m) => f₀ z (Fin.castLE h i)) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).castLE h

end ContinuesInside

/-- Continuability inside `U` is a property of the germ of `f₀` at the base point. -/
theorem continuesInside_congr (h : f₀ =ᶠ[𝓝 z₀] g₀) :
    ContinuesInside f₀ U z₀ ↔ ContinuesInside g₀ U z₀ :=
  ⟨fun hf => hf.congr h, fun hg => hg.congr h.symm⟩

end Germ

end TauCeti
