/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import TauCeti.Geometry.Manifold.Morse.Stable.Closure
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Morse.Stable.Disc

/-!
# Morse cocycles of degree zero on a connected manifold

Let `f` be a Morse function on a compact connected boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `𝔬` orientation data for the integral Morse complex. This file
shows that the integral Morse cohomology of degree zero is spanned by the augmentation, in every
dimension: a linear form `η` of degree zero on the Morse chains with coefficients in a commutative
ring `R`, with `η ∘ ∂ = 0`, is the multiple `(ε(q₀) η(q₀)) • ε` of the augmentation `ε`, for every
critical point `q₀` of index `0`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eq_smul_signedMorseAugmentation`). This is the
Morse-theoretic form of `H⁰(M; R) = R` for connected `M`.

**The ends of a critical point of index one.** The two trajectories leaving a critical point `p`
of index `1` end at critical points `b₀` and `b₁` of index `0`, and the boundary of `p`, weighted
by the augmentation signs, is `±(b₀ - b₁)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_augmentationSign_mul_signedMorseBoundaryCoeff_eq`).
So a cocycle `η` has `ε(b₀) η(b₀) = ε(b₁) η(b₁)`.

**The minima are joined through the critical points of index one.** It remains to show that a
predicate `P` on the critical points of index `0` that holds at both ends of every critical point of
index `1` or at neither holds at all of them or at none. Write `a ⇝* q` when a chain of trajectories
runs from `a` to `q`, and call `a` *uniform* when `P` holds at all the critical points of index `0`
below `a` or at none of them. Every critical point has a critical point of index `0` below it.

* **A connected set flowing to uniform points.** Let `T` be a preconnected set whose points all
  flow to uniform critical points. The closure of a stable manifold `W^s(d)` lies in the stable
  manifolds of the critical points above `d`
  (`TauCeti.IsAdaptedPseudoGradient.closure_stableSet_subset`). So the union of the closures of the
  stable manifolds of the critical points all of whose minima below satisfy `P`, and the union of
  those of the critical points none of whose minima below do, are two closed sets covering `T`
  whose intersection does not meet `T`. Hence `T` lies in one of them: all the points of `T` flow
  to critical points of the same kind.
* **Every critical point is uniform**, by induction on its index `k`. For `k = 0` the only minimum
  below `a` is `a`; for `k = 1` the minima below `a` are the two ends of `a`. For `k ≥ 2` the set
  `W^u(a) \ {a}` is connected, being the image of a punctured disc of dimension `k`
  (`TauCeti.IsAdaptedPseudoGradient.isPreconnected_unstableSet_diff_singleton`), and its points
  flow to critical points of smaller index, uniform by induction. Every minimum below `a` lies
  below one of them, so `a` is uniform.
* **Globally.** Every point of the connected space `M` flows to a uniform critical point, and each
  minimum flows to itself, so `P` holds at all minima or at none.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isPreconnected_unstableSet_diff_singleton`: the unstable manifold of a critical point of index
  at least `2`, with the critical point removed, is preconnected.
* `IsMorseSmale.eq_smul_signedMorseAugmentation`: on a compact connected manifold, a linear form of
  degree zero vanishing on boundaries is a multiple of the augmentation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex in degree zero).
-/

public section

open Function Module Set Filter Topology Relation
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### The unstable manifold minus its critical point -/

/-- The unstable manifold of a critical point `a` of index `k` is the image of a continuous
injective map from `ℝᵏ`, sending `0` to `a`: a smooth embedding of the open unit disc, composed with
the radial homeomorphism of `ℝᵏ` onto that disc. -/
private theorem exists_continuous_injective_range_eq_unstableSet (hf : IsMorse 𝓘(ℝ, E) f) {a : M}
    (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) :
    ∃ g : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f a)) → M,
      Continuous g ∧ Injective g ∧ range g = hX.flow.unstableSet a ∧ g 0 = a := by
  obtain ⟨ι, hι, hrange, hι0⟩ := hX.exists_isSmoothEmbedding_unitBall_unstableSet hf ha
  -- The radial homeomorphism onto the open unit disc, as a map into the domain of `ι`.
  let r : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f a)) →
      unitBallOpens (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f a))) := fun x ↦
    ⟨Homeomorph.unitBall x, mem_unitBallOpens_iff_mem_ball.2 (Homeomorph.unitBall x).property⟩
  have hr : Surjective r := fun z ↦
    ⟨Homeomorph.unitBall.symm ⟨z, mem_unitBallOpens_iff_mem_ball.1 z.property⟩, by simp [r]⟩
  refine ⟨ι ∘ r, hι.isEmbedding.continuous.comp ?_, hι.isEmbedding.injective.comp fun x y hxy ↦ ?_,
    by rw [range_comp, hr.range_eq, image_univ, hrange], ?_⟩
  · exact (continuous_subtypeVal.comp Homeomorph.unitBall.continuous).subtype_mk _
  · have hval := congrArg Subtype.val hxy
    exact Homeomorph.unitBall.injective (Subtype.ext hval)
  · exact (congrArg ι (Subtype.ext Homeomorph.coe_unitBall_apply_zero)).trans hι0

/-- **The unstable manifold of a critical point of positive index is not a point.** -/
private theorem exists_mem_unstableSet_ne (hf : IsMorse 𝓘(ℝ, E) f) {a : M}
    (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) (hk : manifoldMorseIndex 𝓘(ℝ, E) f a ≠ 0) :
    ∃ y ∈ hX.flow.unstableSet a, y ≠ a := by
  obtain ⟨g, -, hinj, hrange, hg0⟩ := hX.exists_continuous_injective_range_eq_unstableSet hf ha
  refine ⟨g (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1), hrange ▸ mem_range_self _,
    fun he ↦ ?_⟩
  have := congrArg (· ⟨0, Nat.pos_of_ne_zero hk⟩) (hinj (he.trans hg0.symm))
  simp at this

/-- **The punctured unstable manifold is connected.** For a critical point `a` of a Morse function
whose index is not `1`, the unstable manifold `W^u(a)` with `a` removed is preconnected: it is empty
in index `0`, and otherwise the image of a punctured disc of dimension at least `2`. In index `1`
it consists of two trajectories. -/
theorem isPreconnected_unstableSet_diff_singleton (hf : IsMorse 𝓘(ℝ, E) f) {a : M}
    (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) (hk : manifoldMorseIndex 𝓘(ℝ, E) f a ≠ 1) :
    IsPreconnected (hX.flow.unstableSet a \ {a}) := by
  by_cases hk0 : manifoldMorseIndex 𝓘(ℝ, E) f a = 0
  · rw [hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf ha hk0, sdiff_self]
    exact isPreconnected_empty
  obtain ⟨g, hg, hinj, hrange, hg0⟩ := hX.exists_continuous_injective_range_eq_unstableSet hf ha
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f a))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < manifoldMorseIndex 𝓘(ℝ, E) f a)
  have hdiff : hX.flow.unstableSet a \ {a} = g '' {0}ᶜ := by
    rw [compl_eq_univ_sdiff, image_sdiff hinj, image_univ, image_singleton, hg0, hrange]
  rw [hdiff]
  exact (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected.image g
    hg.continuousOn

/-! ### Uniform critical points -/

/-- The critical points of index `0` reached from `a` by a chain of trajectories. -/
private def indexZeroBelow (a : M) : Set (criticalPoints 𝓘(ℝ, E) f) :=
  {q | manifoldMorseIndex 𝓘(ℝ, E) f q = 0 ∧ ReflTransGen hX.FlowsTo a q}

/-- A point is **uniform** for a predicate `P` on critical points when `P` holds at all the
critical points of index `0` below it or at none of them. -/
private def IsUniformBelow (P : criticalPoints 𝓘(ℝ, E) f → Prop) (a : M) : Prop :=
  ∀ q ∈ hX.indexZeroBelow a, ∀ q' ∈ hX.indexZeroBelow a, P q → P q'

/-- Two limits of the same forward orbit agree. -/
private theorem eq_of_mem_stableSet {y c c' : M} (hc : y ∈ hX.flow.stableSet c)
    (hc' : y ∈ hX.flow.stableSet c') : c = c' :=
  tendsto_nhds_unique (Flow.mem_stableSet.1 hc) (Flow.mem_stableSet.1 hc')

/-- A chain of trajectories from `a` to a different point `b` starts with a trajectory from `a`
to a point `c ≠ a`. -/
private theorem exists_flowsTo_ne_of_reflTransGen {a b : M} (hab : ReflTransGen hX.FlowsTo a b)
    (hne : a ≠ b) : ∃ c, c ≠ a ∧ hX.FlowsTo a c ∧ ReflTransGen hX.FlowsTo c b := by
  induction hab using ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a c hac hcb ih =>
    by_cases hca : c = a
    · subst hca
      exact ih hne
    · exact ⟨c, hca, hac, hcb⟩

/-- Each critical point `r ≠ a` of index `0` below a critical point `a` lies below the limit of a
point of `W^u(a) \ {a}`. -/
private theorem exists_mem_unstableSet_diff_singleton {a : M} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0)
    {r : criticalPoints 𝓘(ℝ, E) f} (hr : r ∈ hX.indexZeroBelow a) (hra : a ≠ r) :
    ∃ y ∈ hX.flow.unstableSet a \ {a}, ∃ c, y ∈ hX.flow.stableSet c ∧ r ∈ hX.indexZeroBelow c := by
  obtain ⟨c, hca, hac, hcr⟩ := hX.exists_flowsTo_ne_of_reflTransGen hr.2 hra
  obtain ⟨y, hya, hyc⟩ := flowsTo_iff.1 hac
  refine ⟨y, ⟨hya, fun hy ↦ hca ?_⟩, c, hyc, hr.1, hcr⟩
  subst hy
  exact hX.eq_of_mem_stableSet hyc (hX.mem_unstableSet_inter_stableSet_self ha).2

namespace IsMorseSmale

variable {hX} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
include h hf

/-- **Every critical point has a minimum below it**: a chain of trajectories runs from it to a
critical point of index `0`. -/
private theorem indexZeroBelow_nonempty {a : M} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) :
    (hX.indexZeroBelow a).Nonempty := by
  induction hk : manifoldMorseIndex 𝓘(ℝ, E) f a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    by_cases hk0 : k = 0
    · exact ⟨⟨a, mem_criticalPoints_iff_mfderiv_eq_zero.2 ha⟩, hk.trans hk0, .refl⟩
    -- Otherwise a point of `W^u(a) \ {a}` flows to a critical point `c` of smaller index.
    obtain ⟨y, hya, hy⟩ := hX.exists_mem_unstableSet_ne hf ha (hk ▸ hk0)
    obtain ⟨c, hc, hlim⟩ := hX.exists_tendsto_atTop y
    have hyc : y ∈ hX.flow.stableSet c := Flow.mem_stableSet.2 hlim
    have hca : c ≠ a := by
      rintro rfl
      exact hy (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hya, hyc⟩)
    have hac : ReflTransGen hX.FlowsTo a c := .single (flowsTo_iff.2 ⟨y, hya, hyc⟩)
    obtain ⟨q, hq, hcq⟩ := ih _ (hk ▸ h.manifoldMorseIndex_lt_of_reflTransGen hf hac hca) hc rfl
    exact ⟨q, hq, hac.trans hcq⟩

/-- **A connected set flowing to uniform critical points.** If every point of a preconnected set
`T` flows to a uniform critical point, then the critical points of index `0` below the limits of
any two points of `T` satisfy `P` together or not at all. -/
private theorem imp_of_isPreconnected {P : criticalPoints 𝓘(ℝ, E) f → Prop} {T : Set M}
    (hT : IsPreconnected T)
    (hU : ∀ y ∈ T, ∀ c, y ∈ hX.flow.stableSet c → hX.IsUniformBelow P c)
    {y y' c c' : M} (hy : y ∈ T) (hy' : y' ∈ T) (hc : y ∈ hX.flow.stableSet c)
    (hc' : y' ∈ hX.flow.stableSet c') {q q' : criticalPoints 𝓘(ℝ, E) f}
    (hq : q ∈ hX.indexZeroBelow c) (hq' : q' ∈ hX.indexZeroBelow c') (hP : P q) : P q' := by
  -- The closures of the stable manifolds of the critical points all of whose minima below satisfy
  -- `P`, and of those none of whose minima below satisfy it.
  set u := ⋃ d ∈ {d ∈ criticalPoints 𝓘(ℝ, E) f | ∀ r ∈ hX.indexZeroBelow d, P r},
    closure (hX.flow.stableSet d)
  set v := ⋃ d ∈ {d ∈ criticalPoints 𝓘(ℝ, E) f | ∀ r ∈ hX.indexZeroBelow d, ¬P r},
    closure (hX.flow.stableSet d)
  have hu : IsClosed u :=
    (hf.finite_criticalPoints.subset (sep_subset _ _)).isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hv : IsClosed v :=
    (hf.finite_criticalPoints.subset (sep_subset _ _)).isClosed_biUnion fun _ _ ↦ isClosed_closure
  -- A point flowing to `c` that lies in the closure of `W^s(d)` has `c ⇝* d`, so the minima below
  -- `d` lie below `c`.
  have hbelow {z c d : M} (hz : z ∈ hX.flow.stableSet c) (hzd : z ∈ closure (hX.flow.stableSet d)) :
      hX.indexZeroBelow d ⊆ hX.indexZeroBelow c := by
    obtain ⟨e, hed, hze⟩ := mem_iUnion₂.1 (hX.closure_stableSet_subset hf d hzd)
    obtain rfl := hX.eq_of_mem_stableSet hze hz
    exact fun r hr ↦ ⟨hr.1, hed.trans hr.2⟩
  -- Every point of `T` lies in `u` or in `v`.
  have hmem {z c : M} (hz : z ∈ hX.flow.stableSet c) :
      (∀ r ∈ hX.indexZeroBelow c, P r) → z ∈ u := fun hall ↦
    mem_biUnion ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_stableSet hz),
      hall⟩ (subset_closure hz)
  have hmem' {z c : M} (hz : z ∈ hX.flow.stableSet c) :
      (∀ r ∈ hX.indexZeroBelow c, ¬P r) → z ∈ v := fun hall ↦
    mem_biUnion ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_stableSet hz),
      hall⟩ (subset_closure hz)
  have hcover : T ⊆ u ∪ v := fun z hzT ↦ by
    obtain ⟨e, he, hlim⟩ := hX.exists_tendsto_atTop z
    have hze : z ∈ hX.flow.stableSet e := Flow.mem_stableSet.2 hlim
    obtain ⟨r₀, hr₀⟩ := h.indexZeroBelow_nonempty hf he
    by_cases hP₀ : P r₀
    · exact .inl (hmem hze fun r hr ↦ hU z hzT e hze r₀ hr₀ r hr hP₀)
    · exact .inr (hmem' hze fun r hr hPr ↦ hP₀ (hU z hzT e hze r hr r₀ hr₀ hPr))
  by_contra hP'
  obtain ⟨z, hzT, hzu, hzv⟩ := isPreconnected_closed_iff.1 hT u v hu hv hcover
    ⟨y, hy, hmem hc fun r hr ↦ hU y hy c hc q hq r hr hP⟩
    ⟨y', hy', hmem' hc' fun r hr hPr ↦ hP' (hU y' hy' c' hc' r hr q' hq' hPr)⟩
  -- A point of `T` in both `u` and `v` flows to a critical point that is not uniform.
  obtain ⟨d, ⟨hd, hdP⟩, hzd⟩ := mem_iUnion₂.1 hzu
  obtain ⟨d', ⟨hd', hdP'⟩, hzd'⟩ := mem_iUnion₂.1 hzv
  obtain ⟨e, -, hlim⟩ := hX.exists_tendsto_atTop z
  have hze : z ∈ hX.flow.stableSet e := Flow.mem_stableSet.2 hlim
  obtain ⟨r, hr⟩ := h.indexZeroBelow_nonempty hf (mem_criticalPoints_iff_mfderiv_eq_zero.1 hd)
  obtain ⟨r', hr'⟩ := h.indexZeroBelow_nonempty hf (mem_criticalPoints_iff_mfderiv_eq_zero.1 hd')
  exact hdP' r' hr' (hU z hzT e hze r (hbelow hze hzd hr) r' (hbelow hze hzd' hr') (hdP r hr))

/-- **Critical points of index `0` and `1` are uniform**, if `P` holds at both ends of every
critical point of index `1` or at neither: the only minimum below a minimum is itself, and the
minima below a critical point of index `1` are the ends of its two trajectories. -/
private theorem isUniformBelow_of_manifoldMorseIndex_lt_two {P : criticalPoints 𝓘(ℝ, E) f → Prop}
    (hP : ∀ p q q' : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p = 1 →
      manifoldMorseIndex 𝓘(ℝ, E) f q = 0 → manifoldMorseIndex 𝓘(ℝ, E) f q' = 0 →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q : M)).Nonempty →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q' : M)).Nonempty → P q → P q')
    {a : M} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) (hk : manifoldMorseIndex 𝓘(ℝ, E) f a < 2) :
    hX.IsUniformBelow P a := by
  rintro q hq q' hq' hPq
  by_cases hk0 : manifoldMorseIndex 𝓘(ℝ, E) f a = 0
  · -- The only minimum below a critical point of index `0` is itself.
    have hself {r : criticalPoints 𝓘(ℝ, E) f} (hr : r ∈ hX.indexZeroBelow a) : (r : M) = a :=
      by_contra fun hra ↦ by
        have := h.manifoldMorseIndex_lt_of_reflTransGen hf hr.2 hra
        omega
    rwa [← Subtype.ext ((hself hq).trans (hself hq').symm)]
  -- The minima below a critical point of index `1` are reached by single trajectories.
  have hend {r : criticalPoints 𝓘(ℝ, E) f} (hr : r ∈ hX.indexZeroBelow a) :
      (hX.flow.unstableSet a ∩ hX.flow.stableSet (r : M)).Nonempty := by
    have hra : a ≠ r := fun he ↦ hk0 (he ▸ hr.1)
    obtain ⟨c, hca, hac, hcr⟩ := hX.exists_flowsTo_ne_of_reflTransGen hr.2 hra
    have hcind := h.manifoldMorseIndex_lt_of_reflTransGen hf (.single hac) hca
    have hcr' : c = r := by_contra fun hcr' ↦ by
      have hrc := h.manifoldMorseIndex_lt_of_reflTransGen hf hcr (Ne.symm hcr')
      have hr0 := hr.1
      omega
    exact flowsTo_iff.1 (hcr' ▸ hac)
  have hk1 : manifoldMorseIndex 𝓘(ℝ, E) f a = 1 := by omega
  exact hP ⟨a, mem_criticalPoints_iff_mfderiv_eq_zero.2 ha⟩ q q' hk1 hq.1 hq'.1 (hend hq) (hend hq')
    hPq

/-- **Every critical point is uniform**, if `P` holds at both ends of every critical point of index
`1` or at neither. -/
private theorem isUniformBelow {P : criticalPoints 𝓘(ℝ, E) f → Prop}
    (hP : ∀ p q q' : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p = 1 →
      manifoldMorseIndex 𝓘(ℝ, E) f q = 0 → manifoldMorseIndex 𝓘(ℝ, E) f q' = 0 →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q : M)).Nonempty →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q' : M)).Nonempty → P q → P q')
    {a : M} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) : hX.IsUniformBelow P a := by
  induction hk : manifoldMorseIndex 𝓘(ℝ, E) f a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · exact h.isUniformBelow_of_manifoldMorseIndex_lt_two hf hP ha (hk ▸ hk2)
    -- For index at least `2`, `W^u(a) \ {a}` is connected and flows to uniform points.
    have hU : ∀ y ∈ hX.flow.unstableSet a \ {a}, ∀ c, y ∈ hX.flow.stableSet c →
        hX.IsUniformBelow P c := fun y hy c hyc ↦ by
      have hca : c ≠ a := by
        rintro rfl
        exact hy.2 (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hy.1, hyc⟩)
      exact ih _ (hk ▸ h.manifoldMorseIndex_lt_of_reflTransGen hf
        (.single (flowsTo_iff.2 ⟨y, hy.1, hyc⟩)) hca)
        (hX.mfderiv_eq_zero_of_mem_stableSet hyc) rfl
    -- Each minimum below `a` lies below the limit of a point of `W^u(a) \ {a}`.
    rintro q hq q' hq' hPq
    have hne {r : criticalPoints 𝓘(ℝ, E) f} (hr : r ∈ hX.indexZeroBelow a) : a ≠ r :=
      fun he ↦ by have := hr.1; rw [← he] at this; omega
    obtain ⟨y, hy, c, hyc, hqc⟩ := hX.exists_mem_unstableSet_diff_singleton ha hq (hne hq)
    obtain ⟨y', hy', c', hyc', hqc'⟩ := hX.exists_mem_unstableSet_diff_singleton ha hq' (hne hq')
    exact h.imp_of_isPreconnected hf
      (hX.isPreconnected_unstableSet_diff_singleton hf ha (by omega)) hU hy hy' hyc hyc' hqc hqc'
      hPq

omit h in
/-- **A degree-zero cocycle is balanced at the two ends of a boundary.** Let `η` be a linear form on
the Morse chains with coefficients in a commutative ring `R`, with `η ∘ ∂ = 0`. If the boundary
coefficients of a critical point `p` of index `1`, weighted by the augmentation signs `ε`, are
`s (δ_{b 0} - δ_{b 1})` with `s = ±1`, then `ε(b 0) η(b 0) = ε(b 1) η(b 1)`. -/
private theorem augmentationSign_mul_eq_of_augmentationSign_mul_signedMorseBoundaryCoeff_eq
    (𝔬 : MorseOrientation f X) {R : Type*} [CommRing R]
    {η : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hη₀ : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) {p : criticalPoints 𝓘(ℝ, E) f}
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) {b : Fin 2 → criticalPoints 𝓘(ℝ, E) f} {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hcoeff : ∀ q, 𝔬.augmentationSign q * hX.signedMorseBoundaryCoeff 𝔬 p q =
      s * (Finsupp.single (b 0) 1 q - Finsupp.single (b 1) 1 q)) :
    (𝔬.augmentationSign (b 0) : R) * η (Finsupp.single (b 0) 1) =
      𝔬.augmentationSign (b 1) * η (Finsupp.single (b 1) 1) := by
  classical
  have := hf.finite_criticalPoints.fintype
  by_cases h01 : b 0 = b 1
  · rw [h01]
  have h10 : b 1 ≠ b 0 := Ne.symm h01
  -- As `ε(r)² = 1` at index `0` and `ε(r) = 0 = ∂(p)_r` elsewhere, `∂(p)_r = ε(r) (ε(r) ∂(p)_r)`.
  have hc (r : criticalPoints 𝓘(ℝ, E) f) : hX.signedMorseBoundaryCoeff 𝔬 p r =
      𝔬.augmentationSign r * (s * (Finsupp.single (b 0) 1 r - Finsupp.single (b 1) 1 r)) := by
    rw [← hcoeff r]
    by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0
    · rcases 𝔬.augmentationSign_eq_one_or_eq_neg_one hr with h1 | h1 <;> simp [h1]
    · rw [𝔬.augmentationSign_of_morseIndex_ne_zero hr, zero_mul,
        signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by omega)]
  -- The value of `η` on the component of `∂p` at `r`.
  have hterm (r : criticalPoints 𝓘(ℝ, E) f) :
      η (Finsupp.single r (hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p 1) r)) =
        s * (Finsupp.single (b 0) ((𝔬.augmentationSign (b 0) : R) *
          η (Finsupp.single (b 0) 1)) r - Finsupp.single (b 1) ((𝔬.augmentationSign (b 1) : R) *
            η (Finsupp.single (b 1) 1)) r) := by
    rw [signedMorseBoundary_single_apply, one_mul, ← Finsupp.smul_single_one, map_smul,
      smul_eq_mul, hc r]
    by_cases h0 : r = b 0
    · subst h0
      simp [h01]
      ring
    by_cases h1 : r = b 1
    · subst h1
      simp [h10]
      ring
    · simp [h0, h1]
  -- So `η(∂p) = s (ε(b 0) η(b 0) - ε(b 1) η(b 1))`, which vanishes.
  have h0 := LinearMap.congr_fun hη₀ (Finsupp.single p 1)
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← Finsupp.univ_sum_single
    (hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p 1)), map_sum,
    Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finsupp.univ_sum_single_apply, Finsupp.univ_sum_single_apply] at h0
  rcases hs with rfl | rfl
  · simpa [sub_eq_zero] using h0
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_eq_zero, sub_eq_zero] at h0
    exact h0

/-- **A degree-zero cocycle is balanced at the two ends of a critical point of index one.** Let `η`
be a linear form on the Morse chains with coefficients in a commutative ring `R`, with `η ∘ ∂ = 0`.
If `p` is a critical point of index `1` and `q`, `q'` are critical points of index `0` reached by
trajectories leaving `p`, then `ε(q) η(q) = ε(q') η(q')`, where `ε` is the augmentation sign. -/
private theorem augmentationSign_mul_eq_of_comp_signedMorseBoundary_eq_zero
    (𝔬 : MorseOrientation f X) {R : Type*} [CommRing R]
    {η : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hη₀ : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) {p q q' : criticalPoints 𝓘(ℝ, E) f}
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0)
    (hq' : manifoldMorseIndex 𝓘(ℝ, E) f q' = 0)
    (hy : (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q : M)).Nonempty)
    (hy' : (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q' : M)).Nonempty) :
    (𝔬.augmentationSign q : R) * η (Finsupp.single q 1) =
      (𝔬.augmentationSign q' : R) * η (Finsupp.single q' 1) := by
  obtain ⟨b, s, hs, -, hend, hcoeff⟩ :=
    h.exists_augmentationSign_mul_signedMorseBoundaryCoeff_eq hf 𝔬 hpi
  have hb := augmentationSign_mul_eq_of_augmentationSign_mul_signedMorseBoundaryCoeff_eq hf 𝔬 hη₀
    hpi hs hcoeff
  -- `q` and `q'` are among the two ends.
  have hqp {r : criticalPoints 𝓘(ℝ, E) f} (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) : r ≠ p :=
    fun he ↦ by rw [he, hpi] at hr; exact one_ne_zero hr
  rcases hend q (hqp hq) hy with rfl | rfl <;> rcases hend q' (hqp hq') hy' with rfl | rfl
  exacts [rfl, hb, hb.symm, rfl]

variable [ConnectedSpace M]

/-- **The minima are joined through the critical points of index one.** On a compact connected
manifold, a predicate `P` on the critical points of index `0` that holds at both ends of every
critical point of index `1` or at neither holds at all of them or at none. -/
private theorem imp_of_forall_index_one {P : criticalPoints 𝓘(ℝ, E) f → Prop}
    (hP : ∀ p q q' : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p = 1 →
      manifoldMorseIndex 𝓘(ℝ, E) f q = 0 → manifoldMorseIndex 𝓘(ℝ, E) f q' = 0 →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q : M)).Nonempty →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q' : M)).Nonempty → P q → P q')
    {q q' : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0)
    (hq' : manifoldMorseIndex 𝓘(ℝ, E) f q' = 0) (hPq : P q) : P q' := by
  have hself (r : criticalPoints 𝓘(ℝ, E) f) : (r : M) ∈ hX.flow.stableSet (r : M) :=
    (hX.mem_unstableSet_inter_stableSet_self
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property)).2
  exact h.imp_of_isPreconnected hf isPreconnected_univ
    (fun _ _ c hc ↦ h.isUniformBelow hf hP (hX.mfderiv_eq_zero_of_mem_stableSet hc))
    (mem_univ _) (mem_univ _) (hself q) (hself q') ⟨hq, .refl⟩ ⟨hq', .refl⟩ hPq

/-- **Degree-zero Morse cocycles on a connected manifold.** On a compact connected manifold, let
`f` be a Morse function, `X` a Morse–Smale pseudo-gradient adapted to `f` and `𝔬` orientation
data. A linear form `η` of degree zero on the Morse chains with coefficients in a commutative ring
`R`, with `η ∘ ∂ = 0`, is the multiple `(ε(q₀) η(q₀)) • ε` of the augmentation `ε`, for every
critical point `q₀` of index `0`. So the Morse cohomology of degree zero is spanned by the
augmentation. -/
theorem eq_smul_signedMorseAugmentation (𝔬 : MorseOrientation f X) {R : Type*} [CommRing R]
    {η : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hη : ∀ p : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f p ≠ 0 → η (Finsupp.single p 1) = 0)
    (hη₀ : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) {q₀ : criticalPoints 𝓘(ℝ, E) f}
    (hq₀ : manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0) :
    η = ((𝔬.augmentationSign q₀ : R) * η (Finsupp.single q₀ 1)) •
      𝔬.signedMorseAugmentation R := by
  -- `ε(q) η(q)` is the same at both ends of every critical point of index `1`, hence at every
  -- critical point of index `0`.
  have hconst (x : criticalPoints 𝓘(ℝ, E) f) (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
      (𝔬.augmentationSign x : R) * η (Finsupp.single x 1) =
        𝔬.augmentationSign q₀ * η (Finsupp.single q₀ 1) :=
    h.imp_of_forall_index_one hf (P := fun x ↦ (𝔬.augmentationSign x : R) *
        η (Finsupp.single x 1) = 𝔬.augmentationSign q₀ * η (Finsupp.single q₀ 1))
      (fun p q q' hpi hq hq' hy hy' hPq ↦
        (h.augmentationSign_mul_eq_of_comp_signedMorseBoundary_eq_zero hf 𝔬 hη₀ hpi hq' hq hy'
          hy).trans hPq) hq₀ hx rfl
  -- So `η(x) = ε(x) ε(q₀) η(q₀)` at every critical point `x` of index `0`, as `ε(x)² = 1`.
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply,
    MorseOrientation.signedMorseAugmentation_single, smul_eq_mul, one_mul]
  by_cases hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0
  · linear_combination (𝔬.augmentationSign x : R) * hconst x hx -
      η (Finsupp.single x 1) * 𝔬.augmentationSign_mul_self (R := R) hx
  · rw [hη x hx, 𝔬.augmentationSign_of_morseIndex_ne_zero hx]
    simp

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
