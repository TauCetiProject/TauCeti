/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.TangentCone.Singleton

/-!
# The rigid continuation spaces along a Morse–Smale map or homotopy

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to them, and let `φ : M → M'` be a map which is
Morse–Smale for the pair `(X₀, X₁)` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`): at every
continuation trajectory along `φ`, the derivative of `φ` carries the unstable manifold of `X₀`
transversally to the stable manifold of `X₁`. For a critical point `p` of `f₀` and a critical point
`r` of `f₁`, the continuation space `N(p, r)` along `φ`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) consists of the pairs of a broken
half-trajectory of `X₀` leaving `p` and a broken half-trajectory of `X₁` arriving at `r`, the
first ending at a point `y` which `φ` sends to the start of the second. Its unbroken part is
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, of dimension `ind p - ind r`.

This file describes `N(p, r)` when that dimension is at most zero. The end `y` of a configuration
lies in `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)`, where `a` is the last critical point of its
half-trajectory of `X₀` and `b` that of its half-trajectory of `X₁`. Each break lowers the index
of `a` below that of `p`, or raises the index of `b` above that of `r`, and since `φ` is
Morse–Smale the index does not increase along it, `ind b ≤ ind a`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet`).
Hence:

* if `ind p < ind r`, the continuation space is empty
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.isEmpty_morseContinuationSpace`);
* if `ind p ≤ ind r`, its boundary is empty
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.morseContinuationSpaceBoundary_eq_empty`):
  the rigid continuation trajectories never break.

So in dimension zero every configuration is unbroken, and `N(p, r)` is a copy of the
zero-dimensional manifold `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` when `φ` is of class `C¹`. It is then
discrete
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.discreteTopology_morseContinuationSpace`).
Recorded on the empty family of levels, which needs no hypothesis on the levels, it is also
compact, hence finite. So there are finitely many continuation trajectories along `φ` from `p` to
`r` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.finite_unstableSet_inter_preimage_stableSet`),
and on any levels the continuation space from `p` to `r` is finite
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.finite_morseContinuationSpace`). Counted with
signs, these trajectories are the coefficients of the direct map `φ_*` of Morse homology; the
spaces `N(p, r)` of dimension zero are the spaces of lowest dimension of a continuation chain
system along `φ` (`TauCeti.ContinuationChainSystem`), whose push-forward is the continuation map
of DG Morse complexes along `φ` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`).

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, a configuration from `p` to
`r` forces `ind r ≤ ind p` (`manifoldMorseIndex_le_of_nonempty_morseContinuationSpace`). From a
critical point `p` of index `0` of `f₀`, whose unstable manifold is `{p}`, every continuation
space is a copy of `{p} ∩ φ⁻¹ W^s_{X₁}(r)`
(`exists_homeomorph_morseContinuationSpace_of_manifoldMorseIndex_eq_zero`). So it has at most one
point
(`subsingleton_morseContinuationSpace_of_manifoldMorseIndex_eq_zero`), and it has one exactly when
`φ p` lies in the stable manifold of `r`
(`nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero`). Since `φ p` lies in the
stable manifold of exactly one critical point, exactly one continuation space from `p` is
nonempty, and it is a single point
(`existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero`): from a minimum `p`
there is exactly one rigid continuation trajectory, and it ends at the minimum whose basin of
attraction contains `φ p`.

For `M' = M` and `φ` the identity, a Morse–Smale map is a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_id_iff`), and these are the continuation spaces
comparing two choices of Morse data on `M`.

Between the maxima the continuation space is a fibre of `φ`. Suppose that `M` and `M'` have the
same dimension `n`, that `p` is the only critical point of `f₀` of index `n`, and that `r` is a
critical point of `f₁` of index `n`. The stable manifold of `r` is the point `r`
(`TauCeti.IsAdaptedPseudoGradient.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank`), and
every point that `φ` sends to `r` lies in the unstable manifold of a critical point of `f₀` of index
at least `ind r = n`, which can only be `p`. So `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r) = φ⁻¹ {r}`
(`IsMorseSmaleMap.unstableSet_inter_preimage_stableSet_eq_preimage_singleton`),
and the continuation space `N(p, r)` is a copy of the fibre `φ⁻¹ {r}`
(`IsMorseSmaleMap.exists_homeomorph_morseContinuationSpace_preimage_singleton`).
Along the identity it is a single point
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.natCard_morseContinuationSpace_id_eq_one`). This
is the geometric input to the comparison of the components at the maximum of two Morse functions
with a unique maximum (`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`) under continuation.
Since the tangent space of the point `r` is zero, the Morse–Smale condition at a point of the fibre
says that the derivative of `φ` is onto there, so `r` is a regular value of `φ`
(`IsMorseSmaleMap.isRegularValue_of_manifoldMorseIndex_eq_finrank`). The number of points of
`N(p, r)` is the number of points of the fibre `φ⁻¹ {r}`
(`IsMorseSmaleMap.natCard_morseContinuationSpace_eq_natCard_preimage_singleton`). For `φ` of class
`C¹` and `M'` connected, that count over the regular value `r` is the degree of `φ` modulo two: on
fundamental classes over a ring whose only unit is `1`, such as `ZMod 2`, `φ_* μ = #φ⁻¹(r) • ν`
(`TauCeti.IsRegularValue.singularHomologyMap_eq_ncard_smul` in
`TauCeti/Geometry/Manifold/Degree/ModTwo.lean`).

The emptiness and finiteness results hold one dimension up for the parametrized spaces along a
homotopy `Φ : [0, 1] × M → M'` (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`), when `Φ`
agrees on `[0, 1] × M` with a Morse–Smale homotopy `Ψ`
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`) whose ends `Ψ 0` and `Ψ 1` are
Morse–Smale maps. At a parameter `0 < λ < 1` the index rises by at most one, `ind b ≤ ind a + 1`,
and at the ends it does not rise
(`IsParametrizedMorseSmaleMap.exists_mem_unstableSet_and_mem_stableSet` in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
So the parametrized space from `p` to `r` is empty when `ind p + 1 < ind r`, and when
`ind p + 1 ≤ ind r` none of its configurations lies at an end of the homotopy or is broken. If
moreover `uncurry Ψ : ℝ × M → M'` is of class `C¹`, the space is then discrete and finite. Counted
with signs, its points are the coefficients of the chain homotopy between the direct maps
`(Φ 0)_*` and `(Φ 1)_*`; the parametrized spaces of dimension zero are the spaces of lowest
dimension of a parametrized chain system (`TauCeti.ParametrizedChainSystem`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `exists_mem_unstableSet_inter_preimage_stableSet`: the critical points at the end of a
  configuration, with their indices.
* `isEmpty_morseContinuationSpace`: the continuation spaces of negative dimension are empty.
* `morseContinuationSpaceBoundary_eq_empty`: the continuation spaces of dimension at most zero have
  empty boundary.
* `manifoldMorseIndex_lt_of_mem_morseContinuationSpaceBoundary`: a broken configuration from `p`
  to `r` has `ind r < ind p`.
* `discreteTopology_morseContinuationSpace`, `finite_morseContinuationSpace`: the continuation
  spaces of dimension at most zero are discrete and finite.
* `finite_unstableSet_inter_preimage_stableSet`: there are finitely many rigid continuation
  trajectories along `φ`.
* `manifoldMorseIndex_le_of_nonempty_morseContinuationSpace`: a nonempty continuation space from
  `p` to `r` has `ind r ≤ ind p`.
* `exists_homeomorph_morseContinuationSpace_of_manifoldMorseIndex_eq_zero`: from a critical point
  `p` of index `0`, the continuation space to `r` is a copy of `{p} ∩ φ⁻¹ W^s_{X₁}(r)`.
* `subsingleton_morseContinuationSpace_of_manifoldMorseIndex_eq_zero`,
  `nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero`,
  `existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero`: from a critical
  point `p` of index `0`, the continuation spaces have at most one point, and exactly one of them,
  the one ending at the critical point whose stable manifold contains `φ p`, is nonempty.
* `unstableSet_inter_preimage_stableSet_eq_preimage_singleton`: the continuation trajectories from
  the only critical point of top index into a critical point `r` of top index are the fibre
  `φ⁻¹ {r}`.
* `exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton`: the
  continuation space from any critical point `p` into a critical point `r` of top index is a copy
  of `W^u_{X₀}(p) ∩ φ⁻¹ {r}`.
* `exists_homeomorph_morseContinuationSpace_preimage_singleton`,
  `natCard_morseContinuationSpace_eq_natCard_preimage_singleton`: the continuation space between
  these maxima is a copy of the fibre `φ⁻¹ {r}`.
* `isRegularValue_of_manifoldMorseIndex_eq_finrank`: a critical point of `f₁` of top index is a
  regular value of `φ`.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`:

* `natCard_morseContinuationSpace_id_eq_one`: along the identity, the continuation space between
  the maxima is a single point.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`:

* `exists_mem_unstableSet_and_mem_stableSet`: the critical points at the end of a parametrized
  configuration, with their indices.
* `isEmpty_morseParametrizedSpace`: the parametrized spaces of negative dimension are empty.
* `morseParametrizedSpaceBoundary_eq_empty`: the parametrized spaces of dimension at most zero
  have empty boundary.
* `discreteTopology_morseParametrizedSpace`, `finite_morseParametrizedSpace`: the parametrized
  spaces of dimension at most zero are discrete and finite.
* `finite_Ioo_prod_unstableSet_inter_preimage_stableSet`: there are finitely many rigid
  parametrized trajectories along a Morse–Smale homotopy.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories along a map and along a homotopy, the direct maps and the chain
  homotopies between them).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the zero-dimensional moduli spaces of continuation
  trajectories are finite, and their signed counts are the continuation maps) and §4.2 (along a
  generic homotopy the trajectories of index `-1` are isolated, and their counts are the chain
  homotopy).
-/

public section

open Function Set Topology unitInterval
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}
  {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

include h h₀ h₁ hf₀

/-- **The indices along a configuration.** The end of a configuration from `p` to `r` along a
Morse–Smale map `φ` lies in `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)` for critical points `a` of `f₀` and
`b` of `f₁` with `ind r ≤ ind b ≤ ind a ≤ ind p`, where the first inequality is strict if the
half-trajectory of `X₁` breaks, and the last one if the half-trajectory of `X₀` breaks. -/
theorem exists_mem_unstableSet_inter_preimage_stableSet
    (uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    ∃ a ∈ criticalPoints 𝓘(ℝ, E) f₀, ∃ b ∈ criticalPoints 𝓘(ℝ, E') f₁,
      (uv.val.1.val.1 : M) ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b ∧
      manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ b ∧
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p ∧
      ((uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∉
          hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) →
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      ((uv.val.2.val : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∉
          (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) →
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E') f₁ b) := by
  obtain ⟨a, ha, hya, hap, hap'⟩ := h₀.exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords hf₀
    (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.1.property)
  obtain ⟨b, hb, hyb, hbr, hbr'⟩ :=
    (h₁.neg hf₁).exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords hf₁.neg
      (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.2.property)
  rw [criticalPoints_neg] at hb
  -- The half-trajectory of `-X₁` starts at the image under `φ` of the end of the one of `X₀`.
  have hyb' : (uv.val.1.val.1 : M) ∈ φ ⁻¹' hX₁.flow.stableSet b := by
    rw [mem_preimage, hX₁.stableSet_eq_unstableSet_neg hf₁,
      mem_morseContinuationSpace.1 uv.property]
    exact hyb
  have hn := (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hb).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq
    (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints r.property)
  have hba := h.manifoldMorseIndex_le hf₀ ⟨_, hya, hyb'⟩
  exact ⟨a, ha, b, hb, ⟨hya, hyb'⟩, by omega, hba, hap, hap', fun hv ↦ by have := hbr' hv; omega⟩

/-- **The continuation spaces of negative dimension are empty.** For a Morse–Smale map `φ` and
Morse–Smale pseudo-gradients adapted to Morse functions, if `ind p < ind r` there is no
configuration from `p` to `r` along `φ`. -/
theorem isEmpty_morseContinuationSpace
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p < manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    IsEmpty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  refine ⟨fun uv ↦ ?_⟩
  obtain ⟨a, -, b, -, -, hrb, hba, hap, -⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet h₀ h₁ hf₀ uv
  omega

/-- **The rigid continuation spaces have empty boundary.** For a Morse–Smale map `φ` and
Morse–Smale pseudo-gradients adapted to Morse functions, if `ind p ≤ ind r` no configuration from
`p` to `r` along `φ` is broken: a break would lower the index at the source or raise it at the
target. -/
theorem morseContinuationSpaceBoundary_eq_empty
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r = ∅ := by
  refine eq_empty_of_forall_notMem fun uv huv ↦ ?_
  obtain ⟨a, -, b, -, -, hrb, hba, hap, hu, hv⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet h₀ h₁ hf₀ uv
  rcases mem_morseContinuationSpaceBoundary.1 huv with hu' | hv'
  · have := hu (mem_morseLatourCellBoundary.1 hu')
    omega
  · have := hv (mem_morseLatourCellBoundary.1 hv')
    omega

/-- **A broken configuration lowers the index.** For a Morse–Smale map `φ` and Morse–Smale
pseudo-gradients adapted to Morse functions, the boundary of the continuation space from `p` to `r`
along `φ` is empty unless `ind r < ind p`. -/
theorem manifoldMorseIndex_lt_of_mem_morseContinuationSpaceBoundary
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r) :
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ p :=
  not_le.1 fun hind ↦
    eq_empty_iff_forall_notMem.1 (h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hind) uv huv

/-- **The rigid continuation spaces are discrete.** For a Morse–Smale map `φ` of class `C¹` and
Morse–Smale pseudo-gradients adapted to Morse functions, if `ind p ≤ ind r` the continuation space
from `p` to `r` along `φ` is discrete: it has no boundary, and its interior is a manifold of
dimension `0`. -/
theorem discreteTopology_morseContinuationSpace (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    DiscreteTopology (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  obtain ⟨C⟩ := h.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary hf₀ hφ hf₁ c₀ c₁
    (p := ↑p) (r := ↑r) (d := 0) fun _ ↦ by omega
  have hd := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0))
    ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ
  rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hind, compl_empty] at hd
  exact (Homeomorph.Set.univ _).discreteTopology

/-- **There are finitely many rigid continuation trajectories along a Morse–Smale map.** For a
Morse–Smale map `φ` of class `C¹` and Morse–Smale pseudo-gradients adapted to Morse functions,
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` is finite when `ind p ≤ ind r`: it is a copy of the continuation
space from `p` to `r` on the empty family of levels, which is compact and discrete. -/
theorem finite_unstableSet_inter_preimage_stableSet (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r).Finite := by
  -- Read on no level at all, the continuation space is compact without any hypothesis on levels.
  have := h₀.compactSpace_morseContinuationSpace φ h₁ hf₀ hf₁ (c₀ := (Empty.elim : Empty → ℝ))
    (c₁ := Empty.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) p r
  have := h.discreteTopology_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁)
    (c₀ := (Empty.elim : Empty → ℝ)) (c₁ := Empty.elim) hφ hind
  have := finite_of_compact_of_discrete (X := hX₀.morseContinuationSpace φ hX₁ hf₁
    (Empty.elim : Empty → ℝ) Empty.elim p r)
  obtain ⟨Φ, -⟩ := exists_homeomorph_compl_morseContinuationSpaceBoundary (hX₀ := hX₀) (φ := φ)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := (Empty.elim : Empty → ℝ)) (c₁ := Empty.elim) p r
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ Φ.toEquiv)

/-- **The rigid continuation spaces are finite.** For a Morse–Smale map `φ` of class `C¹` and
Morse–Smale pseudo-gradients adapted to Morse functions, if `ind p ≤ ind r` the continuation space
from `p` to `r` along `φ`, on any levels, is finite: it has no boundary, so it is a copy of the
finite set `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`. -/
theorem finite_morseContinuationSpace (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    Finite (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  obtain ⟨Φ, -⟩ := exists_homeomorph_compl_morseContinuationSpaceBoundary (hX₀ := hX₀) (φ := φ)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) p r
  have := (h.finite_unstableSet_inter_preimage_stableSet h₀ h₁ hf₀ hf₁ hφ hind).to_subtype
  have hfin := Set.finite_coe_iff.1 (Finite.of_equiv _ Φ.symm.toEquiv)
  rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hind, compl_empty] at hfin
  exact Set.finite_univ_iff.1 hfin

/-! ### Continuation trajectories from a critical point of index zero -/

/-- **A configuration from a nonempty continuation space does not raise the index.** If there is a
configuration from `p` to `r` along `φ`, then `ind r ≤ ind p`. -/
theorem manifoldMorseIndex_le_of_nonempty_morseContinuationSpace
    (hne : Nonempty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)) :
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p :=
  not_lt.1 fun hind ↦ (h.isEmpty_morseContinuationSpace h₀ h₁ hf₀ hind).false hne.some

/-- **The continuation space from a critical point of index `0`.** The unstable manifold of a
critical point `p` of index `0` of `f₀` is `{p}`, and no configuration from `p` breaks, so the
continuation space `N(p, r)` along `φ`, on any levels, is a copy of `{p} ∩ φ⁻¹ W^s_{X₁}(r)`,
through the end of the half-trajectory of `X₀`. -/
theorem exists_homeomorph_morseContinuationSpace_of_manifoldMorseIndex_eq_zero
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) :
    ∃ Φ : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r ≃ₜ
        ↥({(p : M)} ∩ φ ⁻¹' hX₁.flow.stableSet r),
      ∀ uv, (Φ uv : M) = (uv.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_compl_morseContinuationSpaceBoundary (hX₀ := hX₀) (φ := φ)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) p r
  have hb : (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ = univ := by
    rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ (by omega), compl_empty]
  have hW := hX₀.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf₀
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property) hp
  refine ⟨(((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hb.symm)).trans Φ).trans
    (Homeomorph.setCongr (by rw [hW])), fun uv ↦ ?_⟩
  -- `Homeomorph.Set.univ` and `Homeomorph.setCongr` do not move points, so the composite reads
  -- off the end exactly as `Φ` does.
  exact hΦ _

/-- **The continuation spaces from a critical point of index `0` have at most one point.** Every
configuration from a critical point `p` of index `0` to `r` along `φ` is the constant
half-trajectory at `p` followed by the half-trajectory of `X₁` from `φ p` to `r`. -/
theorem subsingleton_morseContinuationSpace_of_manifoldMorseIndex_eq_zero
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) :
    Subsingleton (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  obtain ⟨Φ, -⟩ := h.exists_homeomorph_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁
    hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp
  have := (subsingleton_singleton.anti (inter_subset_left (s := {(p : M)})
    (t := φ ⁻¹' hX₁.flow.stableSet r))).coe_sort
  exact Φ.toEquiv.subsingleton

/-- **Continuation trajectories from a critical point of index `0`.** For a critical point `p` of
index `0` of `f₀`, there is a configuration from `p` to `r` along `φ` exactly when `φ p` lies in
the stable manifold of `r` for `X₁`. -/
theorem nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) :
    Nonempty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) ↔
      φ p ∈ hX₁.flow.stableSet r := by
  obtain ⟨Φ, -⟩ := h.exists_homeomorph_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁
    hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp
  rw [Φ.toEquiv.nonempty_congr, nonempty_coe_sort, singleton_inter_nonempty, mem_preimage]

/-- **A critical point of index `0` has continuation trajectories to exactly one critical point.**
For a critical point `p` of index `0` of `f₀`, the point `φ p` lies in the stable manifold of
exactly one critical point `r` of `f₁`, and the continuation space from `p` to `r` along `φ` is
the only nonempty one from `p`. -/
theorem existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) :
    ∃! r : criticalPoints 𝓘(ℝ, E') f₁,
      Nonempty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  simp_rw [h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀ hp]
  obtain ⟨c, hc, hpc⟩ := hX₁.exists_mem_stableSet (φ p)
  refine ⟨⟨c, mem_criticalPoints_iff_mfderiv_eq_zero.2 hc⟩, hpc, fun r hr ↦ Subtype.ext ?_⟩
  by_contra hne
  exact disjoint_left.1 (Flow.disjoint_stableSet hne) hr hpc

end IsMorseSmaleMap

/-! ### Continuation trajectories between maxima -/

namespace IsMorseSmaleMap

/-- **Continuation trajectories into a critical point of top index.** Let `φ` be Morse–Smale for
`(X₀, X₁)` between manifolds of the same dimension `n`, let `x₁` be a critical point of `f₁` of
index `n`, and let `x₀` be the only critical point of `f₀` of index `n`. Then
`W^u_{X₀}(x₀) ∩ φ⁻¹ W^s_{X₁}(x₁)` is the whole fibre `φ⁻¹ {x₁}`: the stable manifold of `x₁` is
the point `x₁`, and every point `y` of the fibre lies in the unstable manifold of a critical point
`a` of `f₀` with `n = ind x₁ ≤ ind a`, so `a = x₀`. -/
theorem unstableSet_inter_preimage_stableSet_eq_preimage_singleton {φ : M → M'}
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {x₀ : M} {x₁ : M'}
    (hx₀ : ∀ a ∈ criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a = Module.finrank ℝ E → a = x₀)
    (hx₁ : x₁ ∈ criticalPoints 𝓘(ℝ, E') f₁)
    (hind₁ : manifoldMorseIndex 𝓘(ℝ, E') f₁ x₁ = Module.finrank ℝ E') :
    hX₀.flow.unstableSet x₀ ∩ φ ⁻¹' hX₁.flow.stableSet x₁ = φ ⁻¹' {x₁} := by
  have hs := hX₁.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx₁) hind₁
  rw [hs]
  refine subset_antisymm inter_subset_right fun y hy ↦ ⟨?_, hy⟩
  obtain ⟨a, ha, hya⟩ := hX₀.exists_mem_unstableSet y
  -- The index does not increase from `a` to `x₁`, so `a` has top index and is `x₀`.
  have hle := h.manifoldMorseIndex_le hf₀ ⟨y, hya, hs ▸ hy⟩
  have hn : manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ Module.finrank ℝ E := manifoldMorseIndex_le_finrank
  rwa [← hx₀ a (mem_criticalPoints_iff_mfderiv_eq_zero.2 ha) (by omega)]

/-- **A critical point of top index is a regular value of a Morse–Smale map.** Let `φ` be
Morse–Smale for `(X₀, X₁)` and let `x₁` be a critical point of `f₁` of index `dim M'`. Then `x₁` is
a regular value of `φ`: the stable manifold of `x₁` is the point `x₁`, whose tangent space is zero,
so at every point `y` of the fibre `φ⁻¹ {x₁}` transversality says that the derivative of `φ` maps
the tangent space of the unstable manifold through `y` onto the tangent space of `M'`. -/
theorem isRegularValue_of_manifoldMorseIndex_eq_finrank {φ : M → M'}
    (h : IsMorseSmaleMap hX₀ hX₁ φ) {x₁ : M'} (hx₁ : x₁ ∈ criticalPoints 𝓘(ℝ, E') f₁)
    (hind₁ : manifoldMorseIndex 𝓘(ℝ, E') f₁ x₁ = Module.finrank ℝ E') :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, E') φ x₁ := by
  refine isRegularValue_iff.2 fun y hy ↦ isRegularPoint_iff.2 ?_
  have hs := hX₁.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx₁) hind₁
  obtain ⟨a, -, hya⟩ := hX₀.exists_mem_unstableSet y
  have ht := (isMorseSmaleMap_iff.1 h) (b := x₁)
    ⟨hya, mem_preimage.2 (by rw [hs, hy]; exact mem_singleton _)⟩
  have hb : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet x₁) (φ y)) = ⊥ := by
    rw [hs, hy, span_mtangentConeAt_singleton]
  rw [hb, sup_bot_eq] at ht
  -- The image of the tangent space of the unstable manifold lies in the range of the derivative.
  exact LinearMap.range_eq_top.1 (eq_top_iff.2 (ht.ge.trans LinearMap.map_le_range))

variable (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
  (hx₀ : ∀ a ∈ criticalPoints 𝓘(ℝ, E) f₀,
    manifoldMorseIndex 𝓘(ℝ, E) f₀ a = Module.finrank ℝ E → a = p)
  (hind₁ : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = Module.finrank ℝ E')

include h h₀ h₁ hf₀ hdim hind₁

/-- **The continuation space into a critical point of top index.** Let `φ` be Morse–Smale for
`(X₀, X₁)` between manifolds of the same dimension `n`, and let `r` be a critical point of `f₁` of
index `n`. For every critical point `p` of `f₀`, the continuation space `N(p, r)` along `φ`, on any
levels, is a copy of `W^u_{X₀}(p) ∩ φ⁻¹ {r}`, through the end of the half-trajectory of `X₀`: no
configuration into `r` breaks, and the stable manifold of `r` is the point `r`. -/
theorem exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton :
    ∃ Φ : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r ≃ₜ
        ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')}),
      ∀ uv, (Φ uv : M) = (uv.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_compl_morseContinuationSpaceBoundary (hX₀ := hX₀) (φ := φ)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) p r
  have hb : (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ = univ := by
    rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀
      (manifoldMorseIndex_le_finrank.trans (hdim.trans hind₁.symm).le), compl_empty]
  have hs := hX₁.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hind₁
  refine ⟨(((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hb.symm)).trans Φ).trans
    (Homeomorph.setCongr (by rw [hs])), fun uv ↦ ?_⟩
  -- `Homeomorph.Set.univ` and `Homeomorph.setCongr` do not move points, so the composite reads
  -- off the end exactly as `Φ` does.
  exact hΦ _

include hx₀

/-- **The continuation space between the maxima is the fibre over the maximum.** Let `φ` be
Morse–Smale for `(X₀, X₁)` between manifolds of the same dimension `n`, let `p` be the only critical
point of `f₀` of index `n`, and let `r` be a critical point of `f₁` of index `n`. Then the
continuation space `N(p, r)` along `φ`, on any levels, is a copy of the fibre `φ⁻¹ {r}`, through
the end of the half-trajectory of `X₀`: no configuration breaks, and the unbroken ones from `p` to
`r` end exactly at the points that `φ` sends to `r`. -/
theorem exists_homeomorph_morseContinuationSpace_preimage_singleton :
    ∃ Φ : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r ≃ₜ ↥(φ ⁻¹' {(r : M')}),
      ∀ uv, (Φ uv : M) = (uv.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 := by
  obtain ⟨Φ, hΦ⟩ := h.exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton
    h₀ h₁ hf₀ hdim hind₁ (c₀ := c₀) (c₁ := c₁) (p := p)
  have hs := hX₁.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hind₁
  -- Every point of the fibre lies in the unstable manifold of the only maximum `p`.
  have hp : hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')} = φ ⁻¹' {(r : M')} := by
    simpa only [hs] using
      h.unstableSet_inter_preimage_stableSet_eq_preimage_singleton hf₀ hdim hx₀ r.property hind₁
  exact ⟨Φ.trans (Homeomorph.setCongr hp), hΦ⟩

/-- **The continuation trajectories between the maxima count the fibre over the maximum.** Under
the hypotheses of `exists_homeomorph_morseContinuationSpace_preimage_singleton`, the continuation
space `N(p, r)` along `φ` has as many points as the fibre `φ⁻¹ {r}`. -/
theorem natCard_morseContinuationSpace_eq_natCard_preimage_singleton :
    Nat.card (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) = Nat.card ↥(φ ⁻¹' {(r : M')}) :=
  let ⟨Φ, _⟩ := h.exists_homeomorph_morseContinuationSpace_preimage_singleton h₀ h₁ hf₀ hdim hx₀
    hind₁ (c₀ := c₀) (c₁ := c₁)
  Nat.card_congr Φ.toEquiv

end IsMorseSmaleMap

/-- **Along the identity there is one continuation trajectory between the maxima.** Let `(X₀, X₁)`
be a Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on
`M`, let `p` be the only critical point of `f₀` of top index, and let `r` be a critical point of
`f₁` of top index. Then the continuation space `N(p, r)` along the identity of `M`, on any levels,
is a single point: the trajectory of `X₀` from `p` through `r`, which lies in the unstable manifold
of `p`, followed by the constant half-trajectory of `X₁` at `r`. -/
theorem IsMorseSmalePair.natCard_morseContinuationSpace_id_eq_one {f₁ : M → ℝ}
    {X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {p : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hx₀ : ∀ a ∈ criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a = Module.finrank ℝ E → a = p)
    (hind₁ : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = Module.finrank ℝ E) :
    Nat.card (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ p r) = 1 := by
  have h' : IsMorseSmaleMap hX₀ hX₁ (ContinuousMap.id M) := isMorseSmaleMap_id_iff.2 h
  rw [h'.natCard_morseContinuationSpace_eq_natCard_preimage_singleton h₀ h₁ hf₀ rfl hx₀ hind₁,
    ContinuousMap.coe_id, preimage_id, Nat.card_unique]

/-! ### Along a homotopy -/

section Homotopy

variable {Φ : C(I × M, M')} {Ψ : ℝ → M → M'}

namespace IsParametrizedMorseSmaleMap

variable (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ) (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y))
  (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0)) (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1))
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

include h hΨΦ h0 h1 h₀ h₁ hf₀

/-- **The indices along a parametrized configuration.** Let `Ψ` be a Morse–Smale homotopy whose
ends `Ψ 0` and `Ψ 1` are Morse–Smale maps, agreeing on `[0, 1] × M` with `Φ`. The end `y` of a
configuration `(λ, u, v)` from `p` to `r` along `Φ` lies in `W^u_{X₀}(a)`, and `Φ λ` sends it into
`W^s_{X₁}(b)`, for critical points `a` of `f₀` and `b` of `f₁` with `ind r ≤ ind b`,
`ind b ≤ ind a + 1` and `ind a ≤ ind p`. At the ends `λ = 0` and `λ = 1` moreover
`ind b ≤ ind a`. The first inequality is strict if the half-trajectory of `X₁` breaks, and the last
one if the half-trajectory of `X₀` breaks. -/
theorem exists_mem_unstableSet_and_mem_stableSet
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) :
    ∃ a ∈ criticalPoints 𝓘(ℝ, E) f₀, ∃ b ∈ criticalPoints 𝓘(ℝ, E') f₁,
      (w.val.2.1.val.1 : M) ∈ hX₀.flow.unstableSet a ∧
      Φ (w.val.1, w.val.2.1.val.1) ∈ hX₁.flow.stableSet b ∧
      manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ b ∧
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
      (w.val.1 = 0 ∨ w.val.1 = 1 →
        manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a) ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p ∧
      ((w.val.2.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∉
          hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) →
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      ((w.val.2.2.val : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∉
          (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) →
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E') f₁ b) := by
  obtain ⟨a, ha, hya, hap, hap'⟩ := h₀.exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords hf₀
    (fun i ↦ i.property) (mem_morseLatourCell.1 w.val.2.1.property)
  obtain ⟨b, hb, hyb, hbr, hbr'⟩ :=
    (h₁.neg hf₁).exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords hf₁.neg
      (fun i ↦ i.property) (mem_morseLatourCell.1 w.val.2.2.property)
  rw [criticalPoints_neg] at hb
  -- The half-trajectory of `-X₁` starts at the image under `Φ λ` of the end of the one of `X₀`.
  have hyb' : Φ (w.val.1, w.val.2.1.val.1) ∈ hX₁.flow.stableSet b := by
    rw [hX₁.stableSet_eq_unstableSet_neg hf₁, mem_morseParametrizedSpace.1 w.property]
    exact hyb
  have hn := (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hb).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq
    (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints r.property)
  -- On the ends the maps `Ψ 0` and `Ψ 1` are Morse–Smale.
  have hedge : w.val.1 = 0 ∨ w.val.1 = 1 →
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
    rintro (he | he)
    · refine h0.manifoldMorseIndex_le hf₀ ⟨_, hya, ?_⟩
      rw [mem_preimage, ← Icc.coe_zero, hΨΦ, ← he]
      exact hyb'
    · refine h1.manifoldMorseIndex_le hf₀ ⟨_, hya, ?_⟩
      rw [mem_preimage, ← Icc.coe_one, hΨΦ, ← he]
      exact hyb'
  -- In between, the homotopy raises the index by at most one.
  have hba : manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 := by
    by_cases he : w.val.1 = 0 ∨ w.val.1 = 1
    · exact (hedge he).trans (Nat.le_succ _)
    · refine h.manifoldMorseIndex_le_add_one hf₀
        ⟨((w.val.1 : ℝ), w.val.2.1.val.1), ⟨?_, hya⟩, by simpa [hΨΦ] using hyb'⟩
      simpa [unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one, not_or] using he
  exact ⟨a, ha, b, hb, hya, hyb', by omega, hba, hedge, hap, hap',
    fun hv ↦ by have := hbr' hv; omega⟩

/-- **The parametrized spaces of dimension below zero are empty.** For a Morse–Smale homotopy
whose ends are Morse–Smale maps, and Morse–Smale pseudo-gradients adapted to Morse functions, if
`ind p + 1 < ind r` there is no configuration from `p` to `r` along `Φ`. -/
theorem isEmpty_morseParametrizedSpace
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 < manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    IsEmpty (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) := by
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨a, -, b, -, -, -, hrb, hba, -, hap, -⟩ :=
    h.exists_mem_unstableSet_and_mem_stableSet hΨΦ h0 h1 h₀ h₁ hf₀ w
  omega

/-- **The rigid parametrized spaces have empty boundary.** For a Morse–Smale homotopy whose ends
are Morse–Smale maps, and Morse–Smale pseudo-gradients adapted to Morse functions, if
`ind p + 1 ≤ ind r` no configuration from `p` to `r` along `Φ` lies at an end of the homotopy or is
broken: an end would need `ind r ≤ ind p`, and a break would lower the index at the source or raise
it at the target. -/
theorem morseParametrizedSpaceBoundary_eq_empty
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨a, -, b, -, -, -, hrb, hba, hedge, hap, hu, hv⟩ :=
    h.exists_mem_unstableSet_and_mem_stableSet hΨΦ h0 h1 h₀ h₁ hf₀ w
  rcases mem_morseParametrizedSpaceBoundary.1 hw with he | he | hu' | hv'
  · have := hedge (Or.inl he)
    omega
  · have := hedge (Or.inr he)
    omega
  · have := hu (mem_morseLatourCellBoundary.1 hu')
    omega
  · have := hv (mem_morseLatourCellBoundary.1 hv')
    omega

/-- **The rigid parametrized spaces are discrete.** For a Morse–Smale homotopy `Ψ` of class `C¹`
whose ends are Morse–Smale maps, and Morse–Smale pseudo-gradients adapted to Morse functions, if
`ind p + 1 ≤ ind r` the parametrized space from `p` to `r` along `Φ` is discrete: it has no
boundary, and its interior is a manifold of dimension `0`. -/
theorem discreteTopology_morseParametrizedSpace
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    DiscreteTopology (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) := by
  obtain ⟨C⟩ := h.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary hΨΦ hf₀ hΨ hf₁ c₀ c₁
    (p := ↑p) (r := ↑r) (d := 0) fun _ ↦ by omega
  have hd := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0))
    ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ
  rw [h.morseParametrizedSpaceBoundary_eq_empty hΨΦ h0 h1 h₀ h₁ hf₀ hind, compl_empty] at hd
  exact (Homeomorph.Set.univ _).discreteTopology

omit hΨΦ in
/-- **There are finitely many rigid parametrized trajectories along a Morse–Smale homotopy.** For
a Morse–Smale homotopy `Ψ` of class `C¹` whose ends are Morse–Smale maps, and Morse–Smale
pseudo-gradients adapted to Morse functions, the pairs `(λ, y)` with `0 < λ < 1`,
`y ∈ W^u_{X₀}(p)` and `Ψ λ y ∈ W^s_{X₁}(r)` are finitely many when `ind p + 1 ≤ ind r`. -/
theorem finite_Ioo_prod_unstableSet_inter_preimage_stableSet (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    (Ioo 0 1 ×ˢ hX₀.flow.unstableSet p ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet r).Finite := by
  -- These pairs lie in the parametrized intersection of the family of pairs `Ψ`, which is finite.
  have hd (z : ℝ × M) : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) z :=
    hΨ.mdifferentiableAt one_ne_zero
  exact ((h.isParametrizedMorseSmalePair h0 h1 fun z _ ↦ hd z).finite_parametrizedPairSlice h₀ h₁
    hf₀ hf₁ hΨ.continuous (fun z _ ↦ hd z) hind).subset
    fun _ hz ↦ mem_parametrizedPairSlice.2 ⟨Ioo_subset_Icc_self hz.1.1, hz.1.2, hz.2⟩

/-- **The rigid parametrized spaces are finite.** For a Morse–Smale homotopy `Ψ` of class `C¹`
whose ends are Morse–Smale maps, and Morse–Smale pseudo-gradients adapted to Morse functions, if
`ind p + 1 ≤ ind r` the parametrized space from `p` to `r` along `Φ`, on any levels, is finite: it
has no boundary, so it is a copy of the finite set of pairs `(λ, y)` with `0 < λ < 1`,
`y ∈ W^u_{X₀}(p)` and `Ψ λ y ∈ W^s_{X₁}(r)`. -/
theorem finite_morseParametrizedSpace
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    Finite (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) := by
  obtain ⟨Θ, -⟩ := exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry (hX₀ := hX₀)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hΨΦ p r
  have := (h.finite_Ioo_prod_unstableSet_inter_preimage_stableSet h0 h1 h₀ h₁ hf₀ hf₁ hΨ
    hind).to_subtype
  have hfin := Set.finite_coe_iff.1 (Finite.of_equiv _ Θ.symm.toEquiv)
  rw [h.morseParametrizedSpaceBoundary_eq_empty hΨΦ h0 h1 h₀ h₁ hf₀ hind, compl_empty] at hfin
  exact Set.finite_univ_iff.1 hfin

end IsParametrizedMorseSmaleMap

end Homotopy

end IsAdaptedPseudoGradient

end TauCeti
