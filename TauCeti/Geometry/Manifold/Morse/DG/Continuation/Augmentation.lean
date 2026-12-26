/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.TotallyDisconnected
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.RepresentingChainSystem
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid

/-!
# The augmentation of the continuation cocycle at the critical points of index zero

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale adapted pseudo-gradients `X₀` and `X₁`, and let `φ : M → M'` be a Morse–Smale map for
`(X₀, X₁)`. A continuation chain system `T` on the continuation spaces `N(x, y)` along `φ` gives
the continuation cocycle `ν` along `φ` between the Barraud–Cornea cocycles
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`), with entries in the chains
`C_*(Ω_{y₀} Y)` on the Moore loops at `y₀`. This file computes the augmentation of its entries
leaving a critical point of index `0`, the degree-zero part of the direct map `φ_*`.

The augmentation of an entry is that of the chain of `T` it evaluates
(`TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_morseContinuationCocycle_ν`), since pushing
chains forward preserves their augmentation. Let `p` be a critical point of index `0` of `f₀`.
Its unstable manifold is `{p}`, so the continuation space `N(p, r)` has at most one point, and it
has one exactly when `φ p` lies in the stable manifold of `r` for `X₁`; this happens for exactly
one critical point `r₀` of `f₁` (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`,
`existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero`). So the chains
`T(p, r)` with `r ≠ r₀` vanish (`IsMorseSmaleMap.chain_eq_zero_of_mem_stableSet_of_ne`), and a
sum `∑ r, ε(T(p, r)) c r` reduces to its term at `r₀`
(`IsMorseSmaleMap.sum_augment_chain_mul_eq_of_mem_stableSet`). The augmentation of `T(p, r₀)` is
its coefficient at the single configuration, over any coefficient ring
(`IsMorseSmaleMap.augment_chain_eq_zeroEquiv_apply`), and a fundamental chain of the point
`N(p, r₀)` has unit augmentation
(`IsMorseSmaleMap.isUnit_augment_chain_of_isRepresenting`, and for the entry of the cocycle
`IsMorseSmaleMap.isUnit_loopChainAugmentation_morseContinuationCocycle_ν`). Hence, for a
continuation chain system representing fundamental classes of the continuation spaces relative to
their boundaries, the augmentations of the entries leaving `p` add up to a unit
(`IsMorseSmaleMap.isUnit_sum_loopChainAugmentation_morseContinuationCocycle_ν`), to `1` when `1`
is the only unit of the coefficients, as over `ZMod 2`, and then each entry has augmentation `1`
at `r₀` and `0` elsewhere
(`IsMorseSmaleMap.loopChainAugmentation_morseContinuationCocycle_ν_eq_ite`).

A continuation cocycle between Brown models lifts a based map as soon as it satisfies the
degree-zero condition `ε(g(x)) = ε(g'(ν x))` at the generators `x` of index `0`
(`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`). For the evaluated Latour cells `g` and
`g'` of the critical points, when the cells of the critical points of index `0`, which are points,
carry chains of augmentation one, the right-hand side at `p` is the sum
`∑ r, ε(ν(p, r))` computed here, since the cells of positive dimension have augmentation zero.
Classically, the continuation map along `φ` sends a minimum `p` to a unit multiple of the minimum
`r₀` whose basin of attraction contains `φ p`, to `r₀` itself over `ZMod 2`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `loopChainAugmentation_morseContinuationCocycle_ν`: the augmentation of an entry of the
  continuation cocycle is the augmentation of the chain of `T` it evaluates.
* `IsMorseSmaleMap.isUnit_augment_of_isFundamentalClassRel`: from a critical point of index `0`, a
  chain representing a fundamental class of a nonempty continuation space has unit augmentation.
* `IsMorseSmaleMap.isUnit_augment_chain_of_isRepresenting` and
  `IsMorseSmaleMap.isUnit_loopChainAugmentation_morseContinuationCocycle_ν`: so the chain of a
  continuation chain system representing such a class, and the entry of the continuation cocycle
  at such a pair, are units after augmentation.
* `IsMorseSmaleMap.chain_eq_zero_of_mem_stableSet_of_ne`: from a critical point `p` of index `0`,
  the chain of `T` vanishes except to the critical point whose stable manifold contains `φ p`.
* `IsMorseSmaleMap.sum_augment_chain_mul_eq_of_mem_stableSet`: from a critical point `p` of
  index `0`, only the chain to the critical point whose stable manifold contains `φ p` contributes
  to a sum `∑ r, ε(T(p, r)) c r`.
* `IsMorseSmaleMap.augment_chain_eq_zeroEquiv_apply`: from a critical point of index `0`, the
  augmentation of a chain of `T` is its coefficient at the single configuration.
* `IsMorseSmaleMap.isUnit_sum_loopChainAugmentation_morseContinuationCocycle_ν`: the augmentations
  of the entries leaving a critical point of index `0` add up to a unit.
* `IsMorseSmaleMap.loopChainAugmentation_morseContinuationCocycle_ν_eq_ite`: when `1` is the only
  unit, the augmentation of the entry from a critical point `p` of index `0` to `r` is `1` if the
  stable manifold of `r` contains `φ p`, and `0` otherwise.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7 (the direct maps
  and their comparison with the maps of total spaces).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps count the rigid continuation
  trajectories).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (ψ : C(M, Y)) (hφ : ∀ x, θ (φ x) = ψ x)

/-- **The augmentation of an entry of the continuation cocycle** is the augmentation of the
`0`-dimensional part of the chain of the continuation chain system it evaluates: pushing chains
forward into the Moore loops preserves their augmentation. -/
theorem loopChainAugmentation_morseContinuationCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁) :
    loopChainAugmentation Y y₀ R
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ ψ hφ
          T).ν x y) =
      NormalizedCubicalChain.augment _ R (T.chain x y 0) := by
  simp only [morseContinuationCocycle_ν, loopChainAugmentation_def,
    cubicalChainAugmentation_eq_augment, cubicalChainSumMap_apply]
  exact LinearMap.congr_fun (NormalizedCubicalChain.augment_map _ _) _

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ)
include h h₀ h₁ hf₀

omit [Countable ι] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] in
/-- **A fundamental chain of a continuation space from a critical point of index `0` has unit
augmentation.** Let `p` be a critical point of index `0` of `f₀` and `r` a critical point of `f₁`
whose stable manifold for `X₁` contains `φ p`, so that the continuation space `N(p, r)` along `φ`
is a single point. A chain `a` representing a fundamental class of `N(p, r)` relative to its
boundary, with coefficients in `k`, has a `0`-dimensional part of unit augmentation. -/
theorem isUnit_augment_of_isFundamentalClassRel {k : Type u} [CommRing k]
    {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) (hpr : φ p ∈ hX₁.flow.stableSet r)
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ p : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat}
    (hμ : IsFundamentalClassRel μ)
    {a : normalizedCubicalChainAlgebra
      (TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)) k}
    (ha : IsRepresentingChain a μ) :
    IsUnit (NormalizedCubicalChain.augment _ k (a 0)) := by
  -- The continuation space is a single unbroken configuration `u`.
  have := h.subsingleton_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp
  obtain ⟨u⟩ := (h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hp).2 hpr
  have hu : u ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r := by
    rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ (by omega)]
    exact notMem_empty u
  -- The class has degree `(ind p - ind r).toNat = 0`.
  generalize hn : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ p : ℤ) -
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat = n at μ ha hμ
  obtain rfl : n = 0 := by omega
  exact ha.isUnit_augment_of_isFundamentalClassRel hμ hu

variable {μ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
  ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
    ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}

omit [Countable ι] in
/-- **The chain of the continuation chain system at the end of the trajectory of a minimum has unit
augmentation.** Let `T` represent classes `μ` of the continuation spaces relative to their
boundaries, `p` a critical point of index `0` of `f₀` and `r` a critical point of `f₁` whose
stable manifold for `X₁` contains `φ p`. If `μ p r` is a fundamental class of the point `N(p, r)`,
the `0`-dimensional part of the chain `T(p, r)` has unit augmentation. -/
theorem isUnit_augment_chain_of_isRepresenting
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) (hpr : φ p ∈ hX₁.flow.stableSet r)
    (hμ : IsFundamentalClassRel (μ p r)) :
    IsUnit (NormalizedCubicalChain.augment _ R (T.chain p r 0)) := by
  -- The continuation space from `p` to `r` is nonempty, so `ind r ≤ ind p`.
  have hr := h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀
    ((h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hp).2 hpr)
  exact h.isUnit_augment_of_isFundamentalClassRel h₀ h₁ hf₀ hp hpr hμ
    ((ContinuationChainSystem.isRepresenting_iff _ _).1 hT p r (by exact_mod_cast hr))

omit [Countable ι] in
/-- **From a minimum, `T` lives on a single continuation space.** Let `p` be a critical point of
index `0` of `f₀` and `r₀` the critical point of `f₁` whose stable manifold for `X₁` contains
`φ p`. For every other critical point `r` of `f₁` the continuation space `N(p, r)` is empty, so the
chain `T(p, r)` vanishes. -/
theorem chain_eq_zero_of_mem_stableSet_of_ne {p : criticalPoints 𝓘(ℝ, E) f₀}
    {r₀ r : criticalPoints 𝓘(ℝ, E') f₁} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0)
    (hpr₀ : φ p ∈ hX₁.flow.stableSet r₀) (hr : r ≠ r₀) : T.chain p r = 0 := by
  obtain ⟨r₁, -, huniq⟩ :=
    h.existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hp
  have hr₀ := (h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hp).2 hpr₀
  -- Only the continuation space from `p` to `r₀` is nonempty.
  have : IsEmpty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :=
    not_nonempty_iff.1 fun hne ↦ hr ((huniq r hne).trans (huniq r₀ hr₀).symm)
  exact Subsingleton.elim _ 0

omit [Countable ι] in
/-- **Only the end of the trajectory of a minimum contributes.** Let `p` be a critical point of
index `0` of `f₀` and `r₀` the critical point of `f₁` whose stable manifold for `X₁` contains
`φ p`. Every other continuation space `N(p, r)` is empty, so its chain vanishes, and for any
coefficients `c r` the sum `∑ r, ε(T(p, r)) c r` reduces to its term at `r₀`. -/
theorem sum_augment_chain_mul_eq_of_mem_stableSet {p : criticalPoints 𝓘(ℝ, E) f₀}
    {r₀ : criticalPoints 𝓘(ℝ, E') f₁} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0)
    (hpr₀ : φ p ∈ hX₁.flow.stableSet r₀) (c : criticalPoints 𝓘(ℝ, E') f₁ → R) :
    ∑ r, NormalizedCubicalChain.augment _ R (T.chain p r 0) * c r =
      NormalizedCubicalChain.augment _ R (T.chain p r₀ 0) * c r₀ := by
  refine Finset.sum_eq_single r₀ (fun r _ hr ↦ ?_) (fun hr₀' ↦ absurd (Finset.mem_univ r₀) hr₀')
  -- Every other chain from `p` vanishes.
  rw [h.chain_eq_zero_of_mem_stableSet_of_ne h₀ h₁ hf₀ hc₀ hc₁ T hp hpr₀ hr]
  simp

omit [Countable ι] in
/-- **The augmentation of the chain from a minimum is its coefficient at the configuration.**
Let `p` be a critical point of index `0` of `f₀`. Its unstable manifold is `{p}`, so a
continuation space `N(p, r)` along `φ` has at most one point. For a configuration `u` of
`N(p, r)`, the augmentation of the `0`-dimensional part of the chain `T(p, r)` is therefore its
coefficient at `u`, over any coefficient ring. -/
theorem augment_chain_eq_zeroEquiv_apply {p : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E') f₁} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0)
    (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    NormalizedCubicalChain.augment _ R (T.chain p r 0) =
      NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) u :=
  have := h.subsingleton_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp
  NormalizedCubicalChain.augment_eq_zeroEquiv_apply _ _ u

/-- **The entry of the continuation cocycle at the end of the trajectory of a minimum is a unit
after augmentation.** Let `T` represent classes `μ` of the continuation spaces relative to their
boundaries, `p` a critical point of index `0` of `f₀` and `r` a critical point of `f₁` whose
stable manifold for `X₁` contains `φ p`. If `μ p r` is a fundamental class of the point `N(p, r)`,
the augmentation of the entry of the continuation cocycle from `p` to `r` is a unit. -/
theorem isUnit_loopChainAugmentation_morseContinuationCocycle_ν
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) (hpr : φ p ∈ hX₁.flow.stableSet r)
    (hμ : IsFundamentalClassRel (μ p r)) :
    IsUnit (loopChainAugmentation Y y₀ R
      ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ ψ hφ
        T).ν p r)) := by
  rw [loopChainAugmentation_morseContinuationCocycle_ν]
  exact h.isUnit_augment_chain_of_isRepresenting h₀ h₁ hf₀ hc₀ hc₁ T hT hp hpr hμ

/-- **The augmentations of the entries leaving a minimum add up to a unit.** Let `T` represent
fundamental classes `μ` of the continuation spaces relative to their boundaries, and `p` a
critical point of index `0` of `f₀`. The entries of the continuation cocycle from `p` vanish except
at the critical point `r₀` of `f₁` whose stable manifold contains `φ p`, where the augmentation is
a unit, so the augmentations of the entries from `p` add up to a unit. -/
theorem isUnit_sum_loopChainAugmentation_morseContinuationCocycle_ν
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μ x y))
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) :
    IsUnit (∑ r, loopChainAugmentation Y y₀ R
      ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ ψ hφ
        T).ν p r)) := by
  obtain ⟨r₀, hr₀, -⟩ :=
    h.existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hp
  have hpr₀ := (h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    hp).1 hr₀
  have hr := h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ hr₀
  have hsum := h.sum_augment_chain_mul_eq_of_mem_stableSet h₀ h₁ hf₀ hc₀ hc₁ T hp hpr₀ 1
  simp only [Pi.one_apply, mul_one] at hsum
  simp_rw [loopChainAugmentation_morseContinuationCocycle_ν, hsum]
  exact h.isUnit_augment_chain_of_isRepresenting h₀ h₁ hf₀ hc₀ hc₁ T hT hp hpr₀
    (hμ p r₀ (by exact_mod_cast hr))

open Classical in
/-- **The augmentation of an entry leaving a minimum** when `1` is the only unit of the
coefficients, as over `ZMod 2`. Let `T` represent classes `μ` of the continuation spaces relative to
their boundaries, `p` a critical point of index `0` of `f₀` and `r` a critical point of `f₁` with
`μ p r` a fundamental class. The augmentation of the entry of the continuation cocycle along `φ`
from `p` to `r` is `1` when the stable manifold of `r` for `X₁` contains `φ p`, and `0` otherwise:
in degree zero the continuation map along `φ` sends the minimum `p` to the minimum whose basin of
attraction contains `φ p`. -/
theorem loopChainAugmentation_morseContinuationCocycle_ν_eq_ite [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (hμ : IsFundamentalClassRel (μ p r)) :
    loopChainAugmentation Y y₀ R
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ ψ hφ
          T).ν p r) =
      if φ p ∈ hX₁.flow.stableSet r then 1 else 0 := by
  have hne := h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp
  split_ifs with hpr
  · exact isUnit_iff_eq_one.1 (h.isUnit_loopChainAugmentation_morseContinuationCocycle_ν h₀ h₁ hf₀
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T ψ hφ hT hp hpr hμ)
  · -- The continuation space from `p` to `r` is empty, so its chain vanishes.
    have : IsEmpty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :=
      not_nonempty_iff.1 fun h ↦ hpr (hne.1 h)
    rw [loopChainAugmentation_morseContinuationCocycle_ν, Subsingleton.elim (T.chain p r) 0]
    simp

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
