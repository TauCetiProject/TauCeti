/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Map
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Opposite

/-!
# The continuation cocycle of `-f`

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them, and twisting chain systems `S₀` and `S₁` on their
trajectory spaces. A continuation chain system `T` from `S₀` to `S₁` on the continuation spaces
along the identity of `M` gives the continuation cocycle `ν` from the Barraud–Cornea cocycle of
`S₀` to that of `S₁` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`), whose
continuation map compares the DG Morse complexes of `f₀` and of `f₁`.

Read backwards, the continuation configurations of `(X₀, X₁)` from `x` to `y` are those of
`(-X₁, -X₀)` from `y` to `x`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceNegHomeomorph`), compatibly with the
composition maps, whose two kinds are exchanged. So the reversed continuation chain system of `T`
(`TauCeti.ContinuationChainSystem.reverse`), carried along these homeomorphisms
(`TauCeti.ContinuationChainSystem.map`), is a continuation chain system from the backward reading
of `S₁` to that of `S₀` (`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystem`), on the
continuation spaces of `(-X₁, -X₀)`
(`TauCeti.IsAdaptedPseudoGradient.negContinuationChainSystem`).

The Moore loop of a configuration read backwards is the reversed loop
(`morseContinuationEvaluation_neg_comp_morseContinuationSpaceNegHomeomorph`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). Hence the continuation cocycle of `negContinuationChainSystem T`
is the transpose `νᵀ` of the continuation cocycle of `T` (`TauCeti.ContinuationCocycle.transpose`),
carried from the graded opposite of `C_*(Ω_{y₀} Y)` to `C_*(Ω_{y₀} Y)` by the reversal of loops
(`TauCeti.loopChainOpReversal`)
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle_negContinuationChainSystem_ν`). Its
source and target are the Barraud–Cornea cocycles of `-f₁` and `-f₀`, which are the transposed
cocycles of `f₁` and `f₀` read through the same reversal
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem_m`).

When `S₀` and `S₁` are graded by the Morse index, moving both gradings of the backward reading by
the dimension of `M` (`TauCeti.ContinuationChainSystem.regrade`) gives a continuation chain system
between the twisting chain systems of `-f₁` and `-f₀` graded by their Morse indices
(`TauCeti.IsAdaptedPseudoGradient.negMorseContinuationChainSystem`), from which the continuation map
of DG Morse complexes from `-f₁` to `-f₀` is built. Its comparison with the cochain continuation
map from `f₁` to `f₀` under Poincaré duality is in
`TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Continuation`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.negContinuationChainSystem`: the continuation chain system of
  `(-X₁, -X₀)` obtained by reading a continuation chain system of `(X₀, X₁)` backwards.
* `TauCeti.IsAdaptedPseudoGradient.negMorseContinuationChainSystem`: the same, graded by the Morse
  indices of `-f₁` and `-f₀`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.negContinuationChainSystem_chain`: its chains.
* `morseContinuationEvaluation_neg_comp_morseContinuationSpaceNegHomeomorph`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the loop of a configuration read backwards is the reversed
  loop.
* `TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle_negContinuationChainSystem_ν`: the
  continuation cocycle of `-f` is the transposed continuation cocycle of `f`, read through the
  reversal of loops.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*}
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The continuation chain system of `-f` -/

section ChainSystem

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))] {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ}
  {ind₁ : criticalPoints 𝓘(ℝ, E) f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- **The continuation chain system of `(-X₁, -X₀)` read off from one of `(X₀, X₁)`.** A
continuation chain system `T` from `S₀` to `S₁` on the continuation spaces of `(X₀, X₁)` along the
identity of `M`, read backwards: its reversal (`TauCeti.ContinuationChainSystem.reverse`), carried
along the homeomorphisms from the continuation spaces of `(X₀, X₁)` from `x` to `y` to those of
`(-X₁, -X₀)` from `y` to `x`, is a continuation chain system from the backward reading of `S₁` to
that of `S₀` on the continuation spaces of `(-X₁, -X₀)` on the levels `(-c₁, -c₀)`. -/
def negContinuationChainSystem
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁) :
    ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₁)) (z : criticalPoints 𝓘(ℝ, E) (-f₀)) ↦
        (hX₁.neg hf₁).morseContinuationSpaceSourceComp (.id M) (hX₀.neg hf₀) hf₀.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) (-f₁)) (y z : criticalPoints 𝓘(ℝ, E) (-f₀)) ↦
        (hX₁.neg hf₁).morseContinuationSpaceTargetComp (.id M) (hX₀.neg hf₀) hf₀.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
      (hX₁.negTwistingChainSystem hf₁ hc₁ S₁) (hX₀.negTwistingChainSystem hf₀ hc₀ S₀) :=
  -- `Set.equivOfEq` does not move the underlying points, so after reindexing along it the spaces
  -- and composition maps below are those of `(-X₁, -X₀)` up to unfolding it. The copy states the
  -- result between the backward readings of `S₁` and `S₀`, which have the same chains.
  ((T.reverse.map
      (κ₂ := fun (y w : criticalPoints 𝓘(ℝ, E) f₁) (x : criticalPoints 𝓘(ℝ, E) f₀) ↦
        (hX₁.neg hf₁).morseContinuationSpaceSourceComp (.id M) (hX₀.neg hf₀)
        hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Set.equivOfEq criticalPoints_neg.symm y) (Set.equivOfEq criticalPoints_neg.symm w) x)
      (κ₂' := fun (y : criticalPoints 𝓘(ℝ, E) f₁) (w x : criticalPoints 𝓘(ℝ, E) f₀) ↦
        (hX₁.neg hf₁).morseContinuationSpaceTargetComp (.id M) (hX₀.neg hf₀)
        hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀) y
        (Set.equivOfEq criticalPoints_neg.symm w) (Set.equivOfEq criticalPoints_neg.symm x))
      (fun (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ z y).toContinuousMap)
      (fun (w x : criticalPoints 𝓘(ℝ, E) f₀) ↦
        (hX₀.morseBrokenTrajectorySpaceNegHomeomorph hf₀ c₀ x w).toContinuousMap)
      (fun (y : criticalPoints 𝓘(ℝ, E) f₁) (x : criticalPoints 𝓘(ℝ, E) f₀) ↦
        (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ x y).toContinuousMap)
      (fun y z x v u ↦ hX₁.morseBrokenTrajectorySpaceNegHomeomorph_comp hf₁ hc₁ x z y (u, v))
      (fun y z x v u ↦ hX₀.morseBrokenTrajectorySpaceNegHomeomorph_comp hf₀ hc₀ x z y (u, v))
      (fun y w x u v ↦
        morseContinuationSpaceNegHomeomorph_morseContinuationSpaceTargetComp hc₁ x w y (v, u))
      (fun y w x u v ↦
        morseContinuationSpaceNegHomeomorph_morseContinuationSpaceSourceComp hc₀ x w y
          (v, u))).reindex
    (Set.equivOfEq criticalPoints_neg) (Set.equivOfEq criticalPoints_neg) (fun _ ↦ rfl)
    fun _ ↦ rfl).copy
    (TwistingChainSystem.ext fun _ _ ↦ by
      rw [negTwistingChainSystem_chain, TwistingChainSystem.reindex_chain]
      symm
      exact TwistingChainSystem.map_chain ..)
    (TwistingChainSystem.ext fun _ _ ↦ by
      rw [negTwistingChainSystem_chain, TwistingChainSystem.reindex_chain]
      symm
      exact TwistingChainSystem.map_chain ..)
    (fun x y ↦ cubicalChainSumMap R (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁
      (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)).toContinuousMap
      (T.reverse.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg y)))
    (funext₂ fun _ _ ↦ by
      symm
      exact (ContinuationChainSystem.reindex_chain ..).trans (ContinuationChainSystem.map_chain ..))

variable (T : ContinuationChainSystem
  (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
    hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
  (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
    hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- The chain of `negContinuationChainSystem` from `x` to `y` is the reversed chain of `T` from
`y` to `x`, carried to the continuation space of `(-X₁, -X₀)` from `x` to `y`. -/
@[simp]
theorem negContinuationChainSystem_chain (x : criticalPoints 𝓘(ℝ, E) (-f₁))
    (y : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    (hX₀.negContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T).chain x y =
      cubicalChainSumMap R (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁
          (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)).toContinuousMap
        (T.reverse.chain (Set.equivOfEq criticalPoints_neg x)
          (Set.equivOfEq criticalPoints_neg y)) :=
  congrFun₂ (ContinuationChainSystem.copy_chain ..) x y

end ChainSystem

/-! ### The continuation chain system of `-f` graded by the Morse index -/

section MorseIndex

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- **The continuation chain system of `(-X₁, -X₀)` graded by the Morse indices of `-f₁` and
`-f₀`.** For a continuation chain system `T` from `S₀` to `S₁`, graded by the Morse indices of `f₀`
and `f₁`, the backward reading `negContinuationChainSystem T` runs between twisting chain systems
graded by minus these indices. At every critical point the Morse indices of `f` and `-f` add up to
the dimension `n` of `M`, so moving both gradings by `n` (`TauCeti.ContinuationChainSystem.regrade`)
gives a continuation chain system from `negMorseTwistingChainSystem S₁` to
`negMorseTwistingChainSystem S₀`, of the kind the continuation map of DG Morse complexes from `-f₁`
to `-f₀` is built from. -/
def negMorseContinuationChainSystem
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁) :
    ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₁)) (z : criticalPoints 𝓘(ℝ, E) (-f₀)) ↦
        (hX₁.neg hf₁).morseContinuationSpaceSourceComp (.id M) (hX₀.neg hf₀) hf₀.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) (-f₁)) (y z : criticalPoints 𝓘(ℝ, E) (-f₀)) ↦
        (hX₁.neg hf₁).morseContinuationSpaceTargetComp (.id M) (hX₀.neg hf₀) hf₀.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) :=
  -- `negMorseTwistingChainSystem` is the regraded backward reading, but its body is not exposed;
  -- the copy states the result between the two systems, which have the same chains.
  ((hX₀.negContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T).regrade (Module.finrank ℝ E)
    hf₁.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank
    hf₀.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank).copy
    (TwistingChainSystem.ext fun _ _ ↦ by
      rw [negMorseTwistingChainSystem_chain, TwistingChainSystem.regrade_chain])
    (TwistingChainSystem.ext fun _ _ ↦ by
      rw [negMorseTwistingChainSystem_chain, TwistingChainSystem.regrade_chain])
    (hX₀.negContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T).chain
    (ContinuationChainSystem.regrade_chain ..).symm

/-- The chains of `negMorseContinuationChainSystem` are those of `negContinuationChainSystem`. -/
@[simp]
theorem negMorseContinuationChainSystem_chain
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁) :
    (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T).chain =
      (hX₀.negContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T).chain :=
  ContinuationChainSystem.copy_chain ..

end MorseIndex

/-! ### The continuation cocycle of `-f` -/

section Cocycle

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) [Countable ι] {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₁' : ∀ x y : criticalPoints 𝓘(ℝ, E) (-f₁),
    Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁)))
  (hdense₀' : ∀ x y : criticalPoints 𝓘(ℝ, E) (-f₀),
    Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀)))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (ContinuousMap.id M x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ x = y₀)
  (hθ₁' : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₁), θ (ContinuousMap.id M x) = y₀)
  (hθ₀' : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), θ x = y₀)

/-- **The loop of a continuation configuration read backwards is the reversed loop.** For critical
points `x` of `-f₁` and `y` of `-f₀`, the loop at `y₀` of the backward reading of a continuation
configuration `u` of `(X₀, X₁)` from `y` to `x`, a continuation configuration of `(-X₁, -X₀)` from
`x` to `y`, is the reversal of the loop of `u`. The critical points of `-f₀` and `-f₁` are those of
`f₀` and `f₁` (`TauCeti.criticalPoints_neg`), so the hypotheses on them are those on the critical
points of `f₀` and `f₁` (`TauCeti.Ioo_neg_apply_subset_closure_range_neg`). -/
theorem morseContinuationEvaluation_neg_comp_morseContinuationSpaceNegHomeomorph
    (x : criticalPoints 𝓘(ℝ, E) (-f₁)) (y : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    ((hX₁.neg hf₁).morseContinuationEvaluation (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
        hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) hdense₁' hdense₀' hθ₁' hθ₀' x y).comp
        (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁
          (equivOfEq criticalPoints_neg y) (equivOfEq criticalPoints_neg x)).toContinuousMap =
      MooreLoopSpace.symmHom.unopContinuousMap.comp
        (hX₀.morseContinuationEvaluation (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
          (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)) := by
  refine ContinuousMap.ext fun u ↦ MooreLoopSpace.ext ?_
  -- The left side is the loop of `(-X₁, -X₀)` at the backward reading of `u`; the continuation
  -- spaces at `x` and at `Set.equivOfEq criticalPoints_neg x` are the same, so this is a `refine`
  -- rather than a rewrite.
  refine ((hX₁.neg hf₁).toMoorePath_morseContinuationEvaluation (.id M) (hX₀.neg hf₀)
    (h₁.neg hf₁) (h₀.neg hf₀) hf₁.neg hf₀.neg _ _ _ _ _ _ x y _).trans ?_
  rw [ContinuousMap.comp_apply, ContinuousMonoidHom.unopContinuousMap_apply,
    MooreLoopSpace.symmHom_apply, MulOpposite.unop_op, MooreLoopSpace.toMoorePath_symm]
  refine (congrArg (MoorePath.map θ)
    (morseContinuationPath_morseContinuationSpaceNegHomeomorph h₀ h₁ hc₀ hc₁ hdense₀ hdense₁ _ _
      _ _ _ _ u)).trans ?_
  rw [MoorePath.map_symm]
  exact congrArg MoorePath.symm (hX₀.toMoorePath_morseContinuationEvaluation (.id M) hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ _ _ u).symm

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))] {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ}
  {ind₁ : criticalPoints 𝓘(ℝ, E) f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- **The continuation cocycle of `-f` is the transposed continuation cocycle of `f`.** For a
continuation chain system `T` on the continuation spaces of `(X₀, X₁)` along the identity, the
entry from `x` to `y` of the continuation cocycle of the continuation chain system
`negContinuationChainSystem T` of `(-X₁, -X₀)` is the entry from `x` to `y` of the transpose of the
continuation cocycle of `T`, carried from the graded opposite of `C_*(Ω_{y₀} Y)` to
`C_*(Ω_{y₀} Y)` by the reversal of loops. Both cocycles evaluate the trajectories of the first
function through `θ`. -/
theorem morseContinuationCocycle_negContinuationChainSystem_ν
    (hφ : ∀ x, θ (ContinuousMap.id M x) = θ x)
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (x : criticalPoints 𝓘(ℝ, E) (-f₁)) (y : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    ((hX₁.neg hf₁).morseContinuationCocycle (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
        hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) hdense₁' hdense₀' hθ₁' hθ₀' θ hφ
        (hX₀.negContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T)).ν x y =
      loopChainOpReversal Y y₀ R
        ((ContinuationCocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (hX₀.morseContinuationCocycle (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ θ
            hφ T)).ν (equivOfEq criticalPoints_neg x) (equivOfEq criticalPoints_neg y)) := by
  -- The chains of `negContinuationChainSystem T` live on the continuation spaces at the points of
  -- `-f₁` and `-f₀`, which `Set.equivOfEq` identifies with those at the points of `f₁` and `f₀`
  -- without moving them; the steps across this identification are `Eq.trans`.
  have hchain : (hX₀.negContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T).chain x y =
      (InternalGrading.quadraticExponent (ind₀ (Set.equivOfEq criticalPoints_neg y) -
        ind₁ (Set.equivOfEq criticalPoints_neg x))).negOnePow •
        cubicalChainSumMap R (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁
          (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)).toContinuousMap
          (cubicalChainSumReverse _ R
            (T.chain (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x))) :=
    (hX₀.negContinuationChainSystem_chain hX₁ hf₀ hf₁ hc₀ hc₁ T x y).trans
      (by rw [ContinuationChainSystem.reverse_chain, map_zsmul_unit])
  rw [morseContinuationCocycle_ν, ContinuationCocycle.transpose_ν, morseContinuationCocycle_ν,
    map_zsmul_unit, loopChainOpReversal_def, cubicalChainOpReverseDGAlgHom_op,
    unop_cubicalChainReverseDGAlgHom, ← cubicalChainSumMap_cubicalChainSumReverse]
  -- The loop of a configuration read backwards is the reversed loop.
  have key := morseContinuationEvaluation_neg_comp_morseContinuationSpaceNegHomeomorph hX₀ hX₁ h₀
    h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hdense₁' hdense₀' hθ₀ hθ₁ hθ₁' hθ₀' x y
  -- Across this identification, `rw` finds no pattern for `map_zsmul_unit`, so the chain of
  -- `negContinuationChainSystem T` is unfolded and its sign pulled out through `Eq.trans`.
  refine (congrArg _ hchain).trans <| (map_zsmul_unit _ _ _).trans <| congrArg (_ • ·) ?_
  -- Pushing forward along the backward reading and then along the loop map is pushing forward
  -- along their composite.
  refine (LinearMap.congr_fun (cubicalChainSumMap_comp _ _) _).symm.trans ?_
  rw [key, cubicalChainSumMap_comp, LinearMap.comp_apply]

end Cocycle

end IsAdaptedPseudoGradient

end TauCeti
