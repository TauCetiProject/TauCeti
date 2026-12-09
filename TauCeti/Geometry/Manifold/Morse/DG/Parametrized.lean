/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Equivalence
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized

/-!
# The parametrized cocycle along a homotopy over the coefficient space

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale adapted pseudo-gradients `X₀` and `X₁`, let `Φ : [0, 1] × M → M'` be a homotopy, and
let `θ : M' → Y` send every critical point of `f₁` to `y₀`. The continuation maps of DG Morse
complexes along each map `Φ λ` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`)
come from continuation chain systems on the spaces of broken continuation trajectories along
`Φ λ`. The spaces of broken continuation trajectories along all the maps `Φ λ` at once
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`) carry the parametrized chain systems
(`TauCeti.ParametrizedChainSystem`) joining two such continuation chain systems at the ends
`λ = 0` and `λ = 1`. This file evaluates these spaces into the Moore loops at `y₀`, and so carries
a parametrized chain system to a parametrized cocycle, a chain homotopy between the two
continuation maps.

The two continuation cocycles must start from the same Barraud–Cornea cocycle on `M`, so the
broken trajectories of `X₀` must be evaluated the same way along `Φ 0` and along `Φ 1`. This holds
when the homotopy lies over `Y`: `θ (Φ (λ, x)) = ψ x` for a map `ψ : M → Y`, independent of `λ`,
which sends every critical point of `f₀` to `y₀`. A constant homotopy is one, and so is every
homotopy when `Y` is a point.

A configuration `(λ, a, b)` of the parametrized space from `p` to `r` is a broken half-trajectory
`a` of `X₀` leaving `p` and a broken half-trajectory `b` of `-X₁` leaving `r` such that `Φ λ` sends
the end of `a` to the end of `b`. Its Moore loop
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation`) is the Moore path of `a` mapped by
`ψ`, followed by the reversed Moore path of `b` mapped by `θ`. At the parameter `λ` this is the
Moore loop of the configuration `(a, b)` of the continuation space along `Φ λ`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceIncl`), and
the evaluation is multiplicative along the composition maps
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceSourceComp`,
`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceTargetComp`).

Hence the push-forwards of the chains of a parametrized chain system `η` between continuation
chain systems `T₀` along `Φ 0` and `T₁` along `Φ 1` form a parametrized cocycle
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedCocycle`) between the continuation cocycles of
`T₀` and of `T₁`, read through `ψ` on `M`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSliceCocycle`). Its homotopy
(`TauCeti.ParametrizedCocycle.homotopy`) is a chain homotopy between the continuation maps of DG
Morse complexes of `T₀` and of `T₁`, for every DG local system on `(Y, y₀)`. The entries of the
two ends are those of the continuation cocycles of `T₀` along `Φ 0` and of `T₁` along `Φ 1`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSliceCocycle_ν`); only their source, the
Barraud–Cornea cocycle of the trajectories of `X₀`, is read through `ψ` rather than through
`θ ∘ Φ 0` and `θ ∘ Φ 1`, which are the same map.

The parametrized chain system is an input here, as the continuation chain systems are for the
continuation maps: this file does not construct fundamental chains of the parametrized spaces.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseParametrizedEvaluation`: the evaluation of the parametrized space along `Φ` from `p` to `r`
  into the Moore loops at `y₀`.
* `morseParametrizedSliceCocycle`: the continuation cocycle of a continuation chain system along
  `Φ λ`, read through `ψ` on `M`.
* `morseParametrizedCocycle`: the parametrized cocycle of push-forwards of a parametrized chain
  system, between the continuation cocycles at the two ends.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseParametrizedEvaluation_morseParametrizedSpaceIncl`: at the parameter `λ`, the evaluation
  is that of the continuation space along `Φ λ`.
* `morseParametrizedEvaluation_morseParametrizedSpaceSourceComp` and
  `morseParametrizedEvaluation_morseParametrizedSpaceTargetComp`: the evaluation into Moore loops
  is multiplicative along the composition maps.
* `morseParametrizedSliceCocycle_ν`: the entries of the continuation cocycle at the parameter `λ`
  are the push-forwards of the chains along the evaluation of the continuation spaces along `Φ λ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.11.
-/

public section

noncomputable section

open CategoryTheory Set unitInterval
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
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

section Evaluation

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (Φ : C(I × M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {ψ : C(M, Y)} {y₀ : Y}
  (hΦ : ∀ t x, θ (Φ (t, x)) = ψ x) (hψ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

/-! ### The evaluation into Moore loops -/

/-- **The evaluation of a parametrized space into Moore loops.** A configuration `(λ, a, b)` of the
parametrized space along `Φ` from `p` to `r` is a broken half-trajectory `a` of `X₀` leaving `p`
and a broken half-trajectory `b` of `-X₁` leaving `r`, such that `Φ λ` sends the end of `a` to the
end of `b`. Its Moore loop is the Moore path of `a`, parametrized by the values of `f₀` and mapped
by `ψ`, followed by the reversed Moore path of `b`, parametrized by the values of `-f₁` and mapped
by `θ`; these meet since `θ ∘ Φ λ = ψ`. -/
def morseParametrizedEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    C(hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r, MooreLoopSpace Y y₀) where
  toFun w :=
    ⟨((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) w.val.2.1).map ψ).trans
      (((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) w.val.2.2).symm.map θ)
      (by
        rw [MoorePath.target_map, target_morseLatourPath, MoorePath.source_map,
          MoorePath.source_symm, target_morseLatourPath, ← hΦ w.val.1]
        exact congrArg θ (mem_morseParametrizedSpace.1 w.property)),
      by rw [MoorePath.source_trans, MoorePath.source_map, source_morseLatourPath, hψ],
      by rw [MoorePath.target_trans, MoorePath.target_map, MoorePath.target_symm,
        source_morseLatourPath, hθ₁]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <| by
    refine Continuous.moorePath_trans ?_ ?_ _
    · exact (MoorePath.continuous_map ψ).comp
        ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p)).continuous.comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)))
    · exact (MoorePath.continuous_map θ).comp
        (((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (Ioo_neg_apply_subset_closure_range_neg hdense₁ r)).continuous.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))).moorePath_symm

/-- The Moore loop of a configuration of a parametrized space is the Moore path of its
half-trajectory of `X₀` mapped by `ψ`, followed by the reversed Moore path of its half-trajectory
of `-X₁` mapped by `θ`. -/
@[simp]
theorem toMoorePath_morseParametrizedEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p r
        w).toMoorePath =
      ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) w.val.2.1).map ψ).trans
        (((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) w.val.2.2).symm.map θ)
        (by
          rw [MoorePath.target_map, target_morseLatourPath, MoorePath.source_map,
            MoorePath.source_symm, target_morseLatourPath, ← hΦ w.val.1]
          exact congrArg θ (mem_morseParametrizedSpace.1 w.property)) :=
  (rfl)

/-- **At the parameter `λ`, the evaluation of the parametrized space is that of the continuation
space along `Φ λ`**: the Moore loop of a continuation configuration along `Φ λ`, placed at `λ`, is
its Moore loop as a continuation configuration. -/
theorem morseParametrizedEvaluation_morseParametrizedSpaceIncl (t : I)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁)
    (u : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r) :
    hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p r
        (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r u) =
      hX₀.morseContinuationEvaluation (Φ.curry t) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ p r u := by
  have hθΦ : θ.comp (Φ.curry t) = ψ := ContinuousMap.ext (hΦ t)
  refine MooreLoopSpace.ext ?_
  rw [toMoorePath_morseContinuationEvaluation]
  simp only [toMoorePath_morseParametrizedEvaluation, morseContinuationPath_apply,
    coe_morseParametrizedSpaceIncl_apply, MoorePath.map_trans, MoorePath.map_map, hθΦ]

/-- **The evaluation into Moore loops is multiplicative when breaking at the source**: the loop of
a broken trajectory of `X₀` from `x` to `y`, evaluated through `ψ`, followed by a configuration
from `y` to `r` is the product of their loops. This is the hypothesis `hκH` of
`TauCeti.ParametrizedChainSystem.parametrizedCocycle`. -/
theorem morseParametrizedEvaluation_morseParametrizedSpaceSourceComp
    (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ x r
        (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y r (a, w)) =
      (hX₀.morseLoopEvaluation hf₀ hdense₀ hψ x y).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) a *
        hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ y r
          w :=
  MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_morseParametrizedEvaluation,
      ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation,
      coe_morseParametrizedSpaceSourceComp_apply,
      hX₀.morseLatourPath_morseLatourCellComp hf₀ hc₀ hdense₀ a w.val.2.1 h₀, MoorePath.map_trans]
    exact MoorePath.trans_assoc _ _ _ _ _

/-- **The evaluation into Moore loops is multiplicative when breaking at the target**: the loop of
a configuration from `p` to `y` followed by a broken trajectory of `X₁` from `y` to `z` is the
product of their loops. This is the hypothesis `hκH'` of
`TauCeti.ParametrizedChainSystem.parametrizedCocycle`. -/
theorem morseParametrizedEvaluation_morseParametrizedSpaceTargetComp
    (p : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p z
        (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y z (w, b)) =
      hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p y
          w *
        (hX₁.morseLoopEvaluation hf₁ hdense₁ hθ₁ y z).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) b := by
  -- Read both sides on the slice at the parameter of `w`, where the evaluation is that of the
  -- continuation space along `Φ λ`.
  let u : hX₀.morseContinuationSpace (Φ.curry w.val.1) hX₁ hf₁ c₀ c₁ p y :=
    ⟨w.val.2, mem_morseContinuationSpace.2
      ((Φ.curry_apply _ _).trans (mem_morseParametrizedSpace.1 w.property))⟩
  -- Placing `u` at the parameter of `w` gives back `w`: both are `(w.val.1, w.val.2)`.
  have hw : hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 p y u = w :=
    Subtype.ext (coe_morseParametrizedSpaceIncl_apply ..)
  have hcomp := hX₀.morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp Φ hX₁ hf₁ hc₁
    w.val.1 p y z u b
  rw [hw] at hcomp
  rw [← hcomp, morseParametrizedEvaluation_morseParametrizedSpaceIncl,
    morseContinuationEvaluation_morseContinuationSpaceTargetComp,
    ← morseParametrizedEvaluation_morseParametrizedSpaceIncl, hw]

/-! ### The parametrized cocycle -/

/-- The evaluation of the continuation space along `Φ λ` is multiplicative when breaking at the
source, with the broken trajectory of `X₀` evaluated through `ψ`: the hypothesis `hκ` of the
continuation cocycle at the parameter `λ`. -/
private theorem morseContinuationEvaluation_curry_morseContinuationSpaceSourceComp (t : I)
    (x z : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁)
    (u : hX₀.morseBrokenTrajectorySpace c₀ x z)
    (v : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ z y) :
    hX₀.morseContinuationEvaluation (Φ.curry t) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ x y
        (hX₀.morseContinuationSpaceSourceComp (Φ.curry t) hX₁ hf₁ hc₀ x z y (u, v)) =
      (hX₀.morseLoopEvaluation hf₀ hdense₀ hψ x z).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) u *
        hX₀.morseContinuationEvaluation (Φ.curry t) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ z y v := by
  rw [← morseParametrizedEvaluation_morseParametrizedSpaceIncl hX₀ Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hΦ hψ hθ₁,
    morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp,
    morseParametrizedEvaluation_morseParametrizedSpaceSourceComp,
    morseParametrizedEvaluation_morseParametrizedSpaceIncl]

section Cocycle

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ}
  {ind₁ : criticalPoints 𝓘(ℝ, E') f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- **The continuation cocycle at a parameter of the homotopy, read through `ψ`.** For a
continuation chain system `T` from `S₀` to `S₁` on the continuation spaces along `Φ λ`, the
push-forwards of its chains along the evaluation into the Moore loops at `y₀` form a continuation
cocycle from the Barraud–Cornea cocycle of `S₀`, evaluated through `ψ`, to that of `S₁`, evaluated
through `θ`. Its entries are those of the continuation cocycle of `T` along `Φ λ`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`), whose source evaluates the
trajectories of `X₀` through `θ ∘ Φ λ`, the same map as `ψ`; reading the source through `ψ` puts
the cocycles at all parameters between the same two twisting cocycles. -/
def morseParametrizedSliceCocycle (t : I)
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (Φ.curry t) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (Φ.curry t) hX₁ hf₁ hc₁ x y z) S₀ S₁) :
    ContinuationCocycle (hX₀.barraudCorneaCocycle hf₀ hdense₀ hψ hc₀ S₀)
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁) :=
  let ν := T.continuationCocycle
    (hX₀.morseContinuationEvaluation (Φ.curry t) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁)
    (hX₀.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hψ hc₀)
    (hX₁.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hθ₁ hc₁)
    (hX₀.morseContinuationEvaluation_curry_morseContinuationSpaceSourceComp Φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ t)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp (Φ.curry t) hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ _ hθ₁)
  { ν := ν.ν
    mem_graded := ν.mem_graded
    continuation := fun x y ↦ by
      simpa only [barraudCorneaCocycle_eq_twistingCocycle] using ν.continuation x y }

/-- The entries of the continuation cocycle at the parameter `λ` are the push-forwards of the
chains of the continuation chain system along the evaluation of the continuation spaces along
`Φ λ` into Moore loops. -/
@[simp]
theorem morseParametrizedSliceCocycle_ν (t : I)
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (Φ.curry t) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (Φ.curry t) hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseParametrizedSliceCocycle Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ t
        T).ν x y =
      cubicalChainSumMap R
        (hX₀.morseContinuationEvaluation (Φ.curry t) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ x y)
        (T.chain x y) :=
  ContinuationChainSystem.continuationCocycle_ν ..

variable
  {T₀ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  {T₁ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x y) T₀ T₁)

/-- **The parametrized cocycle along the homotopy `Φ`.** For a parametrized chain system `η` on
the parametrized spaces along `Φ`, between continuation chain systems `T₀` along `Φ 0` and `T₁`
along `Φ 1`, the push-forwards of its chains along the evaluation into Moore loops form a
parametrized cocycle between the continuation cocycles of `T₀` and of `T₁`. Its homotopy
(`TauCeti.ParametrizedCocycle.homotopy`) is a chain homotopy between their continuation maps of
DG Morse complexes, for every DG local system on `(Y, y₀)`. -/
def morseParametrizedCocycle :
    ParametrizedCocycle
      (hX₀.morseParametrizedSliceCocycle Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 0 T₀)
      (hX₀.morseParametrizedSliceCocycle Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 1
        T₁) :=
  let η' := η.parametrizedCocycle
    (hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁)
    (hX₀.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hψ hc₀)
    (hX₁.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hθ₁ hc₁)
    (hX₀.morseContinuationEvaluation_curry_morseContinuationSpaceSourceComp Φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 0)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ _ hθ₁)
    (hX₀.morseContinuationEvaluation_curry_morseContinuationSpaceSourceComp Φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 1)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ _ hθ₁)
    (fun x y ↦ ContinuousMap.ext (morseParametrizedEvaluation_morseParametrizedSpaceIncl hX₀ Φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 0 x y))
    (fun x y ↦ ContinuousMap.ext (morseParametrizedEvaluation_morseParametrizedSpaceIncl hX₀ Φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 1 x y))
    (hX₀.morseParametrizedEvaluation_morseParametrizedSpaceSourceComp Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hΦ hψ hθ₁)
    (hX₀.morseParametrizedEvaluation_morseParametrizedSpaceTargetComp Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hΦ hψ hθ₁)
  { h := η'.h
    mem_graded := η'.mem_graded
    parametrized := fun x y ↦ by
      simpa only [barraudCorneaCocycle_eq_twistingCocycle, morseParametrizedSliceCocycle_ν,
        ContinuationChainSystem.continuationCocycle_ν] using η'.parametrized x y }

/-- The entries of the parametrized cocycle along `Φ` are the push-forwards of the chains of the
parametrized chain system along the evaluation of the parametrized spaces into Moore loops. -/
@[simp]
theorem morseParametrizedCocycle_h
    (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseParametrizedCocycle Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ η).h x y =
      cubicalChainSumMap R
        (hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ x y)
        (η.chain x y) :=
  ParametrizedChainSystem.parametrizedCocycle_h ..

end Cocycle

end Evaluation

end IsAdaptedPseudoGradient

end TauCeti
