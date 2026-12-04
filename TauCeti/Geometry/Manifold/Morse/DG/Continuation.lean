/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ContinuationChainSystem
public import TauCeti.Geometry.Manifold.Morse.DG.CellEvaluation
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.ContinuationSpace

/-!
# The continuation cocycle of a change of Morse data

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
adapted pseudo-gradients `X₀` and `X₁`, and let `θ : M → Y` send every critical point of `f₀` and
of `f₁` to one point `y₀`. The Barraud–Cornea cocycles of twisting chain systems `S₀` and `S₁` on
the trajectory spaces of `X₀` and of `X₁` evaluate broken trajectories into the Moore loops at
`y₀` (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`). This file evaluates the spaces of
broken continuation trajectories between them the same way, and so carries a continuation chain
system on these spaces to a continuation cocycle between the two Barraud–Cornea cocycles.

A point of the continuation space `N(p, r)` from a critical point `p` of `f₀` to a critical point
`r` of `f₁` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is a broken half-trajectory
of `X₀` leaving `p` and a broken half-trajectory of `X₁` arriving at `r`, with the same end `e`.
The first runs along the Moore path of its Latour cell from `p` to `e`, parametrized by the values
of `f₀` (`TauCeti.IsAdaptedPseudoGradient.morseLatourPath`); the second, read as a broken
half-trajectory of `-X₁` leaving `r`, runs along a Moore path from `r` to `e` parametrized by the
values of `-f₁`, whose reversal runs from `e` to `r`. Their concatenation is the **Moore path of a
continuation configuration** (`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath`), from `p` to
`r`, and mapped by `θ` it is a Moore loop at `y₀`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation`).

This evaluation is multiplicative along the composition maps of the continuation spaces:

* breaking at the source, the loop of a broken trajectory of `X₀` from `x` to `y` followed by a
  configuration from `y` to `r` is the product of their loops
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation_morseContinuationSpaceSourceComp`),
  since the Latour paths concatenate along the composition maps of the Latour cells;
* breaking at the target, the loop of a configuration from `p` to `y` followed by a broken
  trajectory of `X₁` from `y` to `z` is the product of their loops
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation_morseContinuationSpaceTargetComp`),
  since a broken trajectory of `X₁` read backwards runs along the reversed Moore path
  (`TauCeti.IsAdaptedPseudoGradient.symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph`).

Hence the push-forwards of the chains of a continuation chain system `T` on the continuation spaces
form a continuation cocycle from the Barraud–Cornea cocycle of `S₀` to that of `S₁`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`), whose continuation map is a morphism
of DG Morse complexes `𝓕 ⊗ ⟨Crit f₀⟩ ⟶ 𝓕 ⊗ ⟨Crit f₁⟩` for every DG local system `𝓕` on `(Y, y₀)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseContinuationHom`). This is the continuation map of
Barraud, Damian, Humilière and Oancea comparing the DG Morse complexes of two choices of Morse data.
The continuation chain system is an input here, as the twisting chain systems are for the
Barraud–Cornea cocycles: this file does not construct fundamental chains of the continuation
spaces.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseContinuationPath`: the evaluation of the continuation space from `p` to `r` into the Moore
  paths of `M`.
* `morseContinuationEvaluation`: its image under `θ`, an evaluation into the Moore loops at `y₀`.
* `morseContinuationCocycle`: the continuation cocycle of push-forwards of a continuation chain
  system, between the Barraud–Cornea cocycles.
* `dgMorseContinuationHom`: its continuation map of DG Morse complexes.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseContinuationPath_morseContinuationSpaceSourceComp` and
  `morseContinuationPath_morseContinuationSpaceTargetComp`: the Moore paths concatenate along the
  composition maps.
* `morseContinuationEvaluation_morseContinuationSpaceSourceComp` and
  `morseContinuationEvaluation_morseContinuationSpaceTargetComp`: the evaluation into Moore loops
  is multiplicative along the composition maps.
* `morseContinuationCocycle_ν`: the entries of the continuation cocycle are the push-forwards of
  the chains of the continuation chain system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.10.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-! ### The evaluation into Moore paths -/

/-- **The Moore path of a continuation configuration.** A point of the continuation space from the
critical point `p` of `f₀` to the critical point `r` of `f₁` is a broken half-trajectory of `X₀`
leaving `p` and a broken half-trajectory of `-X₁` leaving `r`, with the same end. Its Moore path is
the Moore path of the first, parametrized by the values of `f₀`, followed by the reversal of the
Moore path of the second, parametrized by the values of `-f₁`: a Moore path from `p` to `r`. -/
def morseContinuationPath (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) :
    C(hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r, MoorePath M) where
  toFun u := (hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) u.val.1).trans
    ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (fun q ↦ Ioo_neg_neg_subset_closure_range_neg
        (hdense₁ (Set.equivOfEq criticalPoints_neg q) r)) u.val.2).symm
    (by rw [target_morseLatourPath, MoorePath.source_symm, target_morseLatourPath]
        exact mem_morseContinuationSpace.1 u.property)
  continuous_toFun := by
    refine Continuous.moorePath_trans ?_ ?_ _
    · exact (hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p)).continuous.comp
        (continuous_fst.comp continuous_subtypeVal)
    · exact ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun q ↦ Ioo_neg_neg_subset_closure_range_neg
          (hdense₁ (Set.equivOfEq criticalPoints_neg q) r))).continuous.comp
          (continuous_snd.comp continuous_subtypeVal) |>.moorePath_symm

/-- The Moore path of a continuation configuration is the Moore path of its half-trajectory of
`X₀`, followed by the reversal of the Moore path of its half-trajectory of `-X₁`. -/
theorem morseContinuationPath_apply (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₁) (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r) :
    hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u =
      (hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) u.val.1).trans
        ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun q ↦ Ioo_neg_neg_subset_closure_range_neg
            (hdense₁ (Set.equivOfEq criticalPoints_neg q) r)) u.val.2).symm
        (by rw [target_morseLatourPath, MoorePath.source_symm, target_morseLatourPath]
            exact mem_morseContinuationSpace.1 u.property) :=
  (rfl)

/-- The Moore path of a continuation configuration from `p` to `r` starts at `p`. -/
@[simp]
theorem source_morseContinuationPath (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₁) (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).source = p := by
  rw [morseContinuationPath_apply, MoorePath.source_trans, source_morseLatourPath]

/-- The Moore path of a continuation configuration from `p` to `r` ends at `r`. -/
@[simp]
theorem target_morseContinuationPath (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₁) (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).target = r := by
  rw [morseContinuationPath_apply, MoorePath.target_trans, MoorePath.target_symm,
    source_morseLatourPath]

/-- **The Moore paths of continuation configurations concatenate when breaking at the source**: the
Moore path of a broken trajectory of `X₀` from `x` to `y` followed by a configuration from `y` to
`r` is the Moore path of the trajectory, parametrized by the values of `f₀`, followed by that of
the configuration. -/
theorem morseContinuationPath_morseContinuationSpaceSourceComp (x y : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₁) (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ x r
        (hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y r (a, u)) =
      ((hX₀.morseLevelPath hf₀ (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (hdense₀ x y))).comp (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
          a).trans
        (hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ y r u)
        (by rw [ContinuousMap.comp_apply, target_morseLevelPath,
          source_morseContinuationPath]) := by
  simp only [morseContinuationPath_apply, coe_morseContinuationSpaceSourceComp_apply,
    hX₀.morseLatourPath_morseLatourCellComp hf₀ hc₀ hdense₀ a u.val.1 h₀]
  exact MoorePath.trans_assoc _ _ _ _ _

/-- **The Moore paths of continuation configurations concatenate when breaking at the target**:
the Moore path of a configuration from `p` to `y` followed by a broken trajectory of `X₁` from `y`
to `z` is the Moore path of the configuration followed by that of the trajectory, parametrized by
the values of `f₁`. The half-trajectory of `-X₁` of the composite starts with the trajectory read
backwards, whose Moore path is the reversal of that of the trajectory. -/
theorem morseContinuationPath_morseContinuationSpaceTargetComp (p : criticalPoints 𝓘(ℝ, E) f₀)
    (y z : criticalPoints 𝓘(ℝ, E) f₁) (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p z
        (hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ p y z (u, b)) =
      (hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p y u).trans
        ((hX₁.morseLevelPath hf₁ (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (hdense₁ y z))).comp (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
          b)
        (by rw [ContinuousMap.comp_apply, target_morseContinuationPath,
          source_morseLevelPath]) := by
  -- The Moore path of the half-trajectory of `-X₁` of the composite: the backward reading of `b`,
  -- then the half-trajectory of `u`.
  have key : (hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (fun q ↦ Ioo_neg_neg_subset_closure_range_neg
        (hdense₁ (Set.equivOfEq criticalPoints_neg q) z))
      ((hX₁.neg hf₁).morseLatourCellComp (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z b, u.val.2)) =
        ((hX₁.neg hf₁).morseLevelPath hf₁.neg (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (Ioo_neg_neg_subset_closure_range_neg (hdense₁ y z))) ⟨_,
            (hX₁.neg hf₁).morseBrokenTrajectorySpace_subset _ _
              (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z b).property⟩).trans
        ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun q ↦ Ioo_neg_neg_subset_closure_range_neg
            (hdense₁ (Set.equivOfEq criticalPoints_neg q) y)) u.val.2)
        (by rw [target_morseLevelPath, source_morseLatourPath]) :=
    (hX₁.neg hf₁).morseLatourPath_morseLatourCellComp hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (fun x y ↦ Ioo_neg_neg_subset_closure_range_neg
        (hdense₁ (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)))
      (x := Set.equivOfEq criticalPoints_neg.symm z) (q := Set.equivOfEq criticalPoints_neg.symm y)
      (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z b) u.val.2 (h₁.neg hf₁)
  simp only [morseContinuationPath_apply, coe_morseContinuationSpaceTargetComp_apply, key,
    MoorePath.symm_trans,
    symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph hX₁ hf₁ (hdense₁ y z) b]
  -- Both sides are now `A₀ ⋆ (γ⁻¹ ⋆ δ)`, up to the order of the concatenations.
  exact (MoorePath.trans_assoc _ _ _ _ _).symm

/-! ### The evaluation into Moore loops -/

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ x = y₀)

/-- **The evaluation of a continuation space into Moore loops.** The Moore path of a continuation
configuration from `p` to `r`, mapped by `θ`, which sends every critical point of `f₀` and of `f₁`
to `y₀`, is a Moore loop at `y₀`. -/
def morseContinuationEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₁) :
    C(hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r, MooreLoopSpace Y y₀) where
  toFun u := ⟨(hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).map θ,
    by rw [MoorePath.source_map, source_morseContinuationPath, hθ₀],
    by rw [MoorePath.target_map, target_morseContinuationPath, hθ₁]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map θ).comp
      (hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r).continuous

/-- The Moore loop of a continuation configuration is its Moore path mapped by `θ`. -/
@[simp]
theorem toMoorePath_morseContinuationEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₁) (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationEvaluation hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ p r
        u).toMoorePath =
      (hX₀.morseContinuationPath hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).map θ :=
  (rfl)

/-- **The evaluation into Moore loops is multiplicative when breaking at the source**: the loop of
a broken trajectory of `X₀` from `x` to `y` followed by a configuration from `y` to `r` is the
product of their loops. This is the hypothesis `hκ` of
`TauCeti.ContinuationChainSystem.continuationCocycle`. -/
theorem morseContinuationEvaluation_morseContinuationSpaceSourceComp
    (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseContinuationEvaluation hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x r
        (hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y r (a, u)) =
      (hX₀.morseLoopEvaluation hf₀ hdense₀ hθ₀ x y).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) a *
        hX₀.morseContinuationEvaluation hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ y r u :=
  MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_morseContinuationEvaluation,
      ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation,
      morseContinuationPath_morseContinuationSpaceSourceComp, MoorePath.map_trans]

/-- **The evaluation into Moore loops is multiplicative when breaking at the target**: the loop of
a configuration from `p` to `y` followed by a broken trajectory of `X₁` from `y` to `z` is the
product of their loops. This is the hypothesis `hκ'` of
`TauCeti.ContinuationChainSystem.continuationCocycle`. -/
theorem morseContinuationEvaluation_morseContinuationSpaceTargetComp
    (p : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁)
    (u : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseContinuationEvaluation hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ p z
        (hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ p y z (u, b)) =
      hX₀.morseContinuationEvaluation hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ p y u *
        (hX₁.morseLoopEvaluation hf₁ hdense₁ hθ₁ y z).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) b :=
  MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_morseContinuationEvaluation,
      ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation,
      morseContinuationPath_morseContinuationSpaceTargetComp, MoorePath.map_trans]

/-! ### The continuation cocycle -/

section Cocycle

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ}
  {ind₁ : criticalPoints 𝓘(ℝ, E) f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- **The continuation cocycle of a change of Morse data.** For a continuation chain system `T`
from `S₀` to `S₁` on the continuation spaces, with the composition maps breaking at the source and
at the target, the push-forwards of its chains along the evaluation into the Moore loops at `y₀`
form a continuation cocycle from the Barraud–Cornea cocycle of `S₀` to that of `S₁`. -/
def morseContinuationCocycle
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ x y z) S₀ S₁) :
    ContinuationCocycle (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀)
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁) :=
  let ν := T.continuationCocycle
    (hX₀.morseContinuationEvaluation hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁)
    (hX₀.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hθ₀ hc₀)
    (hX₁.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hθ₁ hc₁)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceSourceComp hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ₁)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ₁)
  { ν := ν.ν
    mem_graded := ν.mem_graded
    continuation := fun x y ↦ by
      simpa only [barraudCorneaCocycle_eq_twistingCocycle] using ν.continuation x y }

/-- The entries of the continuation cocycle of a change of Morse data are the push-forwards of the
chains of the continuation chain system along the evaluation into Moore loops. -/
@[simp]
theorem morseContinuationCocycle_ν
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) :
    (hX₀.morseContinuationCocycle hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T).ν x y =
      cubicalChainSumMap R
        (hX₀.morseContinuationEvaluation hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x y)
        (T.chain x y) :=
  ContinuationChainSystem.continuationCocycle_ν ..

end Cocycle

/-! ### The continuation map of DG Morse complexes -/

section Complex

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- **The continuation map of DG Morse complexes** of a continuation chain system `T` on the
continuation spaces, from the chain system `S₀` of `f₀` to the chain system `S₁` of `f₁`: the
continuation map `𝓕 ⊗ ⟨Crit f₀⟩ ⟶ 𝓕 ⊗ ⟨Crit f₁⟩` of the continuation cocycle of `T`, for a DG local
system `𝓕` on `(Y, y₀)`. -/
def dgMorseContinuationHom
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 ⟶ hX₁.dgMorseComplex hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 :=
  (hX₀.morseContinuationCocycle hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T).continuationHom
    𝓕.isDGRightModule

/-- The continuation map of DG Morse complexes is the continuation map of the continuation
cocycle. -/
theorem dgMorseContinuationHom_def
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 =
      (hX₀.morseContinuationCocycle hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        T).continuationHom 𝓕.isDGRightModule :=
  (rfl)

end Complex

end IsAdaptedPseudoGradient

end TauCeti
