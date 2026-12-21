/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Degree
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.DirectMap

/-!
# The direct map after the Umkehr map is the mod 2 degree

Let `φ : M → M'` be a map of class `C¹` between closed manifolds of the same dimension `n`, with
`M'` connected, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients
`X₀` and `X₁`. The Umkehr map `φ_! : H_*(M'; 𝓕) → H_*(M; g^* 𝓕)` of DG Morse homology
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) is built from a continuation chain
system `T` along `φ` for `(X₀, X₁)`, and the direct map `φ_* : H_*(M; g^* 𝓕) → H_*(M'; 𝓕)`
between the same complexes (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`) from a
continuation chain system `T'` along `φ` for `(-X₀, -X₁)`. Barraud, Damian, Humilière and Oancea
prove `φ_* φ_! = d · Id` for a map of degree `d` (their Proposition 10.6.1), and over `𝔽₂`, with
no orientation hypothesis, `φ_* φ_! = deg₂(φ) · Id` by the same argument.

This file proves the second statement, over any commutative ring `R` whose only unit is `1`, such
as `ZMod 2`: if `T` and `T'` represent fundamental classes of the continuation spaces, the DG Morse
complex of `-f₁` with coefficients in the loop chains is a Brown model through a cell chain system
`Γ` on the Latour cells of `-f₁` representing classes fundamental at its minima, `f₀` has a single
maximum, and `φ_* [M] = d • [M']` in `Hₙ(M'; R)`, then `φ_* φ_!` is chain homotopic to
multiplication by `d`, and equal to it in every degree of DG Morse homology, for every DG local
system `𝓕`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul`).

The proof checks the condition on augmentations at the maxima of `f₁` under which `φ_* φ_!` is
multiplication by a scalar
(`TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`):
at every maximum `z` of `f₁`,

`∑ w, (∑ x, ε(T(x, z)) ε(T'(x, w))) ε(Γ(w)) = d ε(Γ(z))`.

* Only the maximum `p` of `f₀` contributes to the inner sum, since the chain `T(x, z)` has dimension
  `ind x - ind z`, which is negative unless `ind x = n`.
* The chains of `T'` leaving `p`, a minimum of `-f₀`, followed by the Latour cells of the minima
  of `-f₁`, have total augmentation `1`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.sum_augment_chain_mul_augment_chain_eq_one_of_isRepresenting`),
  and `ε(Γ(z)) = 1` since `z` is a minimum of `-f₁`.
* The continuation trajectories from `p` to `z` are the points of the fibre `φ⁻¹ {z}`, each counted
  with coefficient `1`, and `z` is a regular value of `φ`, so `ε(T(p, z))` is the mod 2 degree `d`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.augment_chain_eq_of_singularHomologyMap_eq_smul`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, over a coefficient ring whose
only unit is `1`:

* `sum_augment_mul_augment_mul_augment_chain_eq_mul`: the chains of fundamental classes satisfy the
  condition on augmentations at the maxima of `f₁`, with the mod 2 degree as the scalar.
* `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id`: `φ_* φ_!` is
  chain homotopic to multiplication by the mod 2 degree of `φ`.
* `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul`:
  `φ_* φ_! = deg₂(φ) · Id` in every degree of DG Morse homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 10 (Proposition 10.6.1).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4 (the degree mod 2).
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmaleMap

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] [ConnectedSpace M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  {ι : Type} [Countable ι] {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h : IsMorseSmaleMap hX₀ hX₁ φ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
  (h' : IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Subsingleton Rˣ] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  (Tm' : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₀)) (z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceSourceComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceTargetComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (K : Type*)
  (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  {νT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  (hT : T.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) νT)
  (hνT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (νT x y))
  {νT' : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)),
    ((TopPair.ofSubset
      (X := TopCat.of ((hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁)
        x y))
      ((hX₀.neg hf₀).morseContinuationSpaceBoundary φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁)
        x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') (-f₁) y).toNat}
  (hT' : T'.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      TopCat.of ((hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x y))
    (fun x y ↦ (hX₀.neg hf₀).morseContinuationSpaceBoundary φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁)
      x y) νT')
  (hνT' : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)),
    (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x →
      IsFundamentalClassRel (νT' x y))
  {μΓ : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁),
    ((TopPair.ofSubset (X := TopCat.of ((hX₁.neg hf₁).morseLatourCell (-c₁) x))
      ((hX₁.neg hf₁).morseLatourCellBoundary (-c₁) x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ).toNat}
  (hμΓ : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x = 0 →
    IsFundamentalClassRel (μΓ x))
  (hΓ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E') (-f₁) ↦
      TopCat.of ((hX₁.neg hf₁).morseLatourCell (-c₁) x))
    (fun x ↦ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) x) Γ μΓ)
  {p : criticalPoints 𝓘(ℝ, E) f₀}
  (hp : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E → x = p)
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E)
  (hdim : finrank ℝ E = finrank ℝ E')
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hμ : IsFundamentalClass μ)
  {ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hν : IsFundamentalClass ν)
  {d : R} (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) (finrank ℝ E)).obj
    (ModuleCat.of R R)).map (TopCat.ofHom φ)).hom μ = d • ν)

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include h hφ h₀ h₁ hf₀ h' hT hνT hT' hνT' hμΓ hΓ hp hmax hdim hμ hν hd in
/-- **The chains of fundamental classes scale the augmentations at the maxima by the mod 2
degree.** Over a coefficient ring whose only unit is `1`, such as `ZMod 2`, let `φ` be a map of
class `C¹` between closed manifolds of the same dimension, with connected target, Morse–Smale for
`(X₀, X₁)` and for `(-X₀, -X₁)`, and let `f₀` have a single maximum `p`. Let the continuation chain
systems `T` along `φ` for `(X₀, X₁)` and `T'` along `φ` for `(-X₀, -X₁)` represent fundamental
classes of the continuation spaces, the cell chain system `Γ` on the Latour cells of `-f₁`
represent classes fundamental at the minima of `-f₁`, and `φ_* μ = d • ν` for fundamental classes
`μ` of `M` and `ν` of `M'`. Then at every critical point `z` of index `0` of `-f₁`,
`∑ w, (∑ x, ε(T(x, z)) ε(T'(x, w))) ε(Γ(w)) = d ε(Γ(z))`, the condition of
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`. -/
theorem sum_augment_mul_augment_mul_augment_chain_eq_mul (z : criticalPoints 𝓘(ℝ, E') (-f₁))
    (hz : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0) :
    ∑ w, (∑ x, NormalizedCubicalChain.augment _ R
        (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
          NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
        NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      d * NormalizedCubicalChain.augment _ R (Γ.chain z 0) := by
  -- The maximum `p` of `f₀` is a minimum `p'` of `-f₀`, and `z` is a maximum of `f₁`.
  obtain ⟨p', rfl⟩ : ∃ p', Set.equivOfEq criticalPoints_neg p' = p :=
    ⟨_, Equiv.apply_symm_apply _ p⟩
  have hp' : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) p' = 0 :=
    (hf₀.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg p').property
      (zero_add _)).2 hmax
  have hz₁ : manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg z) =
      finrank ℝ E' :=
    (hf₁.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg z).property
      (zero_add _)).1 hz
  -- Only `p` contributes to the inner sum: the chain `T(x, z)` has dimension `ind x - ind z`,
  -- negative at every other critical point `x` of `f₀`, since there `ind x < n = ind z`.
  have hinner : ∀ w, ∑ x, NormalizedCubicalChain.augment _ R
        (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
          NormalizedCubicalChain.augment _ R (T'.chain x w 0) =
      NormalizedCubicalChain.augment _ R (T.chain (Set.equivOfEq criticalPoints_neg p')
          (Set.equivOfEq criticalPoints_neg z) 0) *
        NormalizedCubicalChain.augment _ R (T'.chain p' w 0) := fun w ↦ by
    refine Finset.sum_eq_single p' (fun x _ hx ↦ ?_) (by simp)
    have hlt : (manifoldMorseIndex 𝓘(ℝ, E) f₀ (Set.equivOfEq criticalPoints_neg x) : ℤ) <
        manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg z) := by
      have hle := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f₀)
        (x := (Set.equivOfEq criticalPoints_neg x : M))
      have hne : manifoldMorseIndex 𝓘(ℝ, E) f₀ (Set.equivOfEq criticalPoints_neg x) ≠
          finrank ℝ E := fun hx' ↦ hx ((Set.equivOfEq criticalPoints_neg).injective (hp _ hx'))
      rw [hz₁, ← hdim]
      omega
    rw [T.chain_eq_zero_of_lt hlt]
    simp
  simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
  -- The chains of `T'` leaving the minimum `p` of `-f₀`, followed by the Latour cells, give `1`.
  rw [h'.sum_augment_chain_mul_augment_chain_eq_one_of_isRepresenting (h₀.neg hf₀) (h₁.neg hf₁)
      hf₀.neg hf₁.neg _ _ T' Γ hT' hνT' hμΓ hΓ hp',
    (h₁.neg hf₁).augment_chain_eq_one_of_isRepresenting hf₁.neg _ hμΓ hΓ hz, mul_one, mul_one]
  -- The chain of `T` between the maxima counts the mod 2 degree.
  exact h.augment_chain_eq_of_singularHomologyMap_eq_smul hφ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hT hz₁ hdim
    hp hmax (hνT _ _ (by rw [hmax, hz₁, hdim])) hμ hν hd

include h hφ h' hT hνT hT' hνT' hμΓ hΓ hp hmax hdim hμ hν hd K Γ hε in
/-- **The direct map after the Umkehr map is homotopic to multiplication by the mod 2 degree.**
Over a coefficient ring whose only unit is `1`, such as `ZMod 2`, let `φ` be a map of class `C¹`
between closed manifolds of the same dimension, with connected target, Morse–Smale for `(X₀, X₁)`
and for `(-X₀, -X₁)`, and let `f₀` have a single maximum. Let the continuation chain systems `T`
along `φ` for `(X₀, X₁)` and `T'` along `φ` for `(-X₀, -X₁)` represent fundamental classes of the
continuation spaces, and let the DG Morse complex of `-f₁` with coefficients in the loop chains be
a Brown model, through a cell chain system `Γ` on its Latour cells representing classes
fundamental at its minima. If `φ_* μ = d • ν` for fundamental classes `μ` of `M` and `ν` of `M'`,
then for every DG local system `𝓕` the Umkehr map `φ_!` built from `T`, followed by the direct map
`φ_*` built from `T'`, is chain homotopic to multiplication by `d`. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id
    (𝓕 : DGLocalSystem Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hdim, sub_self])).hom.app _ ≫
      (hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕)
      (d • 𝟙 _)) :=
  nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
    hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε hdim d
    (sum_augment_mul_augment_mul_augment_chain_eq_mul h hφ h₀ h₁ hf₀ hf₁ h' hc₀ hc₁ T T' Γ hT hνT
      hT' hνT' hμΓ hΓ hp hmax hdim hμ hν hd) 𝓕

include h hφ h' hT hνT hT' hνT' hμΓ hΓ hp hmax hdim hμ hν hd K Γ hε in
/-- **`φ_* φ_! = deg₂(φ) · Id` in DG Morse homology.** Under the hypotheses of
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id` (a coefficient
ring whose only unit is `1`, chains of fundamental classes, a single maximum of `f₀` and
`φ_* μ = d • ν`), in every degree of DG Morse homology the Umkehr map `φ_!` built from `T`,
followed by the direct map `φ_*` built from `T'`, is multiplication by the mod 2 degree `d` of `φ`.
This is the mod 2 form of Proposition 10.6.1 of Barraud, Damian, Humilière and Oancea, which needs
no orientation of `M` or `M'`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hdim, sub_self])).hom.app _ ≫
      (hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕) k =
      d • 𝟙 _ :=
  homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq
    hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε hdim d
    (sum_augment_mul_augment_mul_augment_chain_eq_mul h hφ h₀ h₁ hf₀ hf₁ h' hc₀ hc₁ T T' Γ hT hνT
      hT' hνT' hμΓ hΓ hp hmax hdim hμ hν hd) 𝓕 k

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
