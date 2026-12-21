/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.DirectMap
import TauCeti.Geometry.Manifold.Degree.ModTwo
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Maxima
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing

/-!
# The direct map after the Umkehr map is the mod 2 degree

Let `φ : M → M'` be a map of class `C¹` between closed manifolds of the same dimension `n`, with
`M'` connected, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients
`X₀` and `X₁`, and let `φ` be Morse–Smale both for `(X₀, X₁)` and for `(-X₀, -X₁)`. Work over a
commutative ring `R` whose only unit is `1`, such as `ZMod 2`, with chains of fundamental classes:
a continuation chain system `T` along `φ` for `(X₀, X₁)`, from which the Umkehr map `φ_!` is built,
a continuation chain system `T'` along `φ` for `(-X₀, -X₁)`, from which the direct map `φ_*` is
built, and a cell chain system `Γ` on the Latour cells of `-f₁` through which the DG Morse complex
of `-f₁` with coefficients in the loop chains is a Brown model, all representing fundamental
classes. Let `d` be the degree of `φ` with coefficients in `R`, `φ_* [M] = d • [M']`. Then, for
every DG local system `𝓕`,

`φ_* φ_! = d · Id`

on DG Morse homology, and the composite is chain homotopic to `d · Id` (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, like the lemmas named below without a namespace,
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul`). This is Proposition
10.6.1 of Barraud, Damian, Humilière and Oancea over `𝔽₂`, with no orientation hypothesis.

The identity `φ_* φ_! = r · Id` is known once the chains of `T`, `T'` and `Γ` satisfy, at every
critical point `z` of index `0` of `-f₁`, a maximum of `f₁`,

`∑ w, (∑ x, ε(T(x, z)) ε(T'(x, w))) ε(Γ(w)) = r ε(Γ(z))`

(in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`). This
file proves it with `r = d`, from three counts of rigid configurations.

* **From a maximum of `f₀`.** For a critical point `x` of index `0` of `-f₀`, the half-trajectory
  of `-X₀` from `x` is constant, and `φ x` lies in the stable manifold for `-X₁` of exactly one
  critical point `w₀`, of index `0` for `-f₁`. So
  `∑ w, ε(T'(x, w)) ε(Γ(w)) = ε(T'(x, w₀)) ε(Γ(w₀))`, and both factors are `1` for chains of
  fundamental classes over `R` (`sum_augment_chain_mul_augment_chain_eq_one_of_isRepresenting`).
* **Into a maximum of `f₁`.** A representing continuation chain system gives every rigid
  configuration the coefficient `1`, so `ε(T(p, r))` is the number of configurations from `p` to
  `r` when `ind p ≤ ind r` (`augment_chain_eq_natCard_of_isRepresenting`). For `r` of top index
  these configurations, over all `p`, are the points of the fibre `φ⁻¹ {r}`
  (`sum_natCard_morseContinuationSpace_eq_natCard_preimage_singleton`), and `r` is a regular value
  of `φ`, so `∑ p, ε(T(p, r)) = #φ⁻¹ {r} = d` (`sum_augment_chain_eq_of_isRepresenting`).
* Only the maxima `x` of `f₀` have configurations into the maximum `z` of `f₁`, so the double sum
  is `∑ x, ε(T(x, z)) = d`, and `ε(Γ(z)) = 1`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `augment_chain_eq_natCard_of_isRepresenting`: a representing continuation chain system over a
  ring whose only unit is `1` counts the rigid configurations.
* `sum_augment_chain_eq_of_isRepresenting`: summed over the critical points of `f₀`, its
  augmentations into a maximum of `f₁` give the degree of `φ`.
* `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id`: `φ_* φ_!` is
  chain homotopic to `d · Id`.
* `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul`: `φ_* φ_! = d · Id`
  on DG Morse homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4 (the degree mod 2).
-/

public section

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
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

/-! ### Counting rigid configurations -/

section Count

variable {ι : Type} {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) {c₀ c₁ : ι → ℝ}
  {hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x}
  {hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x}
  {R : Type} [CommRing R] [Subsingleton Rˣ] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  (hT : T.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
  (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (μT x y))

include h h₀ h₁ hf₀ hφ hT hμT

/-- **Representing continuation chain systems count the rigid configurations.** Over a commutative
ring `R` whose only unit is `1`, such as `ZMod 2`, let the continuation chain system `T` along the
Morse–Smale map `φ` of class `C¹` represent fundamental classes of the continuation spaces. If
`ind p ≤ ind r`, the augmentation of the `0`-dimensional part of the chain `T(p, r)` is the number
of configurations from `p` to `r`: there are none if `ind p < ind r`, and in equal indices each
has the coefficient `1`. -/
theorem augment_chain_eq_natCard_of_isRepresenting {p : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    NormalizedCubicalChain.augment _ R (T.chain p r 0) =
      (Nat.card (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) : R) := by
  rcases hind.lt_or_eq with hlt | heq
  · -- The continuation space is empty, so its chain vanishes.
    have := h.isEmpty_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hlt
    rw [Subsingleton.elim (T.chain p r) 0, Nat.card_of_isEmpty]
    simp
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    -- Every configuration has the nonzero coefficient `1`, so the support is everything.
    have ha := h.zeroEquiv_chain_apply_eq_one_of_isRepresenting h₀ h₁ hf₀ hφ R hT heq
      (hμT p r (by exact_mod_cast heq.ge))
    have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hφ hind
    have hsupp : ((NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0)).support :
        Set (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)) = univ :=
      eq_univ_of_forall fun u ↦ by simp [ha u]
    rw [NormalizedCubicalChain.augment_eq_sum_zeroEquiv, ← ncard_univ, ← hsupp]
    simp [Finsupp.sum, ha]

variable [ConnectedSpace M'] (hdim : finrank ℝ E = finrank ℝ E')
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hμ : IsFundamentalClass μ)
  {ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hν : IsFundamentalClass ν)

include hdim hμ hν in
/-- **The configurations into a maximum count the mod 2 degree.** Over a commutative ring `R`
whose only unit is `1`, such as `ZMod 2`, let the continuation chain system `T` along the
Morse–Smale map `φ` of class `C¹`, between closed manifolds of the same dimension `n` with `M'`
connected, represent fundamental classes of the continuation spaces, and let `d` be the degree of
`φ` with coefficients in `R`, `φ_* μ = d • ν` for fundamental classes `μ` of `M` and `ν` of `M'`.
Then, for every critical point `r` of `f₁` of index `n`, `∑ p, ε(T(p, r)) = d`: the configurations
into `r` are the points of the fibre `φ⁻¹ {r}`, and `r` is a regular value of `φ`. -/
theorem sum_augment_chain_eq_of_isRepresenting {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hind : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E') {d : R}
    (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) (finrank ℝ E)).obj
        (ModuleCat.of R R)).map (TopCat.ofHom φ)).hom μ = d • ν) :
    ∑ p, NormalizedCubicalChain.augment _ R (T.chain p r 0) = d := by
  have hle (p : criticalPoints 𝓘(ℝ, E) f₀) :
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r :=
    manifoldMorseIndex_le_finrank.trans (hdim.trans hind.symm).le
  rw [Finset.sum_congr rfl fun p _ ↦
      h.augment_chain_eq_natCard_of_isRepresenting h₀ h₁ hf₀ hφ hT hμT (hle p),
    ← Nat.cast_sum, h.sum_natCard_morseContinuationSpace_eq_natCard_preimage_singleton h₀ h₁ hf₀ hφ
      hdim hind, Nat.card_coe_set_eq]
  -- The maximum `r` is a regular value of `φ`, so the number of its preimages is the degree.
  refine (IsFundamentalClass.existsUnique_eq_smul hdim.symm hν _).unique ?_ hd
  exact IsRegularValue.singularHomologyMap_eq_ncard_smul rfl hdim.symm R hφ
    (h.isRegularValue_of_manifoldMorseIndex_eq_finrank r.property hind) hμ hν

end Count

/-! ### The direct map after the Umkehr map -/

section Main

variable {ι : Type} [Countable ι] {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (h' : IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ)
  (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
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
  (K : Type)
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
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  (hT : T.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
  (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (μT x y))
  {μT' : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)),
    ((TopPair.ofSubset (X := TopCat.of
        ((hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x y))
      ((hX₀.neg hf₀).morseContinuationSpaceBoundary φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x
        y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') (-f₁) y).toNat}
  (hT' : T'.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      TopCat.of ((hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x y))
    (fun x y ↦ (hX₀.neg hf₀).morseContinuationSpaceBoundary φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁)
      x y) μT')
  (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)),
    (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x →
      IsFundamentalClassRel (μT' x y))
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
  [ConnectedSpace M'] (hdim : finrank ℝ E = finrank ℝ E')
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hμ : IsFundamentalClass μ)
  {ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hν : IsFundamentalClass ν) {d : R}
  (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) (finrank ℝ E)).obj
    (ModuleCat.of R R)).map (TopCat.ofHom φ)).hom μ = d • ν)

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include h h₀ h₁ hf₀ h' hφ hT hμT hT' hμT' hμΓ hΓ hdim hμ hν hd in
/-- The condition on augmentations of
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq` holds with
`r = d` for chains of fundamental classes over a ring whose only unit is `1`. -/
private theorem sum_sum_augment_chain_mul_augment_chain_mul_augment_chain_eq
    (z : criticalPoints 𝓘(ℝ, E') (-f₁)) (hz : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0) :
    ∑ w, (∑ x, NormalizedCubicalChain.augment _ R
        (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
          NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
        NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      d * NormalizedCubicalChain.augment _ R (Γ.chain z 0) := by
  -- The critical point `z` of index `0` of `-f₁` is a maximum of `f₁`.
  have hz' : manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg z) =
      finrank ℝ E' :=
    (hf₁.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg z).property
      (zero_add _)).mp hz
  rw [(h₁.neg hf₁).augment_chain_eq_one_of_isRepresenting hf₁.neg
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁) hμΓ hΓ hz, mul_one]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  -- From a maximum of `f₀`, the chains of `T'` followed by those of `Γ` have augmentation `1`;
  -- from the other critical points of `f₀` there is no configuration into the maximum `z`.
  have hx (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
      NormalizedCubicalChain.augment _ R
          (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
        ∑ w, NormalizedCubicalChain.augment _ R (T'.chain x w 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      NormalizedCubicalChain.augment _ R
          (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z)
            0) := by
    by_cases hx₀ : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x = 0
    · rw [h'.sum_augment_chain_mul_augment_chain_eq_one_of_isRepresenting (h₀.neg hf₀) (h₁.neg hf₁)
        hf₀.neg hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) T' Γ hT' hμT' hμΓ hΓ hx₀, mul_one]
    · have hlt : manifoldMorseIndex 𝓘(ℝ, E) f₀ (Set.equivOfEq criticalPoints_neg x) <
          manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg z) := by
        have := hf₀.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x
        omega
      have := h.isEmpty_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hlt
      rw [Subsingleton.elim (T.chain (Set.equivOfEq criticalPoints_neg x)
        (Set.equivOfEq criticalPoints_neg z)) 0]
      simp
  rw [Finset.sum_congr rfl fun x _ ↦ hx x]
  -- The sum over the critical points of `-f₀` is the sum over those of `f₀`.
  refine Eq.trans ?_
    (h.sum_augment_chain_eq_of_isRepresenting h₀ h₁ hf₀ hφ hT hμT hdim hμ hν hz' hd)
  exact Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun _ ↦ rfl

include h h₀ h₁ hf₀ h' hφ hT hμT hT' hμT' hμΓ hΓ hdim hμ hν hd K Γ hε in
/-- **The direct map after the Umkehr map is homotopic to the mod 2 degree.** Over a commutative
ring `R` whose only unit is `1`, such as `ZMod 2`, let `φ : M → M'` be a map of class `C¹` between
closed manifolds of the same dimension, with `M'` connected, which is Morse–Smale for `(X₀, X₁)`
and for `(-X₀, -X₁)`. Let the continuation chain systems `T` along `φ` for `(X₀, X₁)` and `T'`
along `φ` for `(-X₀, -X₁)` represent fundamental classes of the continuation spaces, and let the DG
Morse complex of `-f₁` with coefficients in the loop chains be a Brown model, through a cell chain
system `Γ` on its Latour cells which represents classes fundamental at the critical points of
index `0`. Let `d` be the degree of `φ` with coefficients in `R`, `φ_* μ = d • ν` for fundamental
classes `μ` of `M` and `ν` of `M'`. Then, for every DG local system `𝓕`, the Umkehr map `φ_!` built
from `T`, followed by the direct map `φ_*` built from `T'`, is chain homotopic to multiplication by
`d`. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id
    (𝓕 : DGLocalSystem Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((finrank ℝ E' : ℤ) - finrank ℝ E) (by rw [hdim, sub_self])).hom.app _ ≫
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
    (sum_sum_augment_chain_mul_augment_chain_mul_augment_chain_eq h h₀ h₁ hf₀ hf₁ h' hφ hc₀ hc₁ T
      T' Γ hT hμT hT' hμT' hμΓ hΓ hdim hμ hν hd) 𝓕

include h h₀ h₁ hf₀ h' hφ hT hμT hT' hμT' hμΓ hΓ hdim hμ hν hd K Γ hε in
/-- **The direct map after the Umkehr map is the mod 2 degree**, `φ_* φ_! = deg₂(φ) · Id`. Under
the hypotheses of
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id` (a coefficient
ring whose only unit is `1`, a map `φ` Morse–Smale for `(X₀, X₁)` and for `(-X₀, -X₁)` between
closed manifolds of the same dimension, and chains of fundamental classes), in every degree of DG
Morse homology, the Umkehr map `φ_!` followed by the direct map `φ_*` is multiplication by the
degree `d` of `φ` with coefficients in `R`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((finrank ℝ E' : ℤ) - finrank ℝ E) (by rw [hdim, sub_self])).hom.app _ ≫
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
    (sum_sum_augment_chain_mul_augment_chain_mul_augment_chain_eq h h₀ h₁ hf₀ hf₁ h' hφ hc₀ hc₁ T
      T' Γ hT hμT hT' hμT' hμΓ hΓ hdim hμ hν hd) 𝓕 k

end Main

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
