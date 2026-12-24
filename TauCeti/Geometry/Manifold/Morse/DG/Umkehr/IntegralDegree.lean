/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Continuous
public import TauCeti.Geometry.Manifold.Morse.Boundary.DualOrientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.DirectMap
import TauCeti.Geometry.Manifold.Degree.Continuous.RegularValue
import TauCeti.Geometry.Manifold.Morse.Boundary.DualOrientation.ExtremeIndex
import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.Signed
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Maxima
import TauCeti.Geometry.Manifold.RegularValue.Fibre

/-!
# The direct map after the Umkehr map is the integral degree

Let `φ : M → M'` be a map of class `C¹` between closed manifolds of the same dimension `n`, oriented
by `oM` and `oM'`, with `M'` connected, carrying Morse functions `f₀` and `f₁` with Morse–Smale
adapted pseudo-gradients `X₀` and `X₁`, and let `φ` be Morse–Smale both for `(X₀, X₁)` and for
`(-X₀, -X₁)`. Let `𝔬₀` and `𝔬₁` orient the unstable manifolds of `X₀` and `X₁`
(`TauCeti.MorseOrientation`). This file proves that over any commutative ring `R`, for every DG
local system `𝓕`,

`φ_* φ_! = deg(φ) · Id`

on DG Morse homology, where `deg(φ)` is the mapping degree of `φ` for `oM` and `oM'`
(`TauCeti.continuousDegree`), and that the composite is chain homotopic to `deg(φ) · Id`. In the
namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, like the lemmas named below without a
namespace, the formula is
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul`.
This is Proposition 10.6.1 of Barraud, Damian, Humilière and Oancea for oriented manifolds. Over a
ring whose only unit is `1` the signs disappear, and
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul` is the formula there,
with no orientation.

**Signs.** The Umkehr map `φ_!` is built from a continuation chain system `T` along `φ` for
`(X₀, X₁)`, the direct map `φ_*` from a continuation chain system `T'` along `φ` for `(-X₀, -X₁)`,
and the DG Morse complex of `-f₁` with coefficients in the loop chains is a Brown model through a
cell chain system `Γ` on the Latour cells of `-f₁`. The `0`-chains of these systems count rigid
configurations and points, and the formula needs them to carry the signs of the orientations at the
extrema. Write `ε` for the augmentation of `0`-chains.

* `T` is *signed at the maxima*: a configuration from `p` to a critical point `r` of index `n` of
  `f₁` is a point `x` of the unstable manifold of `p` with `φ x = r`. When `p` has index `n`, it
  has the sign `σ(p) σ(r) sign(d_x φ)`, where `σ` is the fundamental sign
  (`TauCeti.IsAdaptedPseudoGradient.fundamentalSign`), comparing the orientation of the unstable
  manifold, open in this case, with that of the manifold, and `sign(d_x φ)` is the orientation sign
  (`TauCeti.Manifold.Orientation.orientationSign`). This is the sign of `d_x φ` for the
  orientations of the unstable manifolds.
* `T'` is signed at the minima of `-f₀`, and `Γ` at those of `-f₁`, for the dual orientation data
  (`TauCeti.MorseOrientation.dual`), by the products of the augmentation signs and by the
  augmentation signs, as in `augment_chain_eq_sum_augment_mul_of_augmentationSign`.

These are hypotheses on the chain systems. Along the identity of `M`, a continuation chain system
whose `0`-chains count every rigid configuration with the sign of its end
(`TauCeti.IsAdaptedPseudoGradient.pairSign`) is signed at the maxima
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.zeroEquiv_chain_eq_fundamentalSign_mul_of_pairSign`).

**The proof** counts the configurations at the maxima. The condition on augmentations
that gives `φ_* φ_! = r · Id`
(`TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`)
reduces to `∑ x, ε(T(x, z)) σ(x) = r σ(z)`, over the maxima `x` of `f₀`, for every maximum `z` of
`f₁`, since the augmentation signs of the dual orientation data are the fundamental signs. The
configurations into `z` are the points of the fibre `φ⁻¹ {z}`, so the left side is `σ(z)` times the
signed count of this fibre (`sum_augment_chain_mul_fundamentalSign_eq`), which is the degree of `φ`
because `z` is a regular value
(`TauCeti.continuousDegree_eq_degreeAtRegularValue_of_isRegularValue`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleMap.sum_augment_chain_mul_fundamentalSign_eq`: weighted by the fundamental signs of
  `f₀`, the augmentations into a maximum `r` of `f₁` add up to the fundamental sign of `r` times
  the signed count of the fibre over `r`.
* `IsMorseSmaleMap.sum_augment_mul_augment_mul_augment_chain_eq_continuousDegree_mul`: signed chain
  systems satisfy the condition on augmentations with the degree of `φ` as the scalar.
* In the namespace `IsMorseSmaleMap`,
  `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_continuousDegree_smul_id`:
  `φ_* φ_!` is chain homotopic to `deg(φ) · Id`.
* In the namespace `IsMorseSmaleMap`,
  `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul`:
  `φ_* φ_! = deg(φ) · Id` on DG Morse homology.
* `IsMorseSmalePair.zeroEquiv_chain_eq_fundamentalSign_mul_of_pairSign`: along the identity, the
  systems signed by the signs of their ends are signed at the maxima.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree of a map between oriented manifolds).
-/

public section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

namespace IsMorseSmaleMap

/-! ### The signed count of the configurations into a maximum -/

section Count

variable {ι : Type} {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) {c₀ c₁ : ι → ℝ}
  {hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x}
  {hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x}
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
  (oM' : Manifold.Orientation 𝓘(ℝ, E') M' (Fin (finrank ℝ E')))
  (hdim : finrank ℝ E = finrank ℝ E')

include h h₀ h₁ hf₀ hφ in
/-- **The signed configurations into a maximum count its fibre with signs.** Let `φ` be a
Morse–Smale map of class `C¹` between closed manifolds of the same dimension `n`, oriented by `oM`
and `oM'`, and let `r` be a critical point of `f₁` of index `n`. Let the `0`-chains of the
continuation chain system `T` along `φ` give every configuration from `p` to `r`, ending at `x` in
`M`, the product `σ(p) σ(r) sign(d_x φ)` of the fundamental signs of its ends and of the
orientation sign of `φ` at `x`. Then `∑ p, ε(T(p, r)) σ(p)` is `σ(r)` times the signed count of the
fibre `φ⁻¹ {r}`, where `ε` is the augmentation: the configurations into `r` are the points of this
fibre. -/
theorem sum_augment_chain_mul_fundamentalSign_eq {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E')
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀)
      (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) v =
        (hX₀.fundamentalSign 𝔬₀ oM p * hX₁.fundamentalSign 𝔬₁ oM' r *
          (oM.reindex (finCongr hdim)).orientationSign oM' φ (v.val.1.val.1 : M) : ℤ)) :
    ∑ p, NormalizedCubicalChain.augment _ R (T.chain p r 0) * hX₀.fundamentalSign 𝔬₀ oM p =
      (hX₁.fundamentalSign 𝔬₁ oM' r *
        degreeAtRegularValue (oM.reindex (finCongr hdim)) oM' φ r : ℤ) := by
  have hfin : (φ ⁻¹' {(r : M')}).Finite :=
    (h.isRegularValue_of_manifoldMorseIndex_eq_finrank r.property hr).finite_preimage hdim
      φ.continuous
  -- The right side is the sum over the fibre of the signs `σ(r) sign(d_x φ)`.
  rw [degreeAtRegularValue_eq_sum_of_finite hfin, Finset.mul_sum, Int.cast_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← h.sum_finsum_morseContinuationSpace_eq_finsum_mem_preimage_singleton h₀ h₁ hf₀ hφ hdim hr
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hφ
    (manifoldMorseIndex_le_finrank.trans (hdim.trans hr.symm).le : _ ≤ manifoldMorseIndex _ f₁ r)
    (p := p)
  have := Fintype.ofFinite (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
  rw [NormalizedCubicalChain.augment_eq_sum_zeroEquiv, Finsupp.sum_fintype _ _ fun _ ↦ rfl,
    finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  -- A configuration into `r` starts at a critical point of index `n`, whose sign squares to `1`.
  have hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E :=
    manifoldMorseIndex_le_finrank.antisymm (hdim.trans_le (hr.symm.trans_le
      (h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ ⟨v⟩)))
  have hsq := fundamentalSign_mul_self (hX := hX₀) (𝔬 := 𝔬₀) (oM := oM) (R := R) hp
  rw [hT p v]
  push_cast
  linear_combination (hX₁.fundamentalSign 𝔬₁ oM' r *
    (oM.reindex (finCongr hdim)).orientationSign oM' φ (v.val.1.val.1 : M) : R) * hsq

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
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
  (oM' : Manifold.Orientation 𝓘(ℝ, E') M' (Fin (finrank ℝ E')))
  (hdim : finrank ℝ E = finrank ℝ E')
  (hT : ∀ r : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E' →
    ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) v =
        (hX₀.fundamentalSign 𝔬₀ oM p * hX₁.fundamentalSign 𝔬₁ oM' r *
          (oM.reindex (finCongr hdim)).orientationSign oM' φ (v.val.1.val.1 : M) : ℤ))
  (hT' : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x = 0 →
    ∀ (w : criticalPoints 𝓘(ℝ, E') (-f₁))
      (v : (hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x w),
      NormalizedCubicalChain.zeroEquiv _ R (T'.chain x w 0) v =
        ((𝔬₀.dual hX₀ hf₀ oM).augmentationSign x *
          (𝔬₁.dual hX₁ hf₁ oM').augmentationSign w : ℤ))
  (hΓ : ∀ w : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) w = 0 →
    NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      ((𝔬₁.dual hX₁ hf₁ oM').augmentationSign w : R))
  [ConnectedSpace M']

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include h h₀ h₁ h' hφ hT hT' hΓ in
/-- **Signed chain systems scale the augmentations at the maxima by the degree.** Let `φ` be a map
of class `C¹` between closed manifolds of the same dimension, oriented by `oM` and `oM'`, with
connected target, Morse–Smale for `(X₀, X₁)` and for `(-X₀, -X₁)`, and let `𝔬₀` and `𝔬₁` be
orientation data for `X₀` and `X₁`. Let the continuation chain system `T` along `φ` for `(X₀, X₁)`
be signed at the maxima by the fundamental signs and the orientation signs of `φ`, the continuation
chain system `T'` along `φ` for `(-X₀, -X₁)` at the minima by the augmentation signs of the dual
orientation data, and let the chains of `Γ` at the minima of `-f₁` have these signs as
augmentations. Then at every critical point `z` of index `0` of `-f₁`,
`∑ w, (∑ x, ε(T(x, z)) ε(T'(x, w))) ε(Γ(w)) = deg(φ) ε(Γ(z))`, the condition of
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`. -/
theorem sum_augment_mul_augment_mul_augment_chain_eq_continuousDegree_mul
    (z : criticalPoints 𝓘(ℝ, E') (-f₁)) (hz : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0) :
    ∑ w, (∑ x, NormalizedCubicalChain.augment _ R
        (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
          NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
        NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      (continuousDegree (oM.reindex (finCongr hdim)) oM' φ : R) *
        NormalizedCubicalChain.augment _ R (Γ.chain z 0) := by
  -- The critical point `z` of index `0` of `-f₁` is a maximum of `f₁`, a regular value of `φ`.
  have hz' : manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg z) =
      finrank ℝ E' :=
    (hf₁.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg z).property
      (zero_add _)).mp hz
  rw [h.sum_augment_mul_augment_mul_augment_chain_eq_sum h₀ h₁ hf₀ hf₁ hc₀ hc₁ T T' Γ hdim
      (fun x hx ↦ h'.sum_augment_chain_mul_augment_chain_eq_augmentationSign (h₀.neg hf₀)
        (h₁.neg hf₁) hf₀.neg T' (𝔬₀.dual hX₀ hf₀ oM) (𝔬₁.dual hX₁ hf₁ oM') hT' Γ hΓ hx) hz,
    hΓ z hz, continuousDegree_eq_degreeAtRegularValue_of_isRegularValue _ _
      (h.isRegularValue_of_manifoldMorseIndex_eq_finrank
        (Set.equivOfEq criticalPoints_neg z).property hz')]
  simp_rw [MorseOrientation.augmentationSign_dual]
  -- The sum over the critical points of `-f₀` is the sum over those of `f₀`.
  rw [Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _
      (fun p ↦ NormalizedCubicalChain.augment _ R
        (T.chain p (Set.equivOfEq criticalPoints_neg z) 0) * (hX₀.fundamentalSign 𝔬₀ oM p : R))
      fun _ ↦ rfl,
    h.sum_augment_chain_mul_fundamentalSign_eq h₀ h₁ hf₀ hφ T 𝔬₀ 𝔬₁ oM oM' hdim hz' (hT _ hz'),
    Int.cast_mul, mul_comm]

include h h' hφ hT hT' hΓ K Γ hε in
/-- **The direct map after the Umkehr map is homotopic to the degree.** Let `φ : M → M'` be a map
of class `C¹` between closed manifolds of the same dimension, oriented by `oM` and `oM'`, with `M'`
connected, which is Morse–Smale for `(X₀, X₁)` and for `(-X₀, -X₁)`, and let `R` be any commutative
ring, such as `ℤ`. Let the DG Morse complex of `-f₁` with coefficients in the loop chains be a Brown
model, through a cell chain system `Γ` on its Latour cells, and let the chain systems be signed at
the extrema by orientation data `𝔬₀` and `𝔬₁`: `T` at the maxima, by the fundamental signs and the
orientation signs of `φ`, and `T'` and `Γ` at the minima of `-f₀` and `-f₁`, by the augmentation
signs of the dual orientation data. Then, for every DG local system `𝓕`, the Umkehr map `φ_!` built
from `T`, followed by the direct map `φ_*` built from `T'`, is chain homotopic to multiplication by
the mapping degree of `φ`. -/
theorem
    nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_continuousDegree_smul_id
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
      ((continuousDegree (oM.reindex (finCongr hdim)) oM' φ : R) • 𝟙 _)) :=
  nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
    hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε hdim _
    (sum_augment_mul_augment_mul_augment_chain_eq_continuousDegree_mul h h₀ h₁ hf₀ hf₁ h' hφ hc₀
      hc₁ T T' Γ 𝔬₀ 𝔬₁ oM oM' hdim hT hT' hΓ) 𝓕

include h h' hφ hT hT' hΓ K Γ hε in
/-- **The direct map after the Umkehr map is the degree**, `φ_* φ_! = deg(φ) · Id`. Under the
hypotheses of
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_continuousDegree_smul_id`
(a map `φ` of class `C¹`, Morse–Smale for `(X₀, X₁)` and for `(-X₀, -X₁)`, between closed oriented
manifolds of the same dimension with connected target, and chain systems signed at the extrema by
orientation data), over any commutative ring and in every degree of DG Morse homology, the Umkehr
map `φ_!` followed by the direct map `φ_*` is multiplication by the mapping degree of `φ`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul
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
      (continuousDegree (oM.reindex (finCongr hdim)) oM' φ : R) • 𝟙 _ :=
  homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq
    hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε hdim _
    (sum_augment_mul_augment_mul_augment_chain_eq_continuousDegree_mul h h₀ h₁ hf₀ hf₁ h' hφ hc₀
      hc₁ T T' Γ 𝔬₀ 𝔬₁ oM oM' hdim hT hT' hΓ) 𝓕 k

end Main

end IsMorseSmaleMap

/-! ### Signs at the maxima along the identity -/

namespace IsMorseSmalePair

variable {ι : Type} {f₁ : M → ℝ} {X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h : hX₀.IsMorseSmalePair hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ}
  {hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x}
  {hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x}
  {R : Type} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))

include h h₀ h₁ hf₀

/-- **Continuation chain systems signed by the ends are signed at the maxima.** Let `T` be a
continuation chain system along the identity of `M`, oriented by `oM`, with coefficients in any
commutative ring, whose `0`-chains into the critical points of top index of `f₁` give every
configuration the sign of its end for the orientation data `𝔬₀` and `𝔬₁`
(`TauCeti.IsAdaptedPseudoGradient.pairSign`). Then the `0`-chain into a critical point `r` of top
index gives every configuration from `p` the product of the fundamental signs of `p` and `r` and of
the orientation sign of the identity, which is `1`: both unstable manifolds are open in `M`. This
is the hypothesis on `T` of
`IsMorseSmaleMap.homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul`
along the identity. -/
theorem zeroEquiv_chain_eq_fundamentalSign_mul_of_pairSign
    {r : criticalPoints 𝓘(ℝ, E) f₁} (hr : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = finrank ℝ E)
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀)
      (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
      (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ p r),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) v =
        (hX₀.pairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart r) (𝔬₀.orientation p) (𝔬₁.orientation r) hpr
          (v.val.1.val.1 : M) : R))
    (p : criticalPoints 𝓘(ℝ, E) f₀)
    (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ p r) :
    NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) v =
      (hX₀.fundamentalSign 𝔬₀ oM p * hX₁.fundamentalSign 𝔬₁ oM r *
        (oM.reindex (finCongr rfl)).orientationSign oM (ContinuousMap.id M)
          (v.val.1.val.1 : M) : ℤ) := by
  have hid : IsMorseSmaleMap hX₀ hX₁ (ContinuousMap.id M) := isMorseSmaleMap_id_iff.2 h
  -- The configuration `v` starts at a critical point of top index as well, and ends at `r`.
  have hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E :=
    manifoldMorseIndex_le_finrank.antisymm (hr.symm.trans_le
      (hid.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ ⟨v⟩))
  obtain ⟨Φ, hΦ⟩ :=
    hid.exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton
      h₀ h₁ hf₀ rfl hr (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (p := p)
  have hv : (v.val.1.val.1 : M) = r := (hΦ v).symm.trans (Φ v).property.2
  have hrp : (r : M) ∈ hX₀.flow.unstableSet p := hv ▸ hΦ v ▸ (Φ v).property.1
  rw [hT p (hp.trans hr.symm) v, hv, pairSign_of_morseIndex_eq_finrank 𝔬₀ 𝔬₁ hf₀ oM hp hr hrp,
    finCongr_refl, Manifold.Orientation.reindex_refl, ContinuousMap.coe_id,
    Manifold.Orientation.orientationSign_id, mul_one]

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
