/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Cochain.OrientationHolonomy
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted.Degree
import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.Signed

/-!
# The direct map after the Umkehr map of an orientation-true map is the degree

Let `φ : M → M'` be a continuous map between closed manifolds of the same dimension `n`, with `M'`
connected, neither of them assumed orientable, and let `Φ` be an orientation-true lift of `φ`
(`TauCeti.Manifold.OrientationTrueLift`): a map of orientation double covers over `φ` which commutes
with the deck involutions. Let `f₀` and `f₁` be Morse functions on `M` and `M'` with Morse–Smale
adapted pseudo-gradients `X₀` and `X₁`, for which `φ` is Morse–Smale, both for `(X₀, X₁)` and for
`(-X₀, -X₁)`. This file proves that over any commutative ring `R`, for every DG local system `𝓕`,

`φ_* φ_! = deg(Φ) · Id`

on DG Morse homology, where `deg(Φ)` is the degree of the orientation-true lift
(`TauCeti.Manifold.OrientationTrueLift.degree`), and that the composite is chain homotopic to
`deg(Φ) · Id`. This is Proposition 10.6.1 of Barraud, Damian, Humilière and Oancea with the twists
by orientation local systems that nonorientable manifolds need. By
`TauCeti.IsAdaptedPseudoGradient.existsUnique_sum_morseHolonomyCount_eq_mul` the composite is
multiplication by one scalar for all `𝓕`, uniquely determined by a condition on augmentations; here
it is identified. For manifolds with orientations matched by `Φ` the degree of `Φ` is the mapping
degree (`TauCeti.Manifold.OrientationTrueLift.degree_eq_continuousDegree`).

**Signs.** The Umkehr map `φ_!` is built from a continuation chain system `T` along `φ` for
`(X₀, X₁)` and the orientation local system of `M'`, the direct map `φ_*` from a continuation chain
system `T'` along `φ` for `(-X₀, -X₁)`, and the DG Morse complex of `-f₁` with coefficients in the
loop chains is a Brown model through a cell chain system `Γ` on the Latour cells of `-f₁`. As in the
oriented case (`TauCeti.Geometry.Manifold.Morse.DG.Umkehr.IntegralDegree`) the `0`-chains of these
systems must carry the signs of orientations, and these are hypotheses on the chain systems. Fix
orientations `𝔬₀` and `𝔬₁` of the unstable manifolds and an orientation `o₁` of the tangent space of
`M'` at the base point. The maxima `p` of `f₀` and `r` of `f₁` have signs `ε₀(p)` and `ε₁(r)`
relative to `o₁`: the pulled back fundamental sign
(`TauCeti.IsAdaptedPseudoGradient.pullbackFundamentalSign`) and the twisted fundamental sign
(`TauCeti.IsAdaptedPseudoGradient.twistedFundamentalSign`).

* `T` gives a configuration between maxima `p` and `r`, which is a point `x` of `W^u(p)` with
  `φ x = r`, the sign of `d_x φ` for the orientations of the unstable manifolds
  (`TauCeti.IsAdaptedPseudoGradient.unstableCellSign`). No orientation of `M` or `M'` enters.
* `T'` gives every configuration from `p` to `r`, which are minima of `-f₀` and `-f₁`, the sign
  `ε₀(p) ε₁(r)`.
* `Γ` gives the maximum `r` the augmentation `ε₁(r)`.

If `M` and `M'` are oriented and `Φ` matches their orientations, then `ε₀` and `ε₁` are the
fundamental signs (`TauCeti.IsAdaptedPseudoGradient.pullbackFundamentalSign_orientationAt`,
`TauCeti.IsAdaptedPseudoGradient.twistedFundamentalSign_orientationAt`), and the sign in `T` is
their product with the orientation sign of `φ` at `x`
(`TauCeti.IsAdaptedPseudoGradient.unstableCellSign_eq_fundamentalSign_mul`).

**The proof** counts the configurations at the maxima. From a maximum `p` of `f₀` the augmentations
of `T'` followed by those of `Γ` add up to `ε₀(p)`, since `ε₁` cancels. So the condition for
`φ_* φ_!` to be multiplication by `deg(Φ)` is that the counts `n(p, r)` of the configurations of
`T`, weighted by their holonomy in the orientation local system of `M'`, satisfy
`∑ p, n(p, r) ε₀(p) = deg(Φ) ε₁(r)` (`sum_morseHolonomyCount_orientation_mul_eq_degree`, in
`TauCeti.Geometry.Manifold.Morse.DG.Cochain.OrientationHolonomy`): the holonomy turns the sign of
`d_x φ` for the unstable orientations into the local sign of `Φ`, and these add up to the degree
over the fibre `φ⁻¹{r}`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `sum_morseHolonomyCount_mul_augment_mul_augment_chain_eq_degree_mul`: signed chain systems satisfy
  the condition on augmentations with the degree of `Φ` as the scalar.
* `nonempty_homotopy_dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_`
  `degree_smul`: `φ_* φ_!` is chain homotopic to `deg(Φ) · Id`.
* `homologyMap_dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_eq_degree_smul`:
  `φ_* φ_! = deg(Φ) · Id` on DG Morse homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9, 10
  (Proposition 10.6.1) and 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
* P. Olum, *Mappings of manifolds and the notion of degree*, Annals of Mathematics 58 (1953),
  458-480.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree as a signed count of a regular fibre).
-/

public section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe w

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

namespace IsMorseSmaleMap

section Main

variable {ι : Type} [Countable ι] {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (h' : IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ)
  {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {θ : C(M', M')} {y₀ : M'}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, M')) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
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
  {L₀ : RankOneLocalSystem Y₀ x₀ R} {d : ℕ} (hd : finrank ℝ E' = d)
  (hL : L₀ = RankOneLocalSystem.pullback g hg (RankOneLocalSystem.orientation R hd y₀))
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  (Tm' : (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀).MarkedHomotopy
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
    (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)
    (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁
      (RankOneLocalSystem.orientation R hd y₀) S₁))
  (P : Type*)
  (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁))
    (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁
      (RankOneLocalSystem.orientation R hd y₀) S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra M' y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace M' y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace M' y₀) R)
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁
            (RankOneLocalSystem.orientation R hd y₀) S₁)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra M' y₀ R)
          (pathFromChainAugmentationHom M' y₀ P R ∘
            Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) P) u =
        (loopChainAugmentation M' y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra M' y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace M' y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace M' y₀) R)
          ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁
              (RankOneLocalSystem.orientation R hd y₀) S₁)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra M' y₀ R)
            (pathFromChainAugmentationHom M' y₀ P R ∘
              Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) P) u' +
          (loopChainAugmentation M' y₀ R).bimoduleDifferential w' = w)
  (Φ : Manifold.OrientationTrueLift 𝓘(ℝ, E) 𝓘(ℝ, E') φ)
  (K : (ContinuousMap.id M').Homotopy θ) (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁)
  (o₁ : Orientation ℝ (TangentSpace 𝓘(ℝ, E') y₀) (Fin (finrank ℝ E')))
  (hdim : finrank ℝ E = finrank ℝ E')
  (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E')
    (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
    (hx : u.val.1.val.1 ∈ hX₀.flow.unstableSet p)
    (hφx : φ u.val.1.val.1 ∈ hX₁.flow.unstableSet r),
    NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) u =
      (unstableCellSign 𝔬₀ hf₀ hp 𝔬₁ hf₁ hr hdim φ hx hφx : R))
  (hT' : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀))
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ (Set.equivOfEq criticalPoints_neg x) = finrank ℝ E)
    (w : criticalPoints 𝓘(ℝ, E') (-f₁))
    (hw : manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg w) = finrank ℝ E')
    (v : (hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x w),
    NormalizedCubicalChain.zeroEquiv _ R (T'.chain x w 0) v =
      hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hx *
        ((hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hw : ℤ) : R))
  (hΓ : ∀ (w : criticalPoints 𝓘(ℝ, E') (-f₁))
    (hw : manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg w) = finrank ℝ E'),
    NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      ((hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hw : ℤ) : R))

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include h₀ h₁ h' hT' hΓ in
/-- From a maximum of `f₀`, the augmentations of `T'` followed by those of `Γ` add up to its pulled
back fundamental sign: the twisted fundamental signs of the maxima of `f₁` cancel. -/
private theorem sum_augment_chain_mul_augment_chain_eq_pullbackFundamentalSign
    (x : criticalPoints 𝓘(ℝ, E) (-f₀))
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ (Set.equivOfEq criticalPoints_neg x) = finrank ℝ E) :
    ∑ w, NormalizedCubicalChain.augment _ R (T'.chain x w 0) *
        NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hx := by
  classical
  -- The minima of `-f₁` are the maxima of `f₁`; the signs at the other points play no role.
  have htop (w : criticalPoints 𝓘(ℝ, E') (-f₁)) (hw : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) w = 0) :
      manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg w) = finrank ℝ E' :=
    (hf₁.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg w).property
      (zero_add _)).mp hw
  let e (w : criticalPoints 𝓘(ℝ, E') (-f₁)) : R :=
    if hw : manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg w) = finrank ℝ E' then
      ((hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hw : ℤ) : R) else 0
  have he {w} (hw) : e w = ((hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hw : ℤ) : R) :=
    dite_eq_left hw
  refine h'.sum_augment_chain_mul_augment_chain_eq_of_mul_self_eq_one (h₀.neg hf₀) (h₁.neg hf₁)
    hf₀.neg T' ((hf₀.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg x).property
      (zero_add _)).mpr hx) (e := e) (fun w hw ↦ ?_) (fun w hw v ↦ ?_) Γ fun w hw ↦ ?_
  · rw [he (htop w hw), ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one]
  · rw [he (htop w hw), hT' x hx w (htop w hw) v]
  · rw [he (htop w hw), hΓ w (htop w hw)]

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include h h' hT hT' hΓ in
/-- **The scalar of `φ_* φ_!` for an orientation-true map is its degree: the condition on
augmentations.** Let `M'` be connected, let `T` give the configurations between maxima the signs of
the derivatives of `φ` for the unstable orientations, and let `T'` and `Γ` be signed by the pulled
back and the twisted fundamental signs. Then `∑ w, (∑ x, n(x, z) ε(T'(x, w))) ε(Γ(w))` is
`deg(Φ) ε(Γ(z))` at every critical point `z` of index `0` of `-f₁`, where `n(x, z)` is the count of
the configurations of `T` with holonomy in the orientation local system of `M'`. -/
theorem sum_morseHolonomyCount_mul_augment_mul_augment_chain_eq_degree_mul [ConnectedSpace M']
    (z : criticalPoints 𝓘(ℝ, E') (-f₁)) (hz : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0) :
    ∑ w, (∑ x, hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          T (RankOneLocalSystem.orientation R hd y₀) (Set.equivOfEq criticalPoints_neg x)
          (Set.equivOfEq criticalPoints_neg z) *
          NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
        NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      (Φ.degree hdim : R) * NormalizedCubicalChain.augment _ R (Γ.chain z 0) := by
  have hz' : manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg z) = finrank ℝ E' :=
    (hf₁.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg z).property
      (zero_add _)).mp hz
  rw [hΓ z hz', ← h.sum_morseHolonomyCount_orientation_mul_eq_degree h₀ h₁ hf₀ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H T hd Φ K 𝔬₀ 𝔬₁ o₁ hdim hz' (fun p hp ↦ hT p hp _ hz')
    (s := fun p ↦ ∑ w, NormalizedCubicalChain.augment _ R
      (T'.chain ((Set.equivOfEq criticalPoints_neg).symm p) w 0) *
        NormalizedCubicalChain.augment _ R (Γ.chain w 0))
    fun p hp ↦ sum_augment_chain_mul_augment_chain_eq_pullbackFundamentalSign h₀ h₁ hf₀ hf₁ h' hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H hd T' Γ Φ K 𝔬₀ 𝔬₁ o₁ hT' hΓ
      ((Set.equivOfEq criticalPoints_neg).symm p) hp]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun _ ↦ rfl

include h h' hT hT' hΓ P Γ hε in
/-- **The direct map after the Umkehr map of an orientation-true map is homotopic to its degree.**
Let `φ : M → M'` be a continuous map between closed manifolds of the same dimension, not assumed
orientable, with `M'` connected and `Φ` an orientation-true lift of `φ`. Let `φ` be Morse–Smale for
`(X₀, X₁)` and `(-X₀, -X₁)`, let the DG Morse complex of `-f₁` for the backward chain system twisted
by the orientation local system of `M'` be a Brown model through `Γ`, and let the chain systems `T`,
`T'` and `Γ` be signed at the extrema as in
`sum_morseHolonomyCount_mul_augment_mul_augment_chain_eq_degree_mul`. Then for every DG local system
`𝓕` the composite `φ_* φ_!` is chain homotopic to `deg(Φ) · Id`. -/
theorem
  nonempty_homotopy_dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_degree_smul
    [ConnectedSpace M'] (𝓕 : DGLocalSystem.{w} M' y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hL 𝓕 ≫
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
      ((Φ.degree hdim : R) • 𝟙 _)) :=
  nonempty_homotopy_dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id
    hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL Tm' T' P Γ hε hdim _
    (h.sum_morseHolonomyCount_mul_augment_mul_augment_chain_eq_degree_mul h₀ h₁ hf₀ hf₁ h' hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T hd T' Γ Φ K 𝔬₀ 𝔬₁ o₁ hdim hT hT' hΓ) 𝓕

include h h' hT hT' hΓ P Γ hε in
/-- **`φ_* φ_! = deg(Φ) · Id` on DG Morse homology**, for a map `φ : M → M'` between closed
manifolds of the same dimension, not assumed orientable, with `M'` connected and `Φ` an
orientation-true lift of `φ`. The hypotheses are those of
`nonempty_homotopy_dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_degree_smul`:
transversality in both directions, the Brown model of `-f₁`, and the signs of `T`, `T'` and `Γ` at
the extrema. -/
theorem
  homologyMap_dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_eq_degree_smul
    [ConnectedSpace M'] (𝓕 : DGLocalSystem.{w} M' y₀ R) (k : ℤ) :
    homologyMap
      (hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hL 𝓕 ≫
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
      (Φ.degree hdim : R) • 𝟙 _ :=
  homologyMap_dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul
    hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL Tm' T' P Γ hε hdim _
    (h.sum_morseHolonomyCount_mul_augment_mul_augment_chain_eq_degree_mul h₀ h₁ hf₀ hf₁ h' hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T hd T' Γ Φ K 𝔬₀ 𝔬₁ o₁ hdim hT hT' hΓ) 𝓕 k

end Main

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
