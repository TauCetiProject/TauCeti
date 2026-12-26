/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Maxima
import TauCeti.Geometry.Manifold.RegularValue.Fibre

/-!
# Signed continuation chain systems at the maxima

Let `φ : M → M'` be a continuous map between closed manifolds of the same dimension `n`, oriented
by `oM` and `oM'`, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted
pseudo-gradients `X₀` and `X₁`, and let `φ` be Morse–Smale for `(X₀, X₁)`. Let `𝔬₀` and `𝔬₁`
orient the unstable manifolds of `X₀` and `X₁` (`TauCeti.MorseOrientation`), and let `T` be a
continuation chain system along `φ`. A configuration from a critical point `p` of `f₀` to a
critical point `r` of index `n` of `f₁` is a point `x` of the unstable manifold of `p` with
`φ x = r`.

`T` is *signed at the maxima* when its `0`-chain into such an `r` gives every configuration the sign
`σ(p) σ(r) sign(d_x φ)`, where `σ` is the fundamental sign
(`TauCeti.IsAdaptedPseudoGradient.fundamentalSign`) and `sign(d_x φ)` is the orientation sign
(`TauCeti.Manifold.Orientation.orientationSign`). Then, writing `ε` for the augmentation of
`0`-chains, `∑ p, ε(T(p, r)) σ(p)` is `σ(r)` times the signed count of the fibre `φ⁻¹ {r}`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.sum_augment_chain_mul_fundamentalSign_eq`). Along
the identity of `M`, a continuation chain system whose `0`-chains count every rigid configuration
with the sign of its end (`TauCeti.IsAdaptedPseudoGradient.pairSign`) is signed at the maxima
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.zeroEquiv_chain_eq_fundamentalSign_mul_of_pairSign`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleMap.sum_augment_chain_mul_fundamentalSign_eq`: weighted by the fundamental signs of
  `f₀`, the augmentations into a maximum `r` of `f₁` add up to the fundamental sign of `r` times
  the signed count of the fibre over `r`.
* `IsMorseSmalePair.zeroEquiv_chain_eq_fundamentalSign_mul_of_pairSign`: along the identity, the
  systems signed by the signs of their ends are signed at the maxima.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree of a map between oriented manifolds).
-/

public section

open Set Module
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

variable {ι : Type} {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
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

include h h₀ h₁ hf₀ in
/-- **The signed configurations into a maximum count its fibre with signs.** Let `φ` be a
continuous Morse–Smale map between closed manifolds of the same dimension `n`, oriented by `oM` and
`oM'`, and let `r` be a critical point of `f₁` of index `n`. Let the `0`-chains of the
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
    ← h.sum_finsum_morseContinuationSpace_eq_finsum_mem_preimage_singleton h₀ h₁ hf₀ hdim hr
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  -- The configurations from `p` are the points of a piece of the finite fibre.
  obtain ⟨Φ, -⟩ := h.exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton
    h₀ h₁ hf₀ hdim hr (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (p := p)
  have : Finite ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')}) :=
    (hfin.subset inter_subset_right).to_subtype
  have := Finite.of_equiv _ Φ.toEquiv.symm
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

end IsMorseSmaleMap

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
  rw [hT p (hp.trans hr.symm) v, hv, pairSign_of_morseIndex_eq_finrank 𝔬₀ 𝔬₁ hf₀ oM hp hr hrp]
  simp [Manifold.Orientation.orientationSign_id]

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
