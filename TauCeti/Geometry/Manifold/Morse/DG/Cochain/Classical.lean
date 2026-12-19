/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Cochain
public import TauCeti.Geometry.Manifold.Morse.DG.Classical
public import TauCeti.Geometry.Manifold.Morse.DG.Cochain

/-!
# DG Morse cochains with coefficients in a classical local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X` satisfying the Morse–Smale condition, and let `S` be a twisting chain system
on the spaces of broken trajectories, graded by the Morse index. Its Barraud–Cornea cochain
cocycle (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle`) is the transposed
Barraud–Cornea cocycle read through the reversal of loops, with values in the chains on the Moore
loops of a space `Y` at `y₀`, through a map `θ : M → Y` sending every critical point to `y₀`; its
twisted complexes are the DG Morse cochain complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainComplex`). This file identifies the DG Morse
cochain complex with coefficients in a classical local system `L` on `Y`, read at `y₀` as a DG
local system concentrated in degree zero (`TauCeti.classicalDGLocalSystem`), with the Morse
cochain complex of `f` with values in the pullback `θ^* L`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`). This is the cochain counterpart of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso`.

* **The degree-zero entries act by reversed transport.** For `ind x = ind y + 1`, the entry from
  `y` to `x` of the cochain cocycle acts on `L(y₀)` as minus the sum of the inverse transports
  along the images under `θ` of the trajectories from `x` to `y`, weighted by their coefficients in
  the `0`-chain of `S` (`IsMorseSmale.classicalAction_barraudCorneaCochainCocycle_m`). Reversing a
  loop inverts its class in the group ring
  (`TauCeti.loopChainToGroupAlgebra_unop_loopChainReversal`), and the transpose sign
  `-(-1) ^ ((ind x - ind y) choose 2)` is `-1` in index difference one.
* **Classical recovery.** When `S` gives each trajectory between critical points of consecutive
  index its sign for the orientations `𝔬`, this entry is minus the component from `y` to `x` of the
  Morse coboundary with values in `θ^* L`
  (`IsMorseSmale.classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap`),
  read through the identifications `L(y₀) ≅ L(θ x)` along `θ x = y₀`. In characteristic two the
  same holds when every such trajectory has the coefficient `1`, for every choice of orientations
  (`classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap_of_charTwo`).
  So the transport of the fibres at the critical points
  (`TauCeti.criticalPointsFiberTransportEquiv`) carries the twisted differential of the cochain
  cocycle to minus the Morse coboundary
  (`criticalPointsFiberTransportEquiv_twistedDifferential_eq_neg_twistedMorseCoboundary`).
* **The complexes.** In the DG Morse cochain complex with classical coefficients, the generator `x`
  sits in degree `ind x`, so a cochain of degree `k` is a family supported on the critical points
  of index `k`, as in the Morse cochain complex. The transport of the fibres, multiplied in degree
  `k` by `(-1) ^ k` to absorb the sign of the differential, is an isomorphism of cochain complexes
  (`IsMorseSmale.dgMorseCochainComplexClassicalIso`), natural in the local system
  (`IsMorseSmale.dgMorseCochainComplexClassicalIso_hom_naturality`). So DG Morse cohomology with
  coefficients concentrated in degree zero is Morse cohomology with local coefficients.

The isomorphism takes a proof that the Morse coboundary with values in `θ^* L` squares to zero,
as the definition of `TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex` does. Such a
proof exists when the coefficient ring and the fibres live in the universe of `M` and its model
space
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary`),
and by proof irrelevance the isomorphism does not depend on it.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseCochainComplexClassicalIso`: the DG Morse
  cochain complex with coefficients in a classical local system `L` is isomorphic to the Morse
  cochain complex with values in `θ^* L`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `classicalAction_barraudCorneaCochainCocycle_m`: the entries of index difference one of the
  cochain cocycle act on a classical local system by minus the weighted inverse transports along
  the trajectories.
* `classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap`,
  `classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap_of_charTwo`:
  classical recovery, entry by entry, over any ring for the oriented chain system and in
  characteristic two.
* `criticalPointsFiberTransportEquiv_twistedDifferential_eq_neg_twistedMorseCoboundary`: transport
  carries the twisted differential of the cochain cocycle to minus the Morse coboundary with values
  in `θ^* L`.
* `twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalIso_hom_f`,
  `twistedCochainComplexXEquiv_dgMorseCochainComplexClassicalIso_inv_f`: the isomorphism and its
  inverse on the underlying families.
* `dgMorseCochainComplexClassicalIso_hom_naturality`: the isomorphism is natural in the local
  system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 9.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §§2 and 6.
-/

public section

noncomputable section

open MulOpposite Set
open scoped ContDiff Manifold

namespace TauCeti

universe u w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}

/-! ### The entries of the cochain cocycle on a classical local system -/

section ClassicalAction

variable {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of Y))

/-- **Between consecutive indices the cochain cocycle acts on a classical local system by reversed
transport along the trajectories.** Under the Morse–Smale condition, let `ind x = ind y + 1`, and
let `L` be a local system on `Y`, read at `y₀` as a DG local system in degree zero
(`TauCeti.classicalDGLocalSystem`). The entry from `y` to `x` of the Barraud–Cornea cochain cocycle
of a twisting chain system `S` graded by the Morse index acts on the fibre `L(y₀)` as minus the
sum, over the trajectories from `x` to `y` read on the middle-level slice, of the inverses of the
transports along their images under `θ`, weighted by the coefficients of the trajectories in the
`0`-chain of `S`. -/
theorem classicalAction_barraudCorneaCochainCocycle_m {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) :
    classicalAction (x := y₀) L (op ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x)) =
      -∑ᶠ z : hX.morseTrajectorySlice x y,
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)
            ((h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind).symm z) •
          (LocalCoefficientSystem.transport L
            (((hX.trajectoryPathClass z).map θ).cast (hθ x).symm
              (hθ y).symm)).symm.toLinearMap := by
  set e := h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind
  -- A Moore loop acts, after reversal, by the inverse of the transport along its class.
  have hF (w : hX.morseBrokenTrajectorySpace c x y) :
      (L.fiberRightAction (MooreLoopSpace.fundamentalGroupHom y₀ (hX.morseLoopEvaluation hf hdense
        hθ x y (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w)))⁻¹).unop =
      (LocalCoefficientSystem.transport L
        (((hX.trajectoryPathClass (e w)).map θ).cast (hθ x).symm
          (hθ y).symm)).symm.toLinearMap := by
    rw [← h.mk_toPath_morseLoopEvaluation_eq_trajectoryPathClass hf hind hdense hθ w,
      ← LocalCoefficientSystem.transport_symm]
    ext v
    rw [MooreLoopSpace.fundamentalGroupHom_apply, LocalCoefficientSystem.fiberRightAction_apply,
      unop_op, inv_inv, LocalCoefficientSystem.monodromyRepresentation_apply,
      LinearEquiv.coe_toLinearMap, LocalCoefficientSystem.transport_apply,
      FundamentalGroup.inv_def]
  -- In index difference one the transpose sign `-(-1) ^ (1 choose 2)` is `-1`.
  have hq : (InternalGrading.quadraticExponent
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y)).negOnePow = 1 := by
    rw [show (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y = 1 by omega,
      InternalGrading.quadraticExponent_one, Int.negOnePow_zero]
  rw [barraudCorneaCochainCocycle_m, hq, one_smul, op_neg, map_neg, classicalAction_op_apply,
    loopChainToGroupAlgebra_unop_loopChainReversal, loopChainToGroupAlgebra_barraudCorneaCocycle_m,
    map_finsuppSum, map_finsuppSum]
  simp only [MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id,
    LinearMap.id_apply, MonoidAlgebra.lift_single]
  rw [MulOpposite.unop_finsuppSum]
  simp only [MulOpposite.unop_smul, hF, Finsupp.sum]
  rw [← finsum_eq_sum_of_support_subset _
    (s := (NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)).support) fun w hw ↦ ?_,
    ← finsum_comp_equiv e.symm]
  · simp only [Equiv.apply_symm_apply]
  · simpa using left_ne_zero_of_smul hw

/-- **Classical recovery for the cochain cocycle.** Under the Morse–Smale condition, let `S` be a
twisting chain system graded by the Morse index that gives each trajectory between critical points
of consecutive index its sign for the orientations `𝔬` in its `0`-chain. Then, for a local system
`L` on `Y` read at `y₀` as a DG local system in degree zero, the entry from `y` to `x` of the
Barraud–Cornea cochain cocycle acts on `L(y₀)` as minus the component from `y` to `x` of the Morse
coboundary of `f` with values in the pullback `θ^* L`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundaryMap`), read through the identifications
`L(y₀) ≅ L(θ x)` along `θ x = y₀`. -/
theorem classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap
    (𝔬 : MorseOrientation f X)
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    classicalAction (x := y₀) L (op ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x)) =
      -((LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm.toLinearMap ∘ₗ
        hX.twistedMorseCoboundaryMap 𝔬 ((LocalCoefficientSystem.pullback θ).obj L) y x ∘ₗ
          (LocalCoefficientSystem.transport L
            ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).toLinearMap) := by
  by_cases hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
  · have := (h.finite_morseTrajectorySlice hf hxy).to_subtype
    -- Conjugating by the identifications of the fibres is additive.
    let φ : ((((LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of Y) θ).obj L).obj
          (FundamentalGroupoid.mk (y : M))) →ₗ[R]
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of Y) θ).obj L).obj
          (FundamentalGroupoid.mk (x : M))) →+
          Module.End R (L.obj (FundamentalGroupoid.mk y₀)) :=
      AddMonoidHom.mk' (fun g ↦ (LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm.toLinearMap ∘ₗ g ∘ₗ
            (LocalCoefficientSystem.transport L
              ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).toLinearMap)
        -- The pulled-back fibres are fibres of `L` only up to unfolding the pullback, which `simp`
        -- does not see through; the composite is additive by `map_add` of the outer map.
        fun g g' ↦ LinearMap.ext fun v ↦ (map_add (LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm _ _ :)
    rw [h.classicalAction_barraudCorneaCochainCocycle_m hf hdense hθ hc S L hxy,
      twistedMorseCoboundaryMap_of_morseIndex_eq_add_one hxy]
    -- `φ` is a local definition, so the right side is `φ` of the sum only after unfolding it;
    -- no rewrite folds the composite back into `φ`.
    change _ = -φ _
    rw [map_finsum φ (Set.toFinite _)]
    refine congrArg Neg.neg (finsum_congr fun z ↦ ?_)
    rw [map_zsmul, hS x y hxy, Equiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
    congr 1
    simp only [φ, AddMonoidHom.mk'_apply]
    rw [LocalCoefficientSystem.transport_symm, LocalCoefficientSystem.pullback_transport,
      LocalCoefficientSystem.transport_cast L _ (hθ x).symm (hθ y).symm]
    -- The two sides differ only by unfolding the pulled-back fibres to fibres of `L`.
    rfl
  · rw [twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hxy,
      classicalAction_eq_zero L (loopChainToGroupAlgebra_eq_zero_of_mem
        (i := -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - -(manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) + 1)
        (by omega) ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mem_graded y x))]
    -- As above, the pulled-back fibres are fibres of `L` only up to unfolding the pullback, so
    -- `LinearMap.comp_zero` does not match syntactically; compare the maps pointwise instead.
    ext
    exact (neg_eq_zero.2 (map_zero (LocalCoefficientSystem.transport L
      ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm)).symm

include h in
/-- **Classical recovery for the cochain cocycle modulo two.** In characteristic two the signs of
the trajectories are `1`. So if the `0`-chains of `S` give every trajectory between critical points
of consecutive index the coefficient `1`, as the mod-two fundamental chains of the finite
trajectory spaces do, the Barraud–Cornea cochain cocycle acts on a classical local system as minus
the Morse coboundary with values in the pullback, for every choice of orientations. -/
theorem classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap_of_charTwo
    [CharP R 2]
    (hS : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
        ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1)
    (𝔬 : MorseOrientation f X) (x y : criticalPoints 𝓘(ℝ, E) f) :
    classicalAction (x := y₀) L (op ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x)) =
      -((LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm.toLinearMap ∘ₗ
        hX.twistedMorseCoboundaryMap 𝔬 ((LocalCoefficientSystem.pullback θ).obj L) y x ∘ₗ
          (LocalCoefficientSystem.transport L
            ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).toLinearMap) := by
  refine h.classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap hf
    hdense hθ hc S L 𝔬 (fun x y hxy w ↦ ?_) x y
  rw [hS x y hxy w]
  rcases trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart y)
    (op := 𝔬.orientation x) (oq := 𝔬.orientation y) (hpq := hxy) h hf
    (hX.morseTrajectorySlice_subset x y
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w).property) with hs | hs <;>
    rw [hs]
  · exact Int.cast_one.symm
  · rw [Int.cast_neg, Int.cast_one, CharTwo.neg_eq]

end ClassicalAction

/-! ### The DG Morse cochain complex with coefficients in a classical local system -/

section Complex

variable {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (L : LocalCoefficientSystem.{u, u, w} R Y)

include hθ hS in
/-- **The cochain cocycle acts on a classical local system as minus the Morse coboundary.** Under
the Morse–Smale condition, let `S` be a twisting chain system graded by the Morse index that gives
each trajectory between critical points of consecutive index its sign for the orientations `𝔬`.
For a local system `L` on `Y`, read at `y₀` as a DG local system concentrated in degree zero, the
transport of the fibres at the critical points (`TauCeti.criticalPointsFiberTransportEquiv`)
carries the twisted differential of the Barraud–Cornea cochain cocycle of `S` on the families
`Crit f → L(y₀)` to minus the Morse coboundary of `f` with values in `θ^* L`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundary`). -/
theorem criticalPointsFiberTransportEquiv_twistedDifferential_eq_neg_twistedMorseCoboundary
    (g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) :
    criticalPointsFiberTransportEquiv hθ L
        (twistedDifferential (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m
          (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀))) 0 g) =
      -hX.twistedMorseCoboundary 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)
        hf (criticalPointsFiberTransportEquiv hθ L g) := by
  have := hf.finite_criticalPoints.to_subtype
  funext x
  rw [Pi.neg_apply, twistedMorseCoboundary_apply, finsum_eq_sum_of_fintype,
    criticalPointsFiberTransportEquiv_apply, twistedDifferential_trivialGrading_apply,
    LinearMap.zero_apply, zero_add, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  -- Each entry of the cochain cocycle acts as minus the conjugate of the component of the
  -- coboundary.
  rw [op_smul_eq_classicalAction,
    h.classicalAction_barraudCorneaCochainCocycle_m_eq_neg_twistedMorseCoboundaryMap hf hdense hθ
      hc S L 𝔬 hS x y, LinearMap.neg_apply, map_neg, LinearMap.comp_apply,
    criticalPointsFiberTransportEquiv_apply]
  -- The fibres of `θ^* L` are those of `L` only up to unfolding the pullback, so the remaining
  -- cancellation of a transport against its inverse is applied in term mode.
  exact congrArg Neg.neg (LinearEquiv.apply_symm_apply (LocalCoefficientSystem.transport L
    ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))) _)

variable (hδ : hX.twistedMorseCoboundary 𝔬
    ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf ∘ₗ
      hX.twistedMorseCoboundary 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)
        hf = 0)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- The transport of the fibres at the critical points, followed by multiplication by a sign,
carries the families of total degree `n` of the twisted complex of `L(y₀)` on the generators
graded by minus the Morse index onto the families supported on the critical points of Morse
index `n`, the cochains of degree `n` of the Morse cochain complex with values in `θ^* L`. -/
private theorem
    map_twistedTotalGrading_criticalPointsFiberTransportEquiv_trans_eq_twistedMorseCochainGrading
    (n : ℤ) (u : ℤˣ) :
    (twistedTotalGrading (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀)))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) n).map
        ((criticalPointsFiberTransportEquiv hθ L).trans
          (DistribMulAction.toLinearEquiv R _ u) : _ →ₗ[R] _) =
      twistedMorseCochainGrading (E := E) f
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) n := by
  ext a
  rw [Submodule.mem_map_equiv, mem_twistedTotalGrading_iff, mem_twistedMorseCochainGrading_iff]
  refine forall_congr' fun x ↦ ?_
  -- The inverse of the signed transport vanishes exactly where `a` does.
  have hx : ((criticalPointsFiberTransportEquiv hθ L).trans
      (DistribMulAction.toLinearEquiv R _ u)).symm a x = 0 ↔ a x = 0 := by
    rw [LinearEquiv.symm_trans_apply, criticalPointsFiberTransportEquiv_symm_apply]
    refine (LinearEquiv.map_eq_zero_iff (LocalCoefficientSystem.transport L
      ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm).trans ?_
    rw [DistribMulAction.toLinearEquiv_symm_apply, Pi.smul_apply]
    -- The fibres of `θ^* L` are those of `L` only up to unfolding the pullback, so the vanishing of
    -- a multiple by a unit is applied in term mode.
    exact smul_eq_zero_iff_eq u⁻¹
  rw [mem_trivialGrading_iff, hx,
    show n + -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = 0 ↔
      ¬(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) ≠ n by omega]
  exact imp_iff_not_or.symm

/-- The degreewise identification of the DG Morse cochain complex with coefficients in a classical
local system with the Morse cochain complex with values in `θ^* L`: in degree `n`, the transport of
the fibres at the critical points multiplied by `(-1) ^ n`. -/
private noncomputable def dgMorseCochainComplexClassicalXEquiv (n : ℤ) :
    (hX.dgMorseCochainComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X n ≃ₗ[R]
      (hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf hδ).X n :=
  (twistedCochainComplexXEquiv (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mem_graded
      (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n).trans
    ((((criticalPointsFiberTransportEquiv hθ L).trans
        (DistribMulAction.toLinearEquiv R _ n.negOnePow)).ofSubmodules _ _
      (map_twistedTotalGrading_criticalPointsFiberTransportEquiv_trans_eq_twistedMorseCochainGrading
        hθ L n n.negOnePow)).trans
        (twistedMorseCochainComplexXEquiv hf hδ n).symm)

omit hS in
private theorem twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalXEquiv (n : ℤ)
    (g : (hX.dgMorseCochainComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X n) :
    (twistedMorseCochainComplexXEquiv hf hδ n
        (dgMorseCochainComplexClassicalXEquiv hf hdense hθ hc S 𝔬 L hδ n g) :
          (x : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (x : M))) =
      n.negOnePow • criticalPointsFiberTransportEquiv hθ L
        (twistedCochainComplexXEquiv (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n
          g) :=
  -- The composite of linear equivalences unfolds to the signed transport of `g`, read back through
  -- the inverse of `twistedMorseCochainComplexXEquiv`.
  congrArg Subtype.val (LinearEquiv.apply_symm_apply (twistedMorseCochainComplexXEquiv hf hδ n) _)

/-- **The DG Morse cochain complex with coefficients in a classical local system is the Morse
cochain complex with local coefficients.** Under the Morse–Smale condition, let `S` be a twisting
chain system graded by the Morse index that gives each trajectory between critical points of
consecutive index its sign for the orientations `𝔬`. For a local system `L` on `Y`, the DG Morse
cochain complex of `S` with coefficients in `L`, read at `y₀` as a DG local system concentrated in
degree zero (`TauCeti.classicalDGLocalSystem`), is isomorphic to the Morse cochain complex of `f`
with values in `θ^* L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`). In degree
`n` the isomorphism is the transport of the fibres at the critical points
(`TauCeti.criticalPointsFiberTransportEquiv`) multiplied by `(-1) ^ n`, since transport carries the
differential of the DG Morse cochain complex to minus the Morse coboundary. So DG Morse cohomology
with coefficients concentrated in degree zero is Morse cohomology with local coefficients. -/
noncomputable def dgMorseCochainComplexClassicalIso :
    hX.dgMorseCochainComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L) ≅
      hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf hδ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (dgMorseCochainComplexClassicalXEquiv hf hdense hθ hc S 𝔬 L hδ n).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (LinearMap.ext fun g ↦
        (twistedMorseCochainComplexXEquiv hf hδ (i + 1)).injective (Subtype.ext ?_))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      -- The differential of the DG Morse cochain complex is, by definition, that of the twisted
      -- complex.
      have hd : (twistedCochainComplexXEquiv
          (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L)
          (i + 1) (((hX.dgMorseCochainComplex hf hdense hθ hc S
            (classicalDGLocalSystem y₀ L)).d i (i + 1)).hom g) :
            criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) =
          twistedDifferential (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m
            (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀))) 0
            (twistedCochainComplexXEquiv
              (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mem_graded
              (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twisting
              (isDGRightModule_fiber L) i g) :=
        twistedCochainComplexXEquiv_d _ _ _ i g
      -- Both composites send `g` to the signed transport of its twisted differential.
      rw [twistedMorseCochainComplexXEquiv_d_of_add_one_eq hf hδ rfl,
        twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalXEquiv,
        twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalXEquiv, hd,
        h.criticalPointsFiberTransportEquiv_twistedDifferential_eq_neg_twistedMorseCoboundary
          hf hdense hθ hc S 𝔬 hS L,
        Units.smul_def, Units.smul_def, map_zsmul, Int.negOnePow_succ, Units.val_neg, neg_smul,
        smul_neg, neg_neg]

/-- On the cochains of degree `n`, the isomorphism of the DG Morse cochain complex with
coefficients in a classical local system with the Morse cochain complex with local coefficients is
the transport of the fibres at the critical points, multiplied by `(-1) ^ n`. -/
theorem twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalIso_hom_f (n : ℤ)
    (g : (hX.dgMorseCochainComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X n) :
    (twistedMorseCochainComplexXEquiv hf hδ n
        (((h.dgMorseCochainComplexClassicalIso hf hdense hθ hc S 𝔬 hS L hδ).hom.f n).hom g) :
          (x : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (x : M))) =
      n.negOnePow • criticalPointsFiberTransportEquiv hθ L
        (twistedCochainComplexXEquiv (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n
          g) :=
  -- The component of the isomorphism is `dgMorseCochainComplexClassicalXEquiv` read as a
  -- morphism of modules.
  twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalXEquiv hf hdense hθ hc S 𝔬 L hδ n
    g

/-- On the cochains of degree `n`, the inverse of the isomorphism of the DG Morse cochain complex
with coefficients in a classical local system with the Morse cochain complex with local
coefficients is the inverse transport of the fibres at the critical points, multiplied by
`(-1) ^ n`. -/
theorem twistedCochainComplexXEquiv_dgMorseCochainComplexClassicalIso_inv_f (n : ℤ)
    (b : (hX.twistedMorseCochainComplex 𝔬
      ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf hδ).X n) :
    (twistedCochainComplexXEquiv (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n
        (((h.dgMorseCochainComplexClassicalIso hf hdense hθ hc S 𝔬 hS L hδ).inv.f n).hom b) :
          criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) =
      n.negOnePow • (criticalPointsFiberTransportEquiv hθ L).symm
        (twistedMorseCochainComplexXEquiv hf hδ n b :
          (x : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (x : M))) := by
  -- The component of the isomorphism undoes that of its inverse.
  have hb := h.twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalIso_hom_f hf hdense hθ
    hc S 𝔬 hS L hδ n (((h.dgMorseCochainComplexClassicalIso hf hdense hθ hc S 𝔬 hS L hδ).inv.f
      n).hom b)
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, CategoryTheory.Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] at hb
  rw [hb, map_zsmul_unit, LinearEquiv.symm_apply_apply, smul_smul, Int.units_mul_self, one_smul]

open CategoryTheory in
/-- **Classical recovery for cochains is natural in the local system.** For a morphism
`η : L ⟶ L'` of local systems on `Y`, the identification
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseCochainComplexClassicalIso` of the DG Morse
cochain complex with coefficients in `L` with the Morse cochain complex with values in `θ^* L`
carries the map of DG Morse cochain complexes induced by `η`, acting on the fibre at `y₀`, to the
map of Morse cochain complexes induced by `θ^* η`, acting on the fibres at the critical points. -/
@[reassoc]
theorem dgMorseCochainComplexClassicalIso_hom_naturality
    {L' : LocalCoefficientSystem.{u, u, w} R Y} (η : L ⟶ L')
    (hδ' : hX.twistedMorseCoboundary 𝔬
      ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L') hf ∘ₗ
        hX.twistedMorseCoboundary 𝔬
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L') hf = 0) :
    (hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((classicalDGLocalSystemFunctor R y₀).map η) ≫
      (h.dgMorseCochainComplexClassicalIso hf hdense hθ hc S 𝔬 hS L' hδ').hom =
    (h.dgMorseCochainComplexClassicalIso hf hdense hθ hc S 𝔬 hS L hδ).hom ≫
      twistedMorseCochainComplexMap hf 𝔬 hδ hδ'
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).map η) :=
  twistedMorseCochainComplex_hom_ext hf hδ' fun n g ↦ funext fun x ↦ by
    -- The source of the functor's map is the DG Morse cochain complex of `L` only up to unfolding
    -- the two functors, so the goal is not rewritten: the equation is assembled from the component
    -- formulas by `Eq.trans`, from left to right. On the left, the identification of `L'` after
    -- the functor's map, which applies `classicalDGLocalSystemMap η` to the coefficients.
    refine (congrFun (twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalIso_hom_f h hf
      hdense hθ hc S 𝔬 hS L' hδ' n ((((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((classicalDGLocalSystemFunctor R y₀).map η)).f n).hom g)) x).trans <|
      (congrArg (fun g' ↦ (n.negOnePow • criticalPointsFiberTransportEquiv hθ L' g') x)
        (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply
          (m := hX.barraudCorneaCochainCocycle hf hdense hθ hc S) (isDGRightModule_fiber L)
          (isDGRightModule_fiber L') (classicalDGLocalSystemMap η) n g)).trans <|
      (congrArg (fun g' ↦ (n.negOnePow • criticalPointsFiberTransportEquiv hθ L' g') x)
        (funext fun y ↦ classicalDGLocalSystemMap_apply η _)).trans ?_
    -- Transport and the sign commute with `η`; on the right, the map of Morse cochain complexes
    -- applies `θ^* η` after the identification of `L`.
    refine (congrArg (n.negOnePow • ·)
      (criticalPointsFiberTransportEquiv_naturality hθ L η _ x).symm).trans <|
      (map_zsmul_unit (((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).map η).app
        (FundamentalGroupoid.mk (x : M))).hom n.negOnePow _).symm.trans <|
      (congrArg (((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).map η).app
          (FundamentalGroupoid.mk (x : M)))
        (congrFun (twistedMorseCochainComplexXEquiv_dgMorseCochainComplexClassicalIso_hom_f h hf
          hdense hθ hc S 𝔬 hS L hδ n g) x).symm).trans
        (twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexMap_f hf 𝔬 hδ hδ' _ n _
          x).symm

end Complex

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
