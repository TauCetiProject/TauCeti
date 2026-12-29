/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Coordinate
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Cubical
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Collar
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Face
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid

/-!
# Orientations of the continuation spaces in dimensions zero and one

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let `𝔬₀ : TauCeti.MorseOrientation f₀ X₀`
and `𝔬₁ : TauCeti.MorseOrientation f₁ X₁` orient their unstable manifolds. For critical points `p`
of `f₀` and `r` of `f₁`, the continuation space `N(p, r)` along the identity
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) has unbroken part
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, read off the end of a configuration
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseContinuationSpaceBoundary`), a
manifold of dimension `ind p - ind r`. With integral coefficients, the fundamental chains of these
spaces that make up a representing continuation chain system
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`) need orientations
of them whose boundary orientations compare with the product orientations of the faces as in
Barraud, Damian, Humilière and Oancea, Chapter 6. This file provides them in the dimensions where
the continuation spaces have no corners, zero and one.

* **Dimension zero.** If `ind p = ind r`, no configuration breaks, and `N(p, r)` is the finite set
  of rigid continuation trajectories. Each carries the sign `ε(y) = ±1` of its end `y` for `𝔬₀` and
  `𝔬₁` (`TauCeti.IsAdaptedPseudoGradient.pairSign`), and these signs orient it
  (`IsMorseSmalePair.rigidContinuationOrientation`): its local orientation at a configuration is the
  sign times the class of the point. A `0`-chain represents the resulting fundamental class exactly
  when it is the signed sum of the rigid configurations
  (`isCubicalRepresentative_cubicalFundamentalClassRel_rigidContinuationOrientation_iff`),
  the coefficients of the integral continuation map
  (`TauCeti.IsAdaptedPseudoGradient.signedPairMap`).
* **Dimension one.** If `ind p = ind r + 1`, the unbroken configurations form a one-manifold, and
  the boundary of `N(p, r)` consists of the configurations broken once: at the source, the
  composite `u · v` of a rigid trajectory `u` of `X₀` from `p` to `a` and a rigid configuration `v`
  from `a` to `r`, and at the target, the composite `v · w` of a rigid configuration `v` from `p` to
  `b` and a rigid trajectory `w` of `X₁` from `b` to `r`. The unbroken configurations carry an
  orientation whose boundary orientation (`TauCeti.HomologicalOrientation.boundary`) is the sign
  `ε(u) ε(v)` of the configuration broken at the source times the class of the point at `u · v`, and
  minus the sign `ε(v) ε(w)` of the configuration broken at the target times that class at `v · w`
  (`IsMorseSmalePair.exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul`).
  Against the products of the orientations of the rigid pieces, this is relation (5.11) of the
  source in the form the existence theorem asks: no sign on the faces at the source, and the sign
  `(-1) ^ (ind p - ind b - 1) = -1` on the faces at the target.

## Proof in dimension one

Reading a configuration on a level of `f₀` just below `f₀ p`, at its end, and on a level of `f₁`
just above `f₁ r` identifies `N(p, r)` with the compactified intersection
(`IsMorseSmalePair.exists_homeomorph_morseContinuationSpace_closure_pairRecords`). That space is
oriented by coordinates extending the orientation of the intersection given by `𝔬₀` and `𝔬₁`, with a
local minimum at the configurations broken at the source of sign `1` and at the target of sign
`-1`, and a local maximum at the others
(`IsMorseSmalePair.exists_isOrientingCoordinates_closure_pairRecords`, by which the integral
continuation map is a chain map). Pulled back to `N(p, r)` and then to its unbroken
configurations, the coordinates give a homological orientation
(`TauCeti.IsOrientingCoordinates.homologicalOrientation`). The boundary orientation of the opposite
orientation is the class of the point at an incoming end and minus that class at an outgoing end.
It remains to compute the reading of the composites `u · v` and `v · w`.

Both constructions adapt their counterparts for the trajectory spaces of a single Morse–Smale
pseudo-gradient, in the namespace `TauCeti.IsAdaptedPseudoGradient`: the orientation of the rigid
trajectories by their signs (`IsMorseSmale.rigidTrajectoryOrientation`), and the orientation of
the one-dimensional trajectory spaces with its boundary orientation
(`IsMorseSmale.exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul`).

The statements are in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`.

## Main definitions

* `rigidContinuationOrientation`: the orientation of the rigid continuation trajectories by their
  signs.

## Main results

* `coe_rigidContinuationOrientation_apply`: its local orientation at a configuration is the sign
  of its end times the class of the point.
* `isCubicalRepresentative_cubicalFundamentalClassRel_rigidContinuationOrientation_iff`: a
  `0`-chain represents its relative fundamental class exactly when it gives every rigid
  configuration its sign.
* `exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul`: in dimension one, the
  unbroken configurations carry an orientation whose boundary orientation at a broken
  configuration is plus or minus its sign times the class of the point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  moduli spaces, relation (5.11)) and Chapter 6 (the spaces of continuation trajectories and
  their representing chain systems).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the orientations of the moduli spaces of continuation
  trajectories, and the integral continuation map).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ}
  {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
  (h : hX₀.IsMorseSmalePair hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)

/-- The end of an unbroken configuration from `p` to `r` along the identity lies in
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
private lemma end_mem_unstableSet_inter_stableSet
    {uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∉ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r) :
    (uv.val.1.val.1 : M) ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r := by
  simpa only [ContinuousMap.coe_id, preimage_id] using
    mem_unstableSet_inter_preimage_stableSet_of_notMem_morseContinuationSpaceBoundary huv

/-! ### Dimension zero -/

section Rigid

variable (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ]
  (hF : finrank ℝ F = 0)

/-- **The orientation of the rigid continuation trajectories by their signs.** For critical points
`p` of `f₀` and `r` of `f₁` with `ind p = ind r`, the unbroken configurations from `p` to `r`, a
space modelled on the zero-dimensional space `F`, are oriented by giving the configuration `u` the
local orientation `ε(y)` times the class of `u`, where `y` is the end of `u` and `ε(y) = ±1` is the
sign of the point `y` of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` for the orientations `𝔬₀` and `𝔬₁`. -/
def rigidContinuationOrientation :
    HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ F 0 :=
  HomologicalOrientation.ofUnits hF fun u ↦ (Int.isUnit_iff.2 <|
    pairSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h hf₀
      (op := 𝔬₀.orientation p) (oq := 𝔬₁.orientation r) (hpq := hpr)
      (end_mem_unstableSet_inter_stableSet u.property)).unit

/-- The local orientation of the rigid continuation space at a configuration `u` is the sign of
the end of `u` times the class of `u`. -/
@[simp]
theorem coe_rigidContinuationOrientation_apply
    (u : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ) :
    (h.rigidContinuationOrientation hf₀ 𝔬₀ 𝔬₁ hpr hF u).val =
      hX₀.pairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart r) (𝔬₀.orientation p) (𝔬₁.orientation r) hpr
          (u.val.val.1.val.1 : M) •
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {u} u 1 := by
  rw [rigidContinuationOrientation, HomologicalOrientation.coe_ofUnits_apply, IsUnit.unit_spec]

variable (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)

include h₀ h₁ in
/-- **The fundamental chain of the rigid continuation trajectories is their signed sum.** For a
Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions, let `p` and `r` be
critical points with `ind p = ind r`, so that the continuation space `N(p, r)` along the identity
is the finite discrete set of rigid continuation trajectories, none of them broken. A `0`-chain of
`N(p, r)` represents the fundamental class of `N(p, r)` relative to its boundary for the
orientation by the signs of the configurations, in normalized cubical homology, exactly when it
gives every configuration the sign `ε(y)` of its end `y` for `𝔬₀` and `𝔬₁`: the coefficient of the
integral continuation map. -/
theorem isCubicalRepresentative_cubicalFundamentalClassRel_rigidContinuationOrientation_iff
    (a : NormalizedCubicalChain (TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r))
      ℤ 0) :
    -- The rigid continuation space is finite, hence compact, and no configuration is broken.
    haveI := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hpr.le
    TopPair.IsCubicalRepresentative ℤ (TopPair.ofSubset ((range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r)))ᶜ)) a
        ((h.rigidContinuationOrientation hf₀ 𝔬₀ 𝔬₁ hpr hF).cubicalFundamentalClassRel hF
          (IsOpen.isOpenEmbedding_subtypeVal (by
            rw [(isMorseSmaleMap_id_iff.2 h).morseContinuationSpaceBoundary_eq_empty (φ := .id M)
              h₀ h₁ hf₀ hpr.le, compl_empty]
            exact isOpen_univ))
          (by simp only [Subtype.range_coe])
          (@isCollared_of_isEmpty _ _ _ _ (Set.isEmpty_coe_sort.2 <|
            (isMorseSmaleMap_id_iff.2 h).morseContinuationSpaceBoundary_eq_empty (φ := .id M) h₀ h₁
              hf₀ hpr.le)
            (Subtype.val : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r) →
              TopCat.of (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r)))) ↔
      ∀ uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r,
        NormalizedCubicalChain.zeroEquiv _ ℤ a uv =
          hX₀.pairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart r) (𝔬₀.orientation p) (𝔬₁.orientation r) hpr
            (uv.val.1.val.1 : M) := by
  have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hpr.le
  refine (HomologicalOrientation.isCubicalRepresentative_cubicalFundamentalClassRel_ofUnits_iff
    hF _ _ _ _ a).trans
    ⟨fun ha uv ↦ ?_, fun ha u ↦ (ha u.val).trans (IsUnit.unit_spec _).symm⟩
  -- No configuration of dimension zero is broken, so every configuration is unbroken.
  have huv : uv ∈ (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ := fun huv ↦
    absurd (IsMorseSmaleMap.manifoldMorseIndex_lt_of_mem_morseContinuationSpaceBoundary
      (isMorseSmaleMap_id_iff.2 h) h₀ h₁ hf₀ huv) (by omega)
  exact (ha ⟨uv, huv⟩).trans (IsUnit.unit_spec _)

end Rigid

/-! ### Dimension one -/

section Boundary

variable (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : Iio (f₀ p) ⊆ closure (range c₀)) (hdense₁ : Ioi (f₁ r) ⊆ closure (range c₁))
  {j₀ : c₀ ⁻¹' Iio (f₀ p)} {j₁ : (-c₁) ⁻¹' Iio ((-f₁) r)}

include h h₀ h₁ hf₀ in
/-- **The reading of a configuration broken at the source.** Let `ind p = ind a + 1` and
`ind a = ind r`. Read on a level `c₀ j₀` of `f₀` between `f₀ a` and `f₀ p`, at its end, and on a
level `c₁ j₁` of `f₁` above `f₁ r`, the composite `u · v` of a trajectory `u` of `X₀` from `p` to
`a` and a configuration `v` from `a` to `r` is the record of the configuration broken at the
source through the point of `u` on the middle level and the end of `v`, which does not lie in
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
private lemma reading_morseContinuationSpaceSourceComp {a : criticalPoints 𝓘(ℝ, E) f₀}
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hdense : Ioo (f₀ a) (f₀ p) ⊆ closure (range c₀)) (hac : f₀ a < c₀ j₀)
    (u : hX₀.morseBrokenTrajectorySpace c₀ p a)
    (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ a r) :
    (a, (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ hdense hpa u : M), (v.val.1.val.1 : M)) ∈
        hX₀.morseSourceBrokenPairSet hX₁ p r ∧
      (v.val.1.val.1 : M) ∉ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
    (((hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ p a r (u, v)).val.1.val.2 j₀,
        (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ p a r (u, v)).val.1.val.1,
        (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ p a r (u, v)).val.2.val.2 j₁) :
        M × M × M) =
      (hX₀.levelPoint (c₀ j₀) (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ hdense hpa u : M),
        (v.val.1.val.1 : M), hX₁.lowerLevelPoint (c₁ j₁) (v.val.1.val.1 : M)) := by
  -- The configuration `v` is rigid, hence unbroken.
  have hv : v ∉ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ a r := fun hv ↦
    absurd (IsMorseSmaleMap.manifoldMorseIndex_lt_of_mem_morseContinuationSpaceBoundary
      (isMorseSmaleMap_id_iff.2 h) h₀ h₁ hf₀ hv) (by omega)
  obtain ⟨-, hv₁⟩ := notMem_morseContinuationSpaceBoundary.1 hv
  have hy := end_mem_unstableSet_inter_stableSet hv
  refine ⟨(hX₀.mem_morseSourceBrokenPairSet hX₁).2 ⟨hpa, har, Subtype.property _, hy⟩,
    -- The end of `v` lies in `W^u_{X₀}(a)`, which misses `W^u_{X₀}(p)`.
    fun hy' ↦ (Flow.disjoint_unstableSet (x := (p : M)) (y := a)
      (fun hpa' ↦ by rw [hpa'] at hpa; omega)).notMem_of_mem_left hy'.1 hy.1, ?_⟩
  have hend : (v.val.1.val.1 : M) = v.val.2.val.1 :=
    (ContinuousMap.id_apply _).symm.trans (mem_morseContinuationSpace.1 v.property)
  set e := h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ hdense hpa
  -- The trajectory `u` records the level points of its middle point.
  have hu : (u : c₀ ⁻¹' Ioo (f₀ a) (f₀ p) → M) =
      fun i ↦ hX₀.levelPoint ((c₀ ⁻¹' Ioo (f₀ a) (f₀ p)).domRestrict c₀ i) (e u) := by
    conv_lhs => rw [← e.symm_apply_apply u]
    exact IsMorseSmale.coe_morseBrokenTrajectorySpaceEquivSlice_symm_apply h₀ hf₀ hdense hpa _
  -- Above the break, the composite records `u`; the half-trajectory of `-X₁` is unbroken.
  simp only [coe_morseContinuationSpaceSourceComp_apply, coe_morseLatourCellComp_apply,
    concatUnstableRecords_of_lt _ _ _ hac, hu, Set.domRestrict_apply, hend,
    lowerLevelPoint_eq_apply_of_mem_morseUnstableRecords_neg hX₁ hf₁ hv₁]

include h h₀ h₁ hf₀ in
/-- **The reading of a configuration broken at the target.** Let `ind p = ind b` and
`ind b = ind r + 1`. Read on a level `c₀ j₀` of `f₀` below `f₀ p`, at its end, and on a level
`c₁ j₁` of `f₁` between `f₁ r` and `f₁ b`, the composite `v · w` of a configuration `v` from `p` to
`b` and a trajectory `w` of `X₁` from `b` to `r` is the record of the configuration broken at the
target through the end of `v` and the point of `w` on the middle level, which does not lie in
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
private lemma reading_morseContinuationSpaceTargetComp {b : criticalPoints 𝓘(ℝ, E) f₁}
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hdense : Ioo (f₁ r) (f₁ b) ⊆ closure (range c₁)) (hbc : c₁ j₁ < f₁ b)
    (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p b)
    (w : hX₁.morseBrokenTrajectorySpace c₁ b r) :
    (b, (v.val.1.val.1 : M), (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ hdense hbr w : M)) ∈
        hX₀.morseTargetBrokenPairSet hX₁ p r ∧
      (v.val.1.val.1 : M) ∉ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
    (((hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ p b r (v, w)).val.1.val.2 j₀,
        (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ p b r (v, w)).val.1.val.1,
        (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ p b r (v, w)).val.2.val.2 j₁) :
        M × M × M) =
      (hX₀.upperLevelPoint (c₀ j₀) (v.val.1.val.1 : M), (v.val.1.val.1 : M),
        hX₁.levelPoint (c₁ j₁) (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ hdense hbr w : M)) := by
  -- The configuration `v` is rigid, hence unbroken.
  have hv : v ∉ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p b := fun hv ↦
    absurd (IsMorseSmaleMap.manifoldMorseIndex_lt_of_mem_morseContinuationSpaceBoundary
      (isMorseSmaleMap_id_iff.2 h) h₀ h₁ hf₀ hv) (by omega)
  obtain ⟨hv₀, -⟩ := notMem_morseContinuationSpaceBoundary.1 hv
  have hy := end_mem_unstableSet_inter_stableSet hv
  refine ⟨(hX₀.mem_morseTargetBrokenPairSet hX₁).2 ⟨hpb, hbr, hy, Subtype.property _⟩,
    -- The end of `v` lies in `W^s_{X₁}(b)`, which misses `W^s_{X₁}(r)`.
    fun hy' ↦ (Flow.disjoint_stableSet (x := (b : M)) (y := r)
      (fun hbr' ↦ by rw [hbr'] at hbr; omega)).notMem_of_mem_left hy.2 hy'.2, ?_⟩
  set e := h₁.morseBrokenTrajectorySpaceEquivSlice hf₁ hdense hbr
  -- The trajectory `w` records the level points of its middle point.
  have hw : (w : c₁ ⁻¹' Ioo (f₁ r) (f₁ b) → M) =
      fun i ↦ hX₁.levelPoint ((c₁ ⁻¹' Ioo (f₁ r) (f₁ b)).domRestrict c₁ i) (e w) := by
    conv_lhs => rw [← e.symm_apply_apply w]
    exact IsMorseSmale.coe_morseBrokenTrajectorySpaceEquivSlice_symm_apply h₁ hf₁ hdense hbr _
  -- The half-trajectory of `X₀` is unbroken; below the break, the composite records `w`.
  simp only [coe_morseContinuationSpaceTargetComp_apply, coe_morseLatourCellComp_apply,
    (hX₀.mem_morseUnstableRecords.1 hv₀).2 j₀, Set.domRestrict_apply]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  -- The levels of the concatenation are those of `-c₁` only up to unfolding the critical points of
  -- `-f₁`, so the reading above the break is applied by unification rather than rewriting.
  refine (concatUnstableRecords_of_lt _ _ _ ?_).trans ?_
  · simpa using neg_lt_neg hbc
  · simp only [coe_morseBrokenTrajectorySpaceNegHomeomorph_apply, hw, Set.domRestrict_apply]
    -- `rfl`: reindexing along `Set.equivOfEq` keeps the underlying level `j₁`, and the types of
    -- the two sets of levels differ only up to unfolding, which blocks `Function.comp_apply`.
    rfl

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The boundary orientation of a one-dimensional continuation space is given by the signs of
the broken configurations.** For a Morse–Smale pair of Morse–Smale pseudo-gradients adapted to
Morse functions, let `p` and `r` be critical points with `ind p = ind r + 1`, and `N(p, r)` the
continuation space along the identity, recorded on countably many levels avoiding the critical
values, dense below `f₀ p` and above `f₁ r`. Its unbroken configurations, a one-manifold, carry an
orientation whose boundary orientation is:

* at the composite `u · v` of a rigid trajectory `u` of `X₀` from `p` to `a` and a rigid
  configuration `v` from `a` to `r`, the sign `ε(u) ε(v)` of the configuration broken at the source
  through the point of `u` on the middle level and the end of `v`, times the class of the point;
* at the composite `v · w` of a rigid configuration `v` from `p` to `b` and a rigid trajectory `w`
  of `X₁` from `b` to `r`, minus the sign `ε(v) ε(w)` of the configuration broken at the target
  through the end of `v` and the point of `w` on the middle level, times the class of the point.

The signs are those for the orientations `𝔬₀` and `𝔬₁` of the unstable manifolds. -/
theorem exists_homologicalOrientation_coe_boundary_apply_eq_brokenPairSign_smul [Countable ι]
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [ChartedSpace E₁ ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ]
    (hE₁ : finrank ℝ E₁ = 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥((range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ →
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r))ᶜ)] :
    haveI := h₀.compactSpace_morseContinuationSpace (.id M) h₁ hf₀ hf₁
      (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) p r
    ∃ o : HomologicalOrientation ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ
        E₁ 1,
      (∀ (a : criticalPoints 𝓘(ℝ, E) f₀)
        (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
        (u : hX₀.morseBrokenTrajectorySpace c₀ p a)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ a r)
        (z : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r))ᶜ)),
        (z : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) =
          hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ p a r (u, v) →
        (o.boundary (F := F) hE₁
            (IsOpen.isOpenEmbedding_subtypeVal (h₀.isClosed_morseContinuationSpaceBoundary hc₀ hc₁
              h₁ hf₀ p r (fun _ ↦ Ioo_subset_Iio_self.trans hdense₀)
              (fun _ ↦ Ioo_subset_Ioi_self.trans hdense₁)).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁
              (fun _ ↦ Ioo_subset_Iio_self.trans hdense₀)
              (fun _ ↦ Ioo_subset_Ioi_self.trans hdense₁))
            rfl z).val =
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r
              (a, (h₀.morseBrokenTrajectorySpaceEquivSlice hf₀ (Ioo_subset_Iio_self.trans hdense₀)
                hpa u : M), (v.val.1.val.1 : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
              (ULift.up 1)) ∧
      ∀ (b : criticalPoints 𝓘(ℝ, E) f₁)
        (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
        (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p b)
        (w : hX₁.morseBrokenTrajectorySpace c₁ b r)
        (z : ↥((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ →
            hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r))ᶜ)),
        (z : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) =
          hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ p b r (v, w) →
        (o.boundary (F := F) hE₁
            (IsOpen.isOpenEmbedding_subtypeVal (h₀.isClosed_morseContinuationSpaceBoundary hc₀ hc₁
              h₁ hf₀ p r (fun _ ↦ Ioo_subset_Iio_self.trans hdense₀)
              (fun _ ↦ Ioo_subset_Ioi_self.trans hdense₁)).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁
              (fun _ ↦ Ioo_subset_Iio_self.trans hdense₀)
              (fun _ ↦ Ioo_subset_Ioi_self.trans hdense₁))
            rfl z).val =
          -(hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r
              (b, (v.val.1.val.1 : M), (h₁.morseBrokenTrajectorySpaceEquivSlice hf₁
                (Ioo_subset_Ioi_self.trans hdense₁) hbr w : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
              (ULift.up 1)) := by
  have := h₀.compactSpace_morseContinuationSpace (.id M) h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) p r
  have hj := (h₀.isClosed_morseContinuationSpaceBoundary (φ := .id M) (hf₁ := hf₁) hc₀ hc₁ h₁ hf₀ p
    r (fun _ ↦ Ioo_subset_Iio_self.trans hdense₀)
    (fun _ ↦ Ioo_subset_Ioi_self.trans hdense₁)).isOpen_compl.isOpenEmbedding_subtypeVal
  -- Two levels of the families, just below `f₀ p` and just above `f₁ r`.
  obtain ⟨j₀, hgap₀⟩ := hf₀.exists_mem_preimage_Iio_forall_lt_of_subset_closure_range hdense₀
  obtain ⟨j₁, hgap₁⟩ := hf₁.exists_mem_preimage_neg_Iio_forall_gt_of_subset_closure_range hdense₁
  -- The orienting coordinates of the compactified intersection, read on `N(p, r)`.
  obtain ⟨Ψ, hΨ, -⟩ := h.exists_homeomorph_morseContinuationSpace_closure_pairRecords h₀ h₁ hf₀
    hc₀ hc₁ hind hgap₀ hgap₁
  obtain ⟨U, φ, hφ, hQ⟩ := h.exists_isOrientingCoordinates_closure_pairRecords h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁
    hind j₀.property hgap₀ (neg_lt_neg_iff.1 j₁.property) hgap₁
  have hφN := hφ.comp Ψ.continuous Ψ.injective
  refine ⟨-(hφN.comp hj.continuous hj.injective).homologicalOrientation hE₁,
    fun a hpa u v z hz ↦ ?_, fun b hbr v w z hz ↦ ?_⟩ <;>
    rw [HomologicalOrientation.boundary_neg, HomologicalOrientation.neg_apply,
      LocalOrientation.coe_neg]
  · -- At a configuration broken at the source, of sign `1` an incoming end, of sign `-1` an
    -- outgoing one.
    obtain ⟨hmem, hnot, hread⟩ := reading_morseContinuationSpaceSourceComp h hf₀ h₀ h₁ hc₀ hpa
      (by omega) _ (hgap₀ a a.property (hX₀.value_lt_of_mem_morseBrokenTrajectorySpace u.property))
      u v
    replace hread := (hΨ z).trans (hz ▸ hread)
    obtain ⟨hmin, hmax⟩ := (hQ (Ψ z) (by rw [hread]; exact hnot)).1 _ hmem hread
    rcases h.sourceBrokenPairSign_eq_one_or_eq_neg_one h₀ hf₀ hmem (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
      with hs | hs
    · rw [hs, one_smul, neg_eq_iff_eq_neg]
      exact
        hφN.coe_boundary_homologicalOrientation_apply_eq_neg_localHomologyPointClass_of_isLocalMin
          hE₁ hj _ _ z ((hmin hs).comp_continuous Ψ.continuous.continuousAt)
    · rw [hs, neg_one_zsmul, neg_inj]
      exact hφN.coe_boundary_homologicalOrientation_apply_eq_localHomologyPointClass_of_isLocalMax
        hE₁ hj _ _ z ((hmax hs).comp_continuous Ψ.continuous.continuousAt)
  · -- At a configuration broken at the target, of sign `1` an outgoing end, of sign `-1` an
    -- incoming one.
    obtain ⟨hmem, hnot, hread⟩ := reading_morseContinuationSpaceTargetComp h hf₀ h₀ h₁ hc₁
      (by omega) hbr _
      (hgap₁ b b.property (hX₁.value_lt_of_mem_morseBrokenTrajectorySpace w.property)) v w
    replace hread := (hΨ z).trans (hz ▸ hread)
    obtain ⟨hmax, hmin⟩ := (hQ (Ψ z) (by rw [hread]; exact hnot)).2 _ hmem hread
    rcases h.targetBrokenPairSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hmem (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
      with hs | hs
    · rw [hs, one_smul, neg_inj]
      exact hφN.coe_boundary_homologicalOrientation_apply_eq_localHomologyPointClass_of_isLocalMax
        hE₁ hj _ _ z ((hmax hs).comp_continuous Ψ.continuous.continuousAt)
    · rw [hs, neg_one_zsmul, neg_neg, neg_eq_iff_eq_neg]
      exact
        hφN.coe_boundary_homologicalOrientation_apply_eq_neg_localHomologyPointClass_of_isLocalMin
          hE₁ hj _ _ z ((hmin hs).comp_continuous Ψ.continuous.continuousAt)

end Boundary

end TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair
