/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.DegreeZero
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice

/-!
# The DG Morse complex with coefficients in a classical local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X` satisfying the Morse–Smale condition, and let `S` be a twisting chain system
on the spaces `L(x, y)` of broken trajectories, recorded on levels `c`. Its Barraud–Cornea cocycle
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) evaluates the chains of `S` into the chains
on the Moore loops of a space `Y` at `y₀`, through a map `θ : M → Y` sending every critical point
to `y₀`. A classical local system `L` on `Y` is a DG local system concentrated in degree zero
(`TauCeti.classicalDGLocalSystem`), on which a chain of loops acts through its degree-zero part
(`TauCeti.classicalAction`). This file identifies each entry `m x y` of the cocycle, acting on
`L(y₀)`, with the component from `x` to `y` of the Morse boundary with coefficients in the
pullback `θ^* L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap`), up to the
identifications of the fibres `L(y₀) ≅ L(θ x)` along `θ x = y₀`.

* **Loops of records are the images of the trajectories.** Mapped by `θ`, the loop of the record of
  a trajectory has the image of the path class of its trajectory as class
  (`IsAdaptedPseudoGradient.mk_toPath_morseLoopEvaluation`), since the Moore path of the record
  is homotopic to the path traced by the trajectory
  (`IsAdaptedPseudoGradient.homotopic_toPath_morseLevelPath`). In index difference one this is
  read through the bijection of the trajectory space with the middle-level slice
  (`IsAdaptedPseudoGradient.IsMorseSmale.morseBrokenTrajectorySpaceEquivSlice`), on which the
  classical Morse boundary is defined.
* **The degree-zero entries act by transport.** The entry of the Barraud–Cornea cocycle at
  `(x, y)` acts on `L(y₀)` as the sum of the transports along the images under `θ` of the
  trajectories from `x` to `y`, weighted by their coefficients in the `0`-chain of `S`
  (`IsAdaptedPseudoGradient.IsMorseSmale.classicalAction_barraudCorneaCocycle_m`).
* **Classical recovery, entry by entry.** If `S` is graded by the Morse index and gives each
  trajectory of index difference one its sign, the entry at `(x, y)` acts as the component from `x`
  to `y` of the Morse boundary with coefficients in `θ^* L`, read through the identifications
  `L(y₀) ≅ L(θ x)`
  (`IsMorseSmale.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap`).
  Entries between critical points whose indices do not differ by one have nonzero degree and act by
  zero. In characteristic two every sign is `1`, so the hypothesis is that `S` gives every
  trajectory the coefficient `1`
  (`IsMorseSmale.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap_of_charTwo`).

The twisted differential with coefficients concentrated in degree zero is the action of the
entries of the cocycle (`TauCeti.twistedDifferential_trivialGrading_apply`). Assembling the
entrywise identity gives the comparison of complexes.

* **The differentials agree.** Transport along `θ x = y₀` at each critical point `x`
  (`TauCeti.criticalPointsFiberTransportEquiv`) identifies the chains `Crit f → L(y₀)` of the
  twisted complex with the chains of the Morse complex with coefficients in `θ^* L`, and carries
  the twisted differential of the Barraud–Cornea cocycle to the Morse boundary with coefficients
  in `θ^* L`
  (`IsMorseSmale.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary`).
* **`∂² = 0`.** Since the twisted differential squares to zero by the twisting equation, so does
  the Morse boundary with coefficients in `θ^* L`, for every local system `L` on `Y`
  (`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero`). So a signed
  twisting chain system on the trajectory spaces makes the Morse boundary square to zero with
  coefficients in every local system pulled back along `θ`.
* **Classical recovery.** The DG Morse complex with coefficients in `L`, read in degree zero, is
  isomorphic to the Morse complex with coefficients in `θ^* L`
  (`IsMorseSmale.dgMorseComplexClassicalIso`), so DG Morse homology with coefficients concentrated
  in degree zero is Morse homology with local coefficients.
* **Naturality in the local system.** For a morphism `η : L ⟶ L'`, the identification carries the
  map of DG Morse complexes induced by `η` to the map of Morse complexes induced by `θ^* η`
  (`IsMorseSmale.dgMorseComplexClassicalIso_hom_naturality`).
* **Homotopies of the evaluation map.** If `θ` is homotopic to `g : M → Y`, transport along the
  homotopy identifies `θ^* L` with `g^* L`, so the DG Morse complex is isomorphic to the Morse
  complex with coefficients in `g^* L` (`IsMorseSmale.dgMorseComplexClassicalIsoOfHomotopy`). When
  `Y = M` and `θ` is homotopic to the identity, as for the map of Barraud, Damian, Humilière and
  Oancea through the collapse of a tree, this is the Morse complex with coefficients in `L` itself
  (`IsMorseSmale.dgMorseComplexClassicalIsoOfHomotopyId`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `mk_toPath_morseLoopEvaluation`: the loop of the record of a trajectory has as class the image of
  the class of the trajectory.
* `IsMorseSmale.mk_toPath_morseLoopEvaluation_eq_trajectoryPathClass`: the same, through the
  middle-level slice.
* `IsMorseSmale.classicalAction_barraudCorneaCocycle_m`: the entries of index difference one act on
  a classical local system by the weighted transports along the trajectories.
* `IsMorseSmale.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap`,
  `IsMorseSmale.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap_of_charTwo`:
  classical recovery, entry by entry, over any ring for the oriented chain system and in
  characteristic two.
* `IsMorseSmale.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary`:
  transport carries the twisted differential to the Morse boundary with coefficients in `θ^* L`.
* `IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero`: the Morse
  boundary with coefficients in `θ^* L` squares to zero.
* `IsMorseSmale.dgMorseComplexClassicalIso`: the DG Morse complex with coefficients in a classical
  local system is isomorphic to the Morse complex with coefficients in `θ^* L`.
* `IsMorseSmale.dgMorseComplexClassicalIso_hom_naturality`: this isomorphism is natural in the
  local system.
* `IsMorseSmale.dgMorseComplexClassicalIsoOfHomotopy`,
  `IsMorseSmale.dgMorseComplexClassicalIsoOfHomotopyId`: the DG Morse complex is isomorphic to the
  Morse complex with coefficients in `g^* L` for every `g` homotopic to `θ`, and with coefficients
  in `L` when `θ : M → M` is homotopic to the identity.

In the namespace `TauCeti`:

* `criticalPointsFiberTransportEquiv`: the transport of the fibres at the critical points, natural
  in the local system (`criticalPointsFiberTransportEquiv_naturality`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 5.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.
-/

public section

open MulOpposite Set
open scoped ContDiff Manifold

universe u w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

/-! ### Transport of the fibres at the critical points -/

section FiberTransport

variable {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]

/-- **Transport of the fibres at the critical points.** For a map `θ : M → Y` sending every
critical point of `f` to `y₀` and a local system `L` on `Y`, the families of elements of `L(y₀)`
indexed by the critical points are identified with the families `c` with `c x` in the fibre of
the pullback `θ^* L` at each critical point `x`, by the transport along `θ x = y₀`. This
identifies the chains of the twisted complex of the fibre `L(y₀)` with the chains of the Morse
complex with coefficients in `θ^* L`. -/
noncomputable def criticalPointsFiberTransportEquiv
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (L : LocalCoefficientSystem.{u, u, w} R Y) :
    (criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) ≃ₗ[R]
      ((x : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
          (FundamentalGroupoid.mk (x : M))) :=
  LinearEquiv.piCongrRight fun x ↦
    LocalCoefficientSystem.transport L ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))

variable (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (L : LocalCoefficientSystem.{u, u, w} R Y)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
theorem criticalPointsFiberTransportEquiv_apply
    (g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    criticalPointsFiberTransportEquiv hθ L g x =
      LocalCoefficientSystem.transport L ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))
        (g x) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
theorem criticalPointsFiberTransportEquiv_symm_apply
    (c : (x : criticalPoints 𝓘(ℝ, E) f) →
      ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
        (FundamentalGroupoid.mk (x : M)))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    (criticalPointsFiberTransportEquiv hθ L).symm c x =
      (LocalCoefficientSystem.transport L
        ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm (c x) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **Transport matches the gradings.** The transport of the fibres at the critical points
carries the chains of total degree `n` of the twisted complex of `L(y₀)`, concentrated in degree
zero, onto the families supported on the critical points of Morse index `-n`, the chains of
degree `n` of the Morse complex with coefficients in `θ^* L`. -/
theorem map_twistedTotalGrading_criticalPointsFiberTransportEquiv_eq_twistedMorseGrading
    (n : ℤ) :
    (twistedTotalGrading (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀)))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) n).map
        (criticalPointsFiberTransportEquiv hθ L : _ →ₗ[R] _) =
      twistedMorseGrading (E := E) f ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)
        n := by
  ext c
  rw [Submodule.mem_map_equiv, mem_twistedTotalGrading_iff, mem_twistedMorseGrading_iff]
  refine forall_congr' fun x ↦ ?_
  -- The inverse transport vanishes exactly where `c` does.
  have hx : (criticalPointsFiberTransportEquiv hθ L).symm c x = 0 ↔ c x = 0 :=
    LinearEquiv.map_eq_zero_iff (LocalCoefficientSystem.transport L
      ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm
  rw [mem_trivialGrading_iff, hx,
    show n + (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = 0 ↔
      ¬(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) ≠ -n by omega]
  exact imp_iff_not_or.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **Transport of the fibres is natural in the local system**: for a morphism `η : L ⟶ L'`,
transporting a family of `L(y₀)` and then applying `θ^* η` at a critical point is transporting
its image under `η`. -/
theorem criticalPointsFiberTransportEquiv_naturality {L' : LocalCoefficientSystem.{u, u, w} R Y}
    (η : L ⟶ L') (g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).map η).app
        (FundamentalGroupoid.mk (x : M)) (criticalPointsFiberTransportEquiv hθ L g x) =
      criticalPointsFiberTransportEquiv hθ L' (fun x ↦ η.app (FundamentalGroupoid.mk y₀) (g x))
        x := by
  rw [criticalPointsFiberTransportEquiv_apply, criticalPointsFiberTransportEquiv_apply,
    LocalCoefficientSystem.pullback_map_app]
  exact LocalCoefficientSystem.transport_naturality η _ (g x)

end FiberTransport

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}

/-- **The loop of the record of a trajectory is the image of the trajectory.** Let `w` record the
trajectory through `z` from the critical point `x` to the critical point `y ≠ x`. Its loop at `y₀`,
the Moore path of `w` mapped by `θ` (`TauCeti.IsAdaptedPseudoGradient.morseLoopEvaluation`), has as
homotopy class the image under `θ` of the class of the path traced by the trajectory. -/
theorem mk_toPath_morseLoopEvaluation (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : (x : M) ≠ y)
    (w : hX.morseBrokenTrajectoryRecords x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) {z : M}
    (hz : z ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet y)
    (hw : ∀ i, ∃ t, hX.flow t z = w.val i) :
    Path.Homotopic.Quotient.mk (hX.morseLoopEvaluation hf hdense hθ x y w).toPath =
      ((Path.Homotopic.Quotient.mk (Flow.connectingPath hz.1 hz.2)).map θ).cast (hθ x).symm
        (hθ y).symm := by
  have hdense' := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y)
  have hloop : (hX.morseLoopEvaluation hf hdense hθ x y w).toPath =
      ((((hX.morseLevelPath hf hdense' w).toPath.cast (hX.source_morseLevelPath hf hdense' w).symm
        (hX.target_morseLevelPath hf hdense' w).symm).map θ.continuous).cast (hθ x).symm
          (hθ y).symm) := by
    ext s
    simp [MooreLoopSpace.toPath_apply]
  rw [hloop, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq.2 (hX.homotopic_toPath_morseLevelPath hf hdense'
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) hxy hz w hw)]

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {x y : criticalPoints 𝓘(ℝ, E) f}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)

/-- **The loop of a trajectory of index difference one is the image of the trajectory.** Under the
Morse–Smale condition, for `ind x = ind y + 1`, the loop at `y₀` of a point `w` of the trajectory
space from `x` to `y` has as homotopy class the image under `θ` of the path class
`TauCeti.IsAdaptedPseudoGradient.trajectoryPathClass` of the corresponding point of the
middle-level slice, along which the Morse boundary with local coefficients transports. -/
theorem mk_toPath_morseLoopEvaluation_eq_trajectoryPathClass
    (hdense' : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (w : hX.morseBrokenTrajectorySpace c x y) :
    Path.Homotopic.Quotient.mk (hX.morseLoopEvaluation hf hdense' hθ x y
        (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w)).toPath =
      ((hX.trajectoryPathClass (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense' x y) hind w)).map
        θ).cast (hθ x).symm (hθ y).symm := by
  rw [trajectoryPathClass_def]
  exact hX.mk_toPath_morseLoopEvaluation hf hdense' hθ
    (ne_of_manifoldMorseIndex_eq_add_one hind)
    (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w)
    (hX.morseTrajectorySlice_subset x y
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense' x y) hind w).property)
    (h.exists_flow_morseBrokenTrajectorySpaceEquivSlice hf (hdense' x y) hind w)

section ClassicalAction

variable {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}

/-- **Between consecutive indices the Barraud–Cornea cocycle acts on a classical local system by
transport along the trajectories.** Under the Morse–Smale condition, let `ind x = ind y + 1`, and
let `L` be a local system on `Y`, read at `y₀` as a DG local system in degree zero
(`TauCeti.classicalDGLocalSystem`). The entry at `(x, y)` of the Barraud–Cornea cocycle of a
twisting chain system `S` acts on the fibre `L(y₀)` as the sum, over the trajectories from `x` to
`y` read on the middle-level slice, of the transports along their images under `θ`, weighted by
the coefficients of the trajectories in the `0`-chain of `S`. -/
theorem classicalAction_barraudCorneaCocycle_m (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of Y)) {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) :
    classicalAction (x := y₀) L (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) =
      ∑ᶠ z : hX.morseTrajectorySlice x y,
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)
            ((h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind).symm z) •
          (LocalCoefficientSystem.transport L
            (((hX.trajectoryPathClass z).map θ).cast (hθ x).symm (hθ y).symm)).toLinearMap := by
  set e := h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind
  -- A Moore loop acts on the fibre by the transport along its class.
  have hF (w : hX.morseBrokenTrajectorySpace c x y) :
      (L.fiberRightAction (MooreLoopSpace.fundamentalGroupHom y₀ (hX.morseLoopEvaluation hf hdense
        hθ x y (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w)))).unop =
      (LocalCoefficientSystem.transport L
        (((hX.trajectoryPathClass (e w)).map θ).cast (hθ x).symm (hθ y).symm)).toLinearMap := by
    rw [← h.mk_toPath_morseLoopEvaluation_eq_trajectoryPathClass hf hind hdense hθ w]
    ext v
    rw [MooreLoopSpace.fundamentalGroupHom_apply, LocalCoefficientSystem.fiberRightAction_apply,
      unop_op, inv_inv, LocalCoefficientSystem.monodromyRepresentation_apply, LinearEquiv.coe_coe,
      LocalCoefficientSystem.transport_apply]
  rw [classicalAction_op_apply, loopChainToGroupAlgebra_barraudCorneaCocycle_m, map_finsuppSum]
  simp only [MonoidAlgebra.lift_single]
  rw [MulOpposite.unop_finsuppSum]
  simp only [MulOpposite.unop_smul, hF, Finsupp.sum]
  rw [← finsum_eq_sum_of_support_subset _
    (s := (NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)).support) fun w hw ↦ ?_,
    ← finsum_comp_equiv e.symm]
  · simp only [Equiv.apply_symm_apply]
  · simpa using left_ne_zero_of_smul hw

/-- **Classical recovery.** Under the Morse–Smale condition, let the index of the twisting chain
system `S` be the Morse index, and let `S` give each trajectory between critical points of
consecutive index its sign for the orientations `𝔬` in its `0`-chain, as the fundamental chains
of the oriented trajectory spaces of index difference one do. Then, for a local system `L` on `Y`
read at `y₀` as a DG local system in degree zero, the entry at `(x, y)` of the Barraud–Cornea
cocycle acts on `L(y₀)` as the component from `x` to `y` of the Morse boundary of `f` with
coefficients in the pullback `θ^* L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap`),
read through the identifications `L(y₀) ≅ L(θ x)` along `θ x = y₀`. -/
theorem classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (𝔬 : MorseOrientation f X)
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
    (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of Y)) (x y : criticalPoints 𝓘(ℝ, E) f) :
    classicalAction (x := y₀) L (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) =
      (LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).symm.toLinearMap ∘ₗ
        hX.twistedMorseBoundaryMap 𝔬 ((LocalCoefficientSystem.pullback θ).obj L) x y ∘ₗ
          (LocalCoefficientSystem.transport L
            ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).toLinearMap := by
  by_cases hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
  · have := (h.finite_morseTrajectorySlice hf hxy).to_subtype
    -- Conjugating by the identifications of the fibres is additive.
    let φ : ((((LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of Y) θ).obj L).obj
          (FundamentalGroupoid.mk (x : M))) →ₗ[R]
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) (Y := TopCat.of Y) θ).obj L).obj
          (FundamentalGroupoid.mk (y : M))) →+
          Module.End R (L.obj (FundamentalGroupoid.mk y₀)) :=
      AddMonoidHom.mk' (fun g ↦ (LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).symm.toLinearMap ∘ₗ g ∘ₗ
            (LocalCoefficientSystem.transport L
              ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).toLinearMap)
        -- The pulled-back fibres are fibres of `L` only up to unfolding the pullback, which `simp`
        -- does not see through; the composite is additive by `map_add` of the outer map.
        fun g g' ↦ LinearMap.ext fun v ↦ (map_add (LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).symm _ _ :)
    rw [h.classicalAction_barraudCorneaCocycle_m hf hdense hθ hc S L hxy,
      twistedMorseBoundaryMap_of_morseIndex_eq_add_one hxy]
    -- `φ` is a local definition, so the right side is `φ` of the sum only after unfolding it;
    -- no rewrite folds the composite back into `φ`.
    change _ = φ _
    rw [map_finsum φ (Set.toFinite _)]
    refine finsum_congr fun z ↦ ?_
    rw [map_zsmul, hS x y hxy, Equiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
    congr 1
    simp only [φ, AddMonoidHom.mk'_apply, LocalCoefficientSystem.pullback_transport]
    rw [LocalCoefficientSystem.transport_cast L _ (hθ x).symm (hθ y).symm, LinearEquiv.coe_trans,
      LinearEquiv.coe_trans]
    -- The two sides differ only by unfolding the pulled-back fibres to fibres of `L`.
    rfl
  · rw [twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hxy,
      classicalAction_eq_zero L (loopChainToGroupAlgebra_eq_zero_of_mem (i := ind y - ind x + 1)
        (by rw [hind, hind]; omega) ((hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded x y))]
    -- As for `φ`, the pulled-back fibres are fibres of `L` only up to unfolding the pullback, so
    -- `LinearMap.comp_zero` does not match syntactically; compare the maps pointwise instead.
    ext
    exact (map_zero (LocalCoefficientSystem.transport L
      ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).symm).symm

/-- **Classical recovery modulo two.** In characteristic two the signs of the trajectories are
`1`. So if the `0`-chains of `S` give every trajectory between critical points of consecutive
index the coefficient `1`, as the mod-two fundamental chains of the finite trajectory spaces do,
the Barraud–Cornea cocycle acts on a classical local system as the Morse boundary with
coefficients in the pullback, for every choice of orientations. -/
theorem classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap_of_charTwo [CharP R 2]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (hS : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
        ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1)
    (𝔬 : MorseOrientation f X) (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of Y))
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    classicalAction (x := y₀) L (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) =
      (LocalCoefficientSystem.transport L
          ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ y))).symm.toLinearMap ∘ₗ
        hX.twistedMorseBoundaryMap 𝔬 ((LocalCoefficientSystem.pullback θ).obj L) x y ∘ₗ
          (LocalCoefficientSystem.transport L
            ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).toLinearMap := by
  refine h.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap hf hdense hθ hc hind S
    𝔬 (fun x y hxy w ↦ ?_) L x y
  rw [hS x y hxy w]
  rcases trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart y)
    (op := 𝔬.orientation x) (oq := 𝔬.orientation y) (hpq := hxy) h hf
    (hX.morseTrajectorySlice_subset x y
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w).property) with hs | hs <;>
    rw [hs]
  · exact Int.cast_one.symm
  · rw [Int.cast_neg, Int.cast_one, CharTwo.neg_eq]

end ClassicalAction

/-! ### The DG Morse complex with coefficients in a classical local system -/

section Complex

variable {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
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

include hθ hS

/-- **The Barraud–Cornea cocycle acts on a classical local system as the twisted Morse boundary.**
Under the Morse–Smale condition, let `S` be a twisting chain system graded by the Morse index that
gives each trajectory between critical points of consecutive index its sign for the orientations
`𝔬`. For a local system `L` on `Y`, read at `y₀` as a DG local system concentrated in degree zero
(`TauCeti.classicalDGLocalSystem`), the transport of the fibres at the critical points
(`TauCeti.criticalPointsFiberTransportEquiv`) carries the twisted differential of the
Barraud–Cornea cocycle of `S` on the chains `Crit f → L(y₀)` to the Morse boundary of `f` with
coefficients in `θ^* L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`). -/
theorem criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary
    (g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) :
    criticalPointsFiberTransportEquiv hθ L
        (twistedDifferential (hX.barraudCorneaCocycle hf hdense hθ hc S).m
          (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀))) 0 g) =
      hX.twistedMorseBoundary 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (criticalPointsFiberTransportEquiv hθ L g) := by
  have := hf.finite_criticalPoints.to_subtype
  funext y
  rw [twistedMorseBoundary_apply, finsum_eq_sum_of_fintype,
    criticalPointsFiberTransportEquiv_apply, twistedDifferential_trivialGrading_apply,
    LinearMap.zero_apply, zero_add, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  -- Each entry of the cocycle acts as the conjugate of the component of the twisted boundary.
  rw [op_smul_eq_classicalAction,
    h.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap hf hdense hθ hc
      (fun _ ↦ rfl) S 𝔬 hS L x y]
  -- The fibres of `θ^* L` are those of `L` only up to unfolding the pullback, so the remaining
  -- cancellation of a transport against its inverse is applied in term mode.
  exact LinearEquiv.apply_symm_apply _ _

/-- **`∂² = 0` for the Morse boundary with coefficients in a pullback.** Under the Morse–Smale
condition, if a twisting chain system `S` graded by the Morse index gives each trajectory between
critical points of consecutive index its sign for the orientations `𝔬`, then for every local
system `L` on `Y` the Morse boundary of `f` with coefficients in `θ^* L` squares to zero: through
the transport of the fibres at the critical points it is the twisted differential of the
Barraud–Cornea cocycle of `S`, which squares to zero by the twisting equation. -/
theorem twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero :
    hX.twistedMorseBoundary 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf ∘ₗ
        hX.twistedMorseBoundary 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)
          hf = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨g, rfl⟩ := (criticalPointsFiberTransportEquiv hθ L).surjective c
  rw [LinearMap.comp_apply,
    ← h.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary
      hf hdense hθ hc S 𝔬 hS L,
    ← h.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary
      hf hdense hθ hc S 𝔬 hS L,
    LinearMap.zero_apply]
  exact (congrArg _ ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedDifferential_sq_zero
    0 (isDGRightModule_fiber L) g)).trans (map_zero _)

/-- The degreewise identification of the DG Morse complex with coefficients in a classical local
system with the Morse complex with local coefficients: the transport of the fibres at the critical
points, restricted to the chains of each degree. -/
private noncomputable def dgMorseComplexClassicalXEquiv (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X n ≃ₗ[R]
      (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS L)).X n :=
  (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
      (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n).trans
    (((criticalPointsFiberTransportEquiv hθ L).ofSubmodules _ _
      (map_twistedTotalGrading_criticalPointsFiberTransportEquiv_eq_twistedMorseGrading hθ L
        n)).trans
        (twistedMorseComplexXEquiv hf _ n).symm)

private theorem twistedMorseComplexXEquiv_dgMorseComplexClassicalXEquiv (n : ℤ)
    (g : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X n) :
    (twistedMorseComplexXEquiv hf _ n
        (dgMorseComplexClassicalXEquiv h hf hdense hθ hc S 𝔬 hS L n g) :
          (x : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (x : M))) =
      criticalPointsFiberTransportEquiv hθ L
        (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n g) :=
  -- The composite of linear equivalences unfolds to the transport of `g`, read back through the
  -- inverse of `twistedMorseComplexXEquiv`.
  congrArg Subtype.val (LinearEquiv.apply_symm_apply (twistedMorseComplexXEquiv hf _ n) _)

/-- **The DG Morse complex with coefficients in a classical local system is the Morse complex with
local coefficients.** Under the Morse–Smale condition, let `S` be a twisting chain system graded
by the Morse index that gives each trajectory between critical points of consecutive index its
sign for the orientations `𝔬`. For a local system `L` on `Y`, the DG Morse complex of `S` with
coefficients in `L`, read at `y₀` as a DG local system concentrated in degree zero
(`TauCeti.classicalDGLocalSystem`), is isomorphic to the Morse complex of `f` with coefficients
in `θ^* L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`), through the transport of the
fibres at the critical points (`TauCeti.criticalPointsFiberTransportEquiv`). So their cohomologies
agree: DG Morse homology with coefficients concentrated in degree zero is Morse homology with
local coefficients. -/
noncomputable def dgMorseComplexClassicalIso :
    hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L) ≅
      hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (dgMorseComplexClassicalXEquiv h hf hdense hθ hc S 𝔬 hS L n).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (LinearMap.ext fun g ↦
        (twistedMorseComplexXEquiv hf _ (i + 1)).injective (Subtype.ext ?_))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
      -- Both composites send `g` to the transport of its twisted differential.
      rw [twistedMorseComplexXEquiv_d_of_add_one_eq hf _ rfl,
        twistedMorseComplexXEquiv_dgMorseComplexClassicalXEquiv,
        twistedMorseComplexXEquiv_dgMorseComplexClassicalXEquiv,
        ← h.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary
          hf hdense hθ hc S 𝔬 hS L]
      -- The differential of the DG Morse complex is, by definition, that of the twisted complex.
      exact congrArg _ (twistedCochainComplexXEquiv_d _ _ _ i g).symm

/-- On the chains of degree `n`, the isomorphism of the DG Morse complex with coefficients in a
classical local system with the Morse complex with local coefficients is the transport of the
fibres at the critical points. -/
theorem twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f (n : ℤ)
    (g : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X n) :
    (twistedMorseComplexXEquiv hf _ n
        (((dgMorseComplexClassicalIso h hf hdense hθ hc S 𝔬 hS L).hom.f n).hom g) :
          (x : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (x : M))) =
      criticalPointsFiberTransportEquiv hθ L
        (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n g) :=
  -- The component of the isomorphism is `dgMorseComplexClassicalXEquiv` read as a morphism of
  -- modules.
  twistedMorseComplexXEquiv_dgMorseComplexClassicalXEquiv h hf hdense hθ hc S 𝔬 hS L n g

/-- On the chains of degree `n`, the inverse of the isomorphism of the DG Morse complex with
coefficients in a classical local system with the Morse complex with local coefficients is the
inverse transport of the fibres at the critical points. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexClassicalIso_inv_f (n : ℤ)
    (b : (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)
      hf (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
        hS L)).X n) :
    (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) n
        (((dgMorseComplexClassicalIso h hf hdense hθ hc S 𝔬 hS L).inv.f n).hom b) :
          criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) =
      (criticalPointsFiberTransportEquiv hθ L).symm
        (twistedMorseComplexXEquiv hf _ n b :
          (x : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (x : M))) := by
  rw [LinearEquiv.eq_symm_apply,
    ← h.twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f hf hdense hθ hc S 𝔬 hS L n]
  -- The component of the isomorphism undoes that of its inverse.
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, CategoryTheory.Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply]

open CategoryTheory in
/-- **Classical recovery is natural in the local system.** For a morphism `η : L ⟶ L'` of local
systems on `Y`, the identification
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso` of the DG Morse complex
with coefficients in `L` with the Morse complex with coefficients in `θ^* L` carries the map of DG
Morse complexes induced by `η`, acting on the fibre at `y₀`, to the map of Morse complexes induced
by `θ^* η`, acting on the fibres at the critical points. -/
@[reassoc]
theorem dgMorseComplexClassicalIso_hom_naturality {L' : LocalCoefficientSystem.{u, u, w} R Y}
    (η : L ⟶ L') :
    (hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        ((classicalDGLocalSystemFunctor R y₀).map η) ≫
      (h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS L').hom =
    (h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS L).hom ≫
      h.twistedMorseComplexMap hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬 hS L)
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬 hS
          L')
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).map η) :=
  twistedMorseComplex_hom_ext hf _ fun n g ↦ funext fun x ↦ by
    -- The source of the functor's map is the DG Morse complex of `L` only up to unfolding the two
    -- functors, so the goal is not rewritten: the equation is assembled from the component
    -- formulas by `Eq.trans`, from left to right. On the left, the identification of `L'` after
    -- the functor's map, which applies `classicalDGLocalSystemMap η` to the coefficients.
    refine (congrFun (twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f h hf hdense hθ hc S
      𝔬 hS L' n ((((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        ((classicalDGLocalSystemFunctor R y₀).map η)).f n).hom g)) x).trans <|
      (congrArg (fun g' ↦ criticalPointsFiberTransportEquiv hθ L' g' x)
        (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply
          (m := hX.barraudCorneaCocycle hf hdense hθ hc S) (isDGRightModule_fiber L)
          (isDGRightModule_fiber L') (classicalDGLocalSystemMap η) n g)).trans <|
      (congrArg (fun g' ↦ criticalPointsFiberTransportEquiv hθ L' g' x)
        (funext fun y ↦ classicalDGLocalSystemMap_apply η _)).trans ?_
    -- Transport commutes with `η`; on the right, the map of Morse complexes applies `θ^* η` after
    -- the identification of `L`.
    exact (criticalPointsFiberTransportEquiv_naturality hθ L η _ x).symm.trans <|
      (congrArg (((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).map η).app
          (FundamentalGroupoid.mk (x : M)))
        (congrFun (twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f h hf hdense hθ hc S
          𝔬 hS L n g) x).symm).trans
        (twistedMorseComplexXEquiv_twistedMorseComplexMap_f_apply hf _ h
          (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬 hS
            L') _ n _ x).symm

/-- **`∂² = 0` for the Morse boundary with coefficients in a pullback along a map homotopic to
`θ`.** Under the hypotheses of
`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero`, for every map
`g : M → Y` homotopic to `θ` the Morse boundary with coefficients in `g^* L` squares to zero, since
`g^* L` is isomorphic to `θ^* L`. -/
theorem twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero_of_homotopy
    {g : C(M, Y)} (H : θ.Homotopy g) :
    hX.twistedMorseBoundary 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) g).obj L) hf ∘ₗ
        hX.twistedMorseBoundary 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) g).obj L)
          hf = 0 :=
  h.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_of_iso hf
    (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬 hS L)
    ((LocalCoefficientSystem.pullbackHomotopyIso (X := TopCat.of M) H).app L)

open CategoryTheory in
/-- **Classical recovery along a homotopy of the evaluation map.** If `θ` is homotopic to a map
`g : M → Y`, the DG Morse complex with coefficients in `L`, read at `y₀` as a DG local system
concentrated in degree zero, is isomorphic to the Morse complex with coefficients in `g^* L`:
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso` followed by the
isomorphism of Morse complexes induced by the transport along the homotopy
(`TauCeti.LocalCoefficientSystem.pullbackHomotopyIso`). -/
noncomputable def dgMorseComplexClassicalIsoOfHomotopy {g : C(M, Y)} (H : θ.Homotopy g) :
    hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L) ≅
      hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) g).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero_of_homotopy hf hdense hθ
          hc S 𝔬 hS L H) :=
  h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS L ≪≫
    h.twistedMorseComplexIso hf _ _
      ((LocalCoefficientSystem.pullbackHomotopyIso (X := TopCat.of M) H).app L)

open CategoryTheory in
/-- The isomorphism of classical recovery along a homotopy is `dgMorseComplexClassicalIso`
followed by the map of Morse complexes induced by the transport along the homotopy. -/
@[simp]
theorem dgMorseComplexClassicalIsoOfHomotopy_hom {g : C(M, Y)} (H : θ.Homotopy g) :
    (h.dgMorseComplexClassicalIsoOfHomotopy hf hdense hθ hc S 𝔬 hS L H).hom =
      (h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS L).hom ≫
        h.twistedMorseComplexMap hf _ _
          ((LocalCoefficientSystem.pullbackHomotopyIso (X := TopCat.of M) H).hom.app L) := by
  rw [dgMorseComplexClassicalIsoOfHomotopy, Iso.trans_hom, twistedMorseComplexIso_hom, Iso.app_hom]

end Complex

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

/-! ### Classical recovery when the evaluation map is homotopic to the identity -/

namespace TauCeti.IsAdaptedPseudoGradient.IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {θ : C(M, TopCat.of M)} {y₀ : M} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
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
  (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of M))

include hθ hS in
/-- **`∂² = 0` with coefficients in every local system.** Under the hypotheses of
`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero`, with `Y = M` and
the map `θ : M → M` homotopic to the identity, the Morse boundary with coefficients in any local
system `L` on `M` squares to zero, since `L` is isomorphic to `θ^* L`. -/
theorem twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_of_homotopy_id
    (H : θ.Homotopy (ContinuousMap.id M)) :
    hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0 :=
  h.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_of_iso hf
    (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero_of_homotopy hf hdense hθ hc
      S 𝔬 hS L H)
    ((LocalCoefficientSystem.pullbackIdIso (TopCat.of M)).app L)

open CategoryTheory in
/-- **Classical recovery when the evaluation map is homotopic to the identity.** Let `θ : M → M`,
sending every critical point of `f` to `y₀`, be homotopic to the identity, as is the collapse of
a tree joining the critical points used by Barraud, Damian, Humilière and Oancea. Then for every
local system `L` on `M`, the DG Morse complex with coefficients in `L`, read at `y₀` as a DG local
system concentrated in degree zero, is isomorphic to the Morse complex with coefficients in `L`
itself: `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIsoOfHomotopy`
followed by the identification of the pullback along the identity with `L`
(`TauCeti.LocalCoefficientSystem.pullbackIdIso`). So DG Morse homology with coefficients
concentrated in degree zero is Morse homology with the same local coefficients. -/
noncomputable def dgMorseComplexClassicalIsoOfHomotopyId (H : θ.Homotopy (ContinuousMap.id M)) :
    hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L) ≅
      hX.twistedMorseComplex 𝔬 L hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_of_homotopy_id hf hdense hθ hc S
          𝔬 hS L H) :=
  h.dgMorseComplexClassicalIsoOfHomotopy hf hdense hθ hc S 𝔬 hS L H ≪≫
    h.twistedMorseComplexIso hf _ _ ((LocalCoefficientSystem.pullbackIdIso (TopCat.of M)).app L)

open CategoryTheory in
/-- The isomorphism of classical recovery for an evaluation map homotopic to the identity is the
isomorphism along the homotopy followed by the map of Morse complexes induced by the
identification of the pullback along the identity with `L`. -/
@[simp]
theorem dgMorseComplexClassicalIsoOfHomotopyId_hom (H : θ.Homotopy (ContinuousMap.id M)) :
    (h.dgMorseComplexClassicalIsoOfHomotopyId hf hdense hθ hc S 𝔬 hS L H).hom =
      (h.dgMorseComplexClassicalIsoOfHomotopy hf hdense hθ hc S 𝔬 hS L H).hom ≫
        h.twistedMorseComplexMap hf _ _
          ((LocalCoefficientSystem.pullbackIdIso (TopCat.of M)).hom.app L) := by
  rw [dgMorseComplexClassicalIsoOfHomotopyId, Iso.trans_hom, twistedMorseComplexIso_hom,
    Iso.app_hom]

end TauCeti.IsAdaptedPseudoGradient.IsMorseSmale
