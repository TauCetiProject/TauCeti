/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Sequence
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.CollapsePoints
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Perturbation
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing

/-!
# Direct maps between DG Morse data

Let `W₀` and `W₁` be regions of closed manifolds `M` and `M'`, with maps `φ₀ : W₀ → Y` and
`φ₁ : W₁ → Y` to a based space, let `j : W₀ → W₁` be a map, and let `Hj` be a homotopy from `φ₀` to
`φ₁ ∘ j`. For a DG local system `𝓕` on `(Y, y₀)`, `j` and `Hj` induce a map from the homology of
`W₀` with coefficients in `φ₀^* 𝓕` to that of `W₁` with coefficients in `φ₁^* 𝓕`. This file
constructs a chain map for it between the DG Morse complexes of two DG Morse data `D₀` and `D₁`
(`TauCeti.DGMorseRegionDatum`).

The map `j` need not be transverse to the stable manifolds of `D₁`, and the evaluation map of `D₁`
need not send the images of the critical points of `D₀` to `y₀`. A **direct map datum**
(`TauCeti.DGMorseRegionDatum.DirectMapDatum`) supplies

* a Morse–Smale map `M → M'` of class `C¹` sending `W₀` into `W₁`, and a homotopy from `j` to it
  through maps `W₀ → W₁`;
* a map `W₁ → Y`, and a homotopy to it from the evaluation map of `D₁`, which sends to `y₀` the
  critical points of `D₁` in `W₁` and the images of those of `D₀` in `W₀`;
* a continuation chain system along the Morse–Smale map which represents the fundamental classes of
  the continuation spaces, and marked homotopies for the two changes of evaluation map.

Direct map data are only defined with coefficients in a ring whose only unit is `1`, such as
`ZMod 2`. Over a ring with other units, such as `ℤ`, the fundamental classes of the continuation
spaces would have to be the ones induced by orientations of the unstable manifolds of `D₀` and `D₁`;
arbitrary fundamental classes could change the signs of the direct map.

Its **direct cocycle** (`TauCeti.DGMorseRegionDatum.DirectMapDatum.cocycle`) is the composite of the
continuation cocycle along the Morse–Smale map with the continuation cocycles of the changes of
evaluation maps before and after it. The first of these uses the composite of all the recorded
homotopies, `Hj` included. The homotopies are data because two homotopies between the same maps can
induce different maps in homology: a self-homotopy of `φ₀` acts on the homology of `W₀` with
coefficients in `φ₀^* 𝓕`.

Direct map data exist for every smooth map `M → M'` sending `W₀` into `W₁`, if `W₁` is open and no
critical point of the Morse function of `D₁` lies on its frontier
(`TauCeti.DGMorseRegionDatum.nonempty_directMapDatum`).

Finally, a sequence of DG Morse data and direct map data between consecutive ones has a
**direct system** (`TauCeti.DGMorseRegionDatum.directSystem`), a continuation system over `ℕ`. The
direct limit of its cohomology is the DG Morse homology of the sequence of regions. For the
finite-dimensional approximations of a free loop space, it is the DG Morse homology of the free loop
space.

## Main definitions

* `TauCeti.DGMorseRegionDatum.cocycle`: the Barraud–Cornea cocycle of a DG Morse datum.
* `TauCeti.DGMorseRegionDatum.DirectMapDatum`: the choices from which a direct map is built.
* `TauCeti.DGMorseRegionDatum.DirectMapDatum.cocycle`,
  `TauCeti.DGMorseRegionDatum.DirectMapDatum.hom`: the direct cocycle, and the direct map, a natural
  transformation of functors of the DG local system.
* `TauCeti.DGMorseRegionDatum.directSystem`: the continuation system of a sequence.

## Main results

* `TauCeti.DGMorseRegionDatum.nonempty_directMapDatum`: existence of direct map data.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9 and 13.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace DGMorseRegionDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y}
  {k : Type} [CommRing k]

/-! ### The Barraud–Cornea cocycle of a DG Morse datum -/

/-- **The Barraud–Cornea cocycle of a DG Morse datum**: the cocycle of its region, whose twisted
complexes are the DG Morse complexes of the datum. -/
@[expose] def cocycle (D : DGMorseRegionDatum E φ₀ y₀ k) [DecidablePred (· ∈ W₀)] :
    TwistingCocycle (R := k) (A := loopChainAlgebra Y y₀ k)
      (cubicalChainGrading (MooreLoopSpace Y y₀) k)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) k)
      (criticalPointsIn 𝓘(ℝ, E) D.morseFunction W₀)
      fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (x : M) : ℤ) :=
  D.isAdapted.regionBarraudCorneaCocycle D.isMorse D.subset_closure_range_level
    D.isSublevelSaturated D.level_ne D.eval_eq D.chainSystem

/-- The DG Morse complexes of a DG Morse datum are the twisted complexes of its Barraud–Cornea
cocycle. -/
theorem complexFunctor_eq_twistedCochainComplexFunctor (D : DGMorseRegionDatum E φ₀ y₀ k)
    [DecidablePred (· ∈ W₀)] :
    D.complexFunctor.{uM} =
      D.cocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k) :=
  (rfl)

/-! ### Direct map data -/

/-- **A direct map datum** between DG Morse data `D₀` and `D₁` of regions `W₀` and `W₁`, along a map
`j : W₀ → W₁` and a homotopy `Hj` from `φ₀` to `φ₁ ∘ j`: a Morse–Smale map homotopic to `j`, a
change of the evaluation map of `D₁` which sends the images of the critical points of `D₀` to `y₀`
as well, and chain systems on the spaces of continuation trajectories and of marked trajectories.

The coefficient ring `k` is required to have `1` as its only unit, such as `ZMod 2`: the
fundamental classes of the continuation spaces are then unique, and the direct map is determined by
`j` and `Hj`. Over a ring with other units they would have to be induced by orientations. -/
structure DirectMapDatum [Subsingleton kˣ] (D₀ : DGMorseRegionDatum E φ₀ y₀ k)
    (D₁ : DGMorseRegionDatum E' φ₁ y₀ k)
    [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] (j : C(W₀, W₁))
    (Hj : φ₀.Homotopy (φ₁.comp j)) where
  /-- The Morse–Smale map. -/
  map : C(M, M')
  contMDiff_map : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 map
  isMorseSmaleMap : IsAdaptedPseudoGradient.IsMorseSmaleMap D₀.isAdapted D₁.isAdapted map
  mapsTo : MapsTo map W₀ W₁
  /-- The homotopy from `j` to the Morse–Smale map, through maps `W₀ → W₁`. -/
  mapHomotopy : j.Homotopy (map.mapsToRestrict mapsTo)
  /-- The changed evaluation map of `W₁`. -/
  eval : C(W₁, Y)
  /-- The homotopy from the evaluation map of `D₁` to the changed one. -/
  evalHomotopy : D₁.eval.Homotopy eval
  eval_eq : ∀ x : criticalPointsIn 𝓘(ℝ, E') D₁.morseFunction W₁, eval ⟨x, x.property⟩ = y₀
  eval_map_eq : ∀ x : criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀,
    eval.comp (map.mapsToRestrict mapsTo) ⟨x, x.property⟩ = y₀
  /-- The marked homotopy for the change of evaluation map on `W₀`. -/
  sourceMarkedHomotopy : (D₀.isAdapted.regionChainSystem D₀.isMorse D₀.subset_closure_range_level
      D₀.isSublevelSaturated D₀.level_ne D₀.chainSystem).MarkedHomotopy
    (D₀.isAdapted.length_regionLevelPath_morseBrokenTrajectorySpaceComp D₀.isMorse
      D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne)
  /-- The marked homotopy for the change of evaluation map on `W₁`. -/
  targetMarkedHomotopy : (D₁.isAdapted.regionChainSystem D₁.isMorse D₁.subset_closure_range_level
      D₁.isSublevelSaturated D₁.level_ne D₁.chainSystem).MarkedHomotopy
    (D₁.isAdapted.length_regionLevelPath_morseBrokenTrajectorySpaceComp D₁.isMorse
      D₁.subset_closure_range_level D₁.isSublevelSaturated D₁.level_ne)
  /-- The chain system on the continuation spaces along the Morse–Smale map. -/
  chainSystem : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
        (y : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
      TopCat.of (D₀.isAdapted.morseContinuationSpace map D₁.isAdapted D₁.isMorse D₀.level D₁.level
        x y))
    (fun (x y : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
        (z : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
      D₀.isAdapted.morseContinuationSpaceSourceComp map D₁.isAdapted D₁.isMorse D₀.level_ne x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
        (y z : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
      D₀.isAdapted.morseContinuationSpaceTargetComp map D₁.isAdapted D₁.isMorse D₁.level_ne x y z)
    D₀.chainSystem D₁.chainSystem
  exists_isRepresenting : ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
      (y : criticalPoints 𝓘(ℝ, E') D₁.morseFunction),
      ((TopPair.ofSubset
        (X := TopCat.of (D₀.isAdapted.morseContinuationSpace map D₁.isAdapted D₁.isMorse D₀.level
          D₁.level x y))
        (D₀.isAdapted.morseContinuationSpaceBoundary map D₁.isAdapted D₁.isMorse D₀.level D₁.level
          x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) D₀.morseFunction x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E') D₁.morseFunction y).toNat,
    (∀ x y, IsFundamentalClassRel (ν x y)) ∧
      chainSystem.IsRepresenting
        (N := fun (x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
            (y : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
          TopCat.of (D₀.isAdapted.morseContinuationSpace map D₁.isAdapted D₁.isMorse D₀.level
            D₁.level x y))
        (fun x y ↦ D₀.isAdapted.morseContinuationSpaceBoundary map D₁.isAdapted D₁.isMorse D₀.level
          D₁.level x y) ν

namespace DirectMapDatum

variable [Subsingleton kˣ] {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] {j : C(W₀, W₁)}
  {Hj : φ₀.Homotopy (φ₁.comp j)} (T : D₀.DirectMapDatum D₁ j Hj)

/-- **The homotopy of evaluation maps on `W₀`** of a direct map datum: from the evaluation map of
`D₀` back to `φ₀`, to `φ₁ ∘ j` by `Hj`, to `φ₁` composed with the Morse–Smale map, and to the
changed evaluation map of `W₁` composed with it. -/
def sourceHomotopy : D₀.eval.Homotopy (T.eval.comp (T.map.mapsToRestrict T.mapsTo)) :=
  D₀.evalHomotopy.symm.trans <| Hj.trans <|
    ((ContinuousMap.Homotopy.refl φ₁).comp T.mapHomotopy).trans <|
      (D₁.evalHomotopy.trans T.evalHomotopy).compContinuousMap _

/-- The homotopy of evaluation maps on `W₀` is the concatenation of the recorded homotopies. -/
theorem sourceHomotopy_def :
    T.sourceHomotopy =
      D₀.evalHomotopy.symm.trans (Hj.trans
        (((ContinuousMap.Homotopy.refl φ₁).comp T.mapHomotopy).trans
          ((D₁.evalHomotopy.trans T.evalHomotopy).compContinuousMap _))) :=
  (rfl)

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E') D₁.morseFunction)]

/-- **The direct cocycle** of a direct map datum, from the Barraud–Cornea cocycle of `D₀` to that of
`D₁`: the continuation cocycle of the homotopy `sourceHomotopy`, followed by the continuation
cocycle along the Morse–Smale map, followed by the continuation cocycle of the homotopy from the
changed evaluation map of `W₁` back to that of `D₁`. -/
def cocycle : ContinuationCocycle D₀.cocycle D₁.cocycle :=
  ((D₀.isAdapted.regionCollapseCocycle D₀.isMorse D₀.subset_closure_range_level
      D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq T.sourceHomotopy
      T.sourceMarkedHomotopy).comp (loopChain_isDGAlgebra Y y₀ k)
    (D₀.isAdapted.regionContinuationCocycle T.map D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated
      D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₀.level_ne
      D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level T.eval_map_eq
      T.eval_eq T.chainSystem)).comp (loopChain_isDGAlgebra Y y₀ k)
    (D₁.isAdapted.regionCollapseCocycle D₁.isMorse D₁.subset_closure_range_level
      D₁.isSublevelSaturated D₁.level_ne T.eval_eq D₁.eval_eq T.evalHomotopy.symm
      T.targetMarkedHomotopy)

/-- The direct cocycle of a direct map datum is the composite of its three continuation
cocycles. -/
theorem cocycle_def :
    T.cocycle =
      ((D₀.isAdapted.regionCollapseCocycle D₀.isMorse D₀.subset_closure_range_level
          D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq T.sourceHomotopy
          T.sourceMarkedHomotopy).comp (loopChain_isDGAlgebra Y y₀ k)
        (D₀.isAdapted.regionContinuationCocycle T.map D₁.isAdapted D₁.isMorse
          D₀.isSublevelSaturated D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale
          D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
          D₁.subset_closure_range_level T.eval_map_eq T.eval_eq T.chainSystem)).comp
        (loopChain_isDGAlgebra Y y₀ k)
        (D₁.isAdapted.regionCollapseCocycle D₁.isMorse D₁.subset_closure_range_level
          D₁.isSublevelSaturated D₁.level_ne T.eval_eq D₁.eval_eq T.evalHomotopy.symm
          T.targetMarkedHomotopy) :=
  (rfl)

/-- **The direct map** of a direct map datum: the morphism of DG Morse complexes induced by its
direct cocycle, natural in the DG local system. -/
def hom : D₀.complexFunctor.{uM} ⟶ D₁.complexFunctor where
  app 𝓕 := T.cocycle.continuationHom 𝓕.isDGRightModule
  naturality 𝓕 𝓖 ψ := (T.cocycle.continuationHom_twistedCochainComplexMap 𝓕.isDGRightModule
    𝓖.isDGRightModule ψ).symm

/-- The direct map at a DG local system is the continuation map of the direct cocycle. -/
@[simp]
theorem hom_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    T.hom.app 𝓕 = T.cocycle.continuationHom 𝓕.isDGRightModule :=
  (rfl)

end DirectMapDatum

/-! ### Existence -/

/-- **Direct map data exist along smooth maps.** Let `D₀` and `D₁` be DG Morse data of regions `W₀`
of `M` and `W₁` of `M'`, with coefficients in a ring whose only unit is `1`, such as `ZMod 2`. Let
`W₁` be open, with no critical point of the Morse function of `D₁` on its frontier. Then every
smooth map `g : M → M'` sending `W₀` into `W₁`, with a homotopy from `φ₀` to `φ₁ ∘ g`, has a direct
map datum from `D₀` to `D₁`. -/
theorem nonempty_directMapDatum [Subsingleton kˣ] (D₀ : DGMorseRegionDatum E φ₀ y₀ k)
    (D₁ : DGMorseRegionDatum E' φ₁ y₀ k) [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
    (hW₁ : IsOpen W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) D₁.morseFunction x ≠ 0) {g : C(M, M')}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) (hgW : MapsTo g W₀ W₁)
    (Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hgW))) :
    Nonempty (D₀.DirectMapDatum D₁ (g.mapsToRestrict hgW) Hj) := by
  obtain ⟨φ, hφW, hφ, hMS, ⟨F⟩⟩ :=
    IsAdaptedPseudoGradient.exists_isMorseSmaleMap_mapsTo_homotopic D₀.isAdapted D₁.isAdapted
      D₀.isMorse D₁.isMorse hW₁ D₁.isSublevelSaturated hfr g hg hgW
  have hφ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ := hφ.of_le (by simp)
  -- The evaluation map of `D₁` sends the images of the critical points of `D₀` into the path
  -- component of `y₀`, so it can be changed by a homotopy to send them to `y₀`.
  obtain ⟨θ, ⟨G⟩, hθ⟩ := hW₁.exists_homotopic_apply_eq_of_joined 𝓘(ℝ, E')
    (S := criticalPoints 𝓘(ℝ, E') D₁.morseFunction ∪
      φ '' (criticalPoints 𝓘(ℝ, E) D₀.morseFunction ∩ W₀))
    (D₁.isMorse.finite_criticalPoints.union
      ((D₀.isMorse.finite_criticalPoints.inter_of_left _).image _)) D₁.eval (y₀ := y₀) <| by
    rintro ⟨w, hw⟩ (hx | ⟨x, ⟨hx, hxW⟩, rfl⟩)
    · rw [D₁.eval_eq ⟨⟨w, hx⟩, hw⟩]
    · have h₁ : Joined (D₀.eval ⟨x, hxW⟩) ((φ₁.comp (g.mapsToRestrict hgW)) ⟨x, hxW⟩) :=
        ⟨(D₀.evalHomotopy.symm.trans Hj).evalAt _⟩
      have h₂ : Joined (φ₁ (g.mapsToRestrict hgW ⟨x, hxW⟩)) (φ₁ (φ.mapsToRestrict hφW ⟨x, hxW⟩)) :=
        Joined.map ⟨F.evalAt _⟩ φ₁.continuous
      have h₃ := (h₁.trans h₂).trans ⟨D₁.evalHomotopy.evalAt _⟩
      rw [D₀.eval_eq ⟨⟨x, hx⟩, hxW⟩] at h₃
      convert h₃.symm
      exact (φ.coe_mapsToRestrict_apply hφW ⟨x, hxW⟩).symm
  obtain ⟨T₀⟩ := D₀.isAdapted.nonempty_regionChainSystem_markedHomotopy D₀.isMorse
    D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne (S := D₀.chainSystem)
  obtain ⟨T₁⟩ := D₁.isAdapted.nonempty_regionChainSystem_markedHomotopy D₁.isMorse
    D₁.subset_closure_range_level D₁.isSublevelSaturated D₁.level_ne (S := D₁.chainSystem)
  obtain ⟨μ₀, hμ₀, hS₀⟩ := (D₀.isAdapted.representsFundamentalClasses_iff D₀.level_ne).1
    D₀.representsFundamentalClasses
  obtain ⟨μ₁, hμ₁, hS₁⟩ := (D₁.isAdapted.representsFundamentalClasses_iff D₁.level_ne).1
    D₁.representsFundamentalClasses
  obtain ⟨ν, hν, T, hT⟩ := hMS.exists_continuationChainSystem_isRepresenting D₀.isMorseSmale
    D₁.isMorseSmale D₀.isMorse hφ₁ D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
    D₁.subset_closure_range_level k hμ₀ hS₀ hμ₁ hS₁
  exact ⟨{
    map := φ
    contMDiff_map := hφ₁
    isMorseSmaleMap := hMS
    mapsTo := hφW
    mapHomotopy := F
    eval := θ
    evalHomotopy := G.symm
    eval_eq := fun x ↦ hθ _ (.inl x.val.property)
    eval_map_eq := fun x ↦ hθ _
      (.inr ⟨x, ⟨x.val.property, x.property⟩,
        (φ.coe_mapsToRestrict_apply hφW ⟨x, x.property⟩).symm⟩)
    sourceMarkedHomotopy := T₀
    targetMarkedHomotopy := T₁
    chainSystem := T
    exists_isRepresenting := ⟨ν, hν, hT⟩ }⟩

/-! ### The direct system of a sequence -/

section Sequence

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℝ (F n)]
  [∀ n, FiniteDimensional ℝ (F n)] {N : ℕ → Type} [∀ n, TopologicalSpace (N n)]
  [∀ n, ChartedSpace (F n) (N n)] [∀ n, IsManifold 𝓘(ℝ, F n) ∞ (N n)] [∀ n, CompactSpace (N n)]
  [∀ n, T2Space (N n)] {W : ∀ n, Set (N n)} [∀ n, DecidablePred (· ∈ W n)] [Subsingleton kˣ]
  {φ : ∀ n, C(W n, Y)} (D : ∀ n, DGMorseRegionDatum (F n) (φ n) y₀ k)
  [∀ n, DecidableEq (criticalPoints 𝓘(ℝ, F n) (D n).morseFunction)]
  {j : ∀ n, C(W n, W (n + 1))} {Hj : ∀ n, (φ n).Homotopy ((φ (n + 1)).comp (j n))}
  (T : ∀ n, (D n).DirectMapDatum (D (n + 1)) (j n) (Hj n))

/-- **The direct system of a sequence of DG Morse data**: the continuation system over `ℕ` whose
twisting cocycles are the Barraud–Cornea cocycles of the data `D n`, and whose continuation
cocycles are the composites of the direct cocycles of the direct map data `T n`. The body is
exposed: its cohomology functors are typed by its cocycles. -/
@[expose] def directSystem :
    ContinuationSystem (R := k) (A := loopChainAlgebra Y y₀ k)
      (cubicalChainGrading (MooreLoopSpace Y y₀) k)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) k) (loopChain_isDGAlgebra Y y₀ k) ℕ :=
  .ofSequence (loopChain_isDGAlgebra Y y₀ k) fun n ↦ (T n).cocycle

/-- The twisting cocycles of the direct system are the Barraud–Cornea cocycles of the data. -/
@[simp]
theorem directSystem_m (n : ℕ) : (directSystem D T).m n = (D n).cocycle :=
  (rfl)

/-- The continuation cocycle of the direct system from `n` to `n + 1` is the direct cocycle of
`T n`. -/
@[simp]
theorem directSystem_ν_le_succ (n : ℕ) : (directSystem D T).ν n.le_succ = (T n).cocycle :=
  ContinuationCocycle.compSequence_le_succ (loopChain_isDGAlgebra Y y₀ k) _ n

/-- The transition map of the direct system from `n` to `n + 1` is the map in cohomology of the
direct map of `T n`. -/
theorem directSystem_homologyFunctor_map_le_succ (𝓕 : DGLocalSystem.{uM} Y y₀ k) (p : ℤ) (n : ℕ) :
    ((directSystem D T).homologyFunctor 𝓕.isDGRightModule p).map (homOfLE n.le_succ) =
      HomologicalComplex.homologyMap ((T n).hom.app 𝓕) p := by
  rw [ContinuationSystem.homologyFunctor_map, directSystem_ν_le_succ, DirectMapDatum.hom_app]
  rfl

end Sequence

end DGMorseRegionDatum

end TauCeti
