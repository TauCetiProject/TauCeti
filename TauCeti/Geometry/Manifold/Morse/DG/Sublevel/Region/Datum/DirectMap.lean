/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Sequence
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Track
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.FundamentalClasses
public import TauCeti.Topology.Homotopy.Restrict
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Perturbation

/-!
# Direct maps between DG Morse data

Let `W₀` and `W₁` be regions of closed manifolds `M` and `M'`, with maps `φ₀ : W₀ → Y` and
`φ₁ : W₁ → Y` to a based space, let `g : M → M'` be a map sending `W₀` into `W₁`, and let `Hj` be a
homotopy from `φ₀` to `φ₁ ∘ g` on `W₀`. For a DG local system `𝓕` on `(Y, y₀)`, `g` and `Hj` induce
a map from the homology of `W₀` with coefficients in `φ₀^* 𝓕` to that of `W₁` with coefficients in
`φ₁^* 𝓕`. This file constructs the direct map, the Morse-theoretic counterpart of this map: a chain
map between the DG Morse complexes of two DG Morse data `D₀` and `D₁`
(`TauCeti.DGMorseRegionDatum`). For the DG local system of a map `p : Z → Y`, the file
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap.Fibration` shows
that, under the fibration comparisons
(`TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyMap`), it corresponds to the map induced on
the homology of the homotopy pullbacks of `p`. When the regions are unions of path components of
strict sublevels of the Morse functions, the comparisons are isomorphisms.

The map `g` need not be transverse to the stable manifolds of `D₁`. A **direct map datum**
(`TauCeti.DGMorseRegionDatum.DirectMapDatum`) supplies

* a smooth Morse–Smale map `ψ : M → M'` sending the closure of `W₀` into `W₁`, and a homotopy from
  `g` to it through maps sending `W₀` into `W₁`;
* a continuation chain system along `ψ` which represents the fundamental classes of the continuation
  spaces.

Direct map data are only defined with coefficients in a ring whose only unit is `1`, such as
`ZMod 2`. Over a ring with other units, such as `ℤ`, the fundamental classes of the continuation
spaces would have to be the ones induced by orientations of the unstable manifolds of `D₀` and `D₁`;
arbitrary fundamental classes could change the signs of the direct map.

The recorded homotopies, `Hj` included, compose to a homotopy

`θ₀ ∼ φ₀ ∼ φ₁ ∘ g ∼ φ₁ ∘ ψ ∼ θ₁ ∘ ψ`

between the evaluation maps `θ₀` of `D₀` and `θ₁` of `D₁`
(`TauCeti.DGMorseRegionDatum.DirectMapDatum.evalHomotopy`). A continuation configuration along `ψ`
is evaluated by mapping its first half by `θ₀`, following the track of this homotopy at the end of
the first half, and mapping the second half by `θ₁`. The **direct cocycle**
(`TauCeti.DGMorseRegionDatum.DirectMapDatum.cocycle`) is the resulting continuation cocycle
(`TauCeti.IsAdaptedPseudoGradient.regionTrackCocycle`). The evaluation map `θ₁` need not send the
images under `ψ` of the critical points of `D₀` to `y₀`. The homotopies are data because two
homotopies between the same maps can induce different maps in homology: a self-homotopy of `φ₀` acts
on the homology of `W₀` with coefficients in `φ₀^* 𝓕`.

Direct map data exist for every smooth map `M → M'` sending `W₀` into `W₁`, if `W₁` is open and no
critical point of the Morse function of `D₁` lies on its frontier
(`TauCeti.DGMorseRegionDatum.nonempty_directMapDatum`).

Finally, a sequence of DG Morse data and direct map data between consecutive ones has a
**direct system** (`TauCeti.DGMorseRegionDatum.directSystem`), a continuation system over `ℕ`. The
direct limit of its cohomology is the DG Morse homology of the sequence of regions. For the
finite-dimensional approximations of a free loop space, it is the DG Morse homology of the free loop
space.

A second construction, along a map `j : W₀ → W₁` and a homotopy from `φ₀` to `φ₁ ∘ j`, changes the
evaluation map on `W₀`, and has coefficients in any commutative ring. A **direct datum**
(`TauCeti.DGMorseRegionDatum.DirectDatum`) consists of a Morse–Smale map `ψ` of class `C¹` sending
`W₀` into `W₁`, for which the evaluation map of `D₁` sends the images of the critical points of `D₀`
in `W₀` to `y₀`, a homotopy from `j` to the restriction of `ψ`, a marked homotopy of the chain
system of `D₀`, which makes the change of evaluation map act on chains, and a continuation chain
system along `ψ` representing the fundamental classes of the continuation spaces. Its direct map
(`TauCeti.DGMorseRegionDatum.DirectDatum.hom`) is the change of evaluation map along the composite

`θ₀ ∼ φ₀ ∼ φ₁ ∘ j ∼ φ₁ ∘ ψ ∼ θ₁ ∘ ψ`

of the recorded homotopies (`TauCeti.DGMorseRegionDatum.DirectDatum.evalHomotopy`), followed by the
continuation map along `ψ`. Over a ring with units other than `1`, the fundamental classes are not
required to be compatible with orientations, and the direct map can depend on them. In a ring whose
only unit is `1`, direct data exist along every such `ψ`
(`TauCeti.DGMorseRegionDatum.DirectDatum.exists_toMap_eq`).

If `W₁` is open and no critical point of the Morse function of `D₁` lies on its frontier, the direct
maps of two direct map data with the same `g` and `Hj` are chain homotopic, and so induce the same
map in homology: see `TauCeti.DGMorseRegionDatum.DirectMapDatum.nonempty_homotopy_hom_app` and
`TauCeti.DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_eq` in the file
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap.Independence`. In the same file,
with coefficients in a ring whose only unit is `1`, the direct maps of two direct data with the same
Morse–Smale map are proved to be chain homotopic when their homotopies of evaluation maps are
homotopic relative to their ends
(`TauCeti.DGMorseRegionDatum.DirectDatum.nonempty_homotopy_hom_app`). The two constructions are not
compared.

## Main definitions

* `TauCeti.DGMorseRegionDatum.cocycleHom`: the natural transformation of DG Morse complexes induced
  by a continuation cocycle.
* `TauCeti.DGMorseRegionDatum.RepresentingContinuation`: a chain system on the continuation spaces
  along a Morse–Smale map which represents their fundamental classes. It is part of both kinds of
  data below.
* `TauCeti.DGMorseRegionDatum.DirectMapDatum`: the choices from which a direct map is built.
* `TauCeti.DGMorseRegionDatum.DirectMapDatum.evalHomotopy`: the homotopy of evaluation maps.
* `TauCeti.DGMorseRegionDatum.DirectMapDatum.cocycle`,
  `TauCeti.DGMorseRegionDatum.DirectMapDatum.hom`: the direct cocycle, and the direct map, a natural
  transformation of functors of the DG local system.
* `TauCeti.DGMorseRegionDatum.directSystem`: the continuation system of a sequence.
* `TauCeti.DGMorseRegionDatum.DirectDatum`: the choices for a direct map built from a change of
  evaluation map, over any commutative ring.
* `TauCeti.DGMorseRegionDatum.DirectDatum.evalHomotopy`: the homotopy between the evaluation maps.
* `TauCeti.DGMorseRegionDatum.DirectDatum.hom`: its direct map, natural in the DG local system.

## Main results

* `TauCeti.DGMorseRegionDatum.nonempty_representingContinuation`: existence of representing
  continuations.
* `TauCeti.DGMorseRegionDatum.nonempty_directMapDatum`: existence of direct map data.
* `TauCeti.DGMorseRegionDatum.DirectDatum.exists_toMap_eq`: existence of direct data.
* `TauCeti.DGMorseRegionDatum.DirectDatum.quasiIso_hom_app_iff`: the direct map of a direct datum is
  a quasi-isomorphism exactly when the continuation map along `ψ` is.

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

section CocycleHom

variable {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y}
  {k : Type} [CommRing k] {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]

/-! ### Morphisms of DG Morse complexes induced by continuation cocycles -/

/-- **The natural transformation of DG Morse complexes induced by a continuation cocycle** between
the Barraud–Cornea cocycles of two data: at each DG local system, its continuation map. The DG Morse
complexes of `D₀` and `D₁` are the twisted complexes of their cocycles
(`TauCeti.DGMorseRegionDatum.complexFunctor_eq_twistedCochainComplexFunctor`, which holds by `rfl`),
so this is the natural transformation of twisted complexes induced by `ν`
(`TauCeti.ContinuationCocycle.continuationNatTrans`). -/
def cocycleHom (ν : ContinuationCocycle D₀.cocycle D₁.cocycle) :
    D₀.complexFunctor.{uM} ⟶ D₁.complexFunctor.{uM} :=
  ν.continuationNatTrans (loopChain_isDGAlgebra Y y₀ k)

/-- The natural transformation of DG Morse complexes induced by a continuation cocycle is the
natural transformation of twisted complexes induced by it. -/
theorem cocycleHom_def (ν : ContinuationCocycle D₀.cocycle D₁.cocycle) :
    cocycleHom.{uM} ν = ν.continuationNatTrans (loopChain_isDGAlgebra Y y₀ k) :=
  (rfl)

/-- At a DG local system, the natural transformation is the continuation map. -/
@[simp]
theorem cocycleHom_app (ν : ContinuationCocycle D₀.cocycle D₁.cocycle)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (cocycleHom ν).app 𝓕 = ν.continuationHom 𝓕.isDGRightModule :=
  ν.continuationNatTrans_app 𝓕

/-- The identity cocycle induces the identity. -/
@[simp]
theorem cocycleHom_refl [DecidableEq (criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀)] :
    cocycleHom.{uM} (.refl (loopChain_isDGAlgebra Y y₀ k).map_one_eq_zero D₀.cocycle) = 𝟙 _ := by
  rw [cocycleHom_def]
  -- The identity of `D₀.complexFunctor` is that of the twisted complex functor of `D₀.cocycle`, by
  -- `complexFunctor_eq_twistedCochainComplexFunctor`, proved by `rfl`.
  exact ContinuationCocycle.continuationNatTrans_refl

/-- A composite of continuation cocycles induces the composite. -/
@[simp, reassoc]
theorem cocycleHom_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M'']
    [IsManifold 𝓘(ℝ, E'') ∞ M''] [CompactSpace M''] [T2Space M''] {W₂ : Set M''}
    [DecidablePred (· ∈ W₂)] {φ₂ : C(W₂, Y)} {D₂ : DGMorseRegionDatum E'' φ₂ y₀ k}
    (ν : ContinuationCocycle D₀.cocycle D₁.cocycle)
    (μ : ContinuationCocycle D₁.cocycle D₂.cocycle) :
    cocycleHom.{uM} (ν.comp (loopChain_isDGAlgebra Y y₀ k) μ) = cocycleHom ν ≫ cocycleHom μ := by
  rw [cocycleHom_def, cocycleHom_def, cocycleHom_def]
  -- The composite in the functor category of the DG Morse complexes is the composite in that of the
  -- twisted complexes, by `complexFunctor_eq_twistedCochainComplexFunctor`, proved by `rfl`.
  exact ContinuationCocycle.continuationNatTrans_comp ν μ

end CocycleHom

section RepresentingContinuation

variable {Y₀ : Type*} [TopologicalSpace Y₀] {φ₀ : C(W₀, Y₀)} {y₀ : Y₀}
  {Y₁ : Type*} [TopologicalSpace Y₁] {φ₁ : C(W₁, Y₁)} {y₁ : Y₁}
  {k : Type} [CommRing k]

/-! ### Representing chain systems on the continuation spaces -/

/-- **A representing continuation** along a map `φ : M → M'`, between DG Morse data `D₀` of a region
of `M` and `D₁` of a region of `M'`: a proof that `φ` is Morse–Smale for the two pseudo-gradients,
and a chain system on the spaces of continuation trajectories along `φ` which represents their
fundamental classes. It does not involve the regions or the evaluation maps.

Over a ring with units other than `1`, the fundamental classes are not required to be compatible
with orientations. -/
structure RepresentingContinuation (D₀ : DGMorseRegionDatum E φ₀ y₀ k)
    (D₁ : DGMorseRegionDatum E' φ₁ y₁ k) (φ : C(M, M')) where
  isMorseSmaleMap : IsAdaptedPseudoGradient.IsMorseSmaleMap D₀.isAdapted D₁.isAdapted φ
  /-- The chain system on the continuation spaces along `φ`. -/
  chainSystem : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
        (z : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
      D₀.isAdapted.morseContinuationSpaceSourceComp φ D₁.isAdapted D₁.isMorse D₀.level_ne x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
        (y z : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
      D₀.isAdapted.morseContinuationSpaceTargetComp φ D₁.isAdapted D₁.isMorse D₁.level_ne x y z)
    D₀.chainSystem D₁.chainSystem
  representsFundamentalClasses : D₀.isAdapted.ContinuationRepresentsFundamentalClasses φ
    D₁.isAdapted D₁.isMorse D₀.level_ne D₁.level_ne chainSystem

/-- **Representing continuations exist along Morse–Smale maps** of class `C¹`, with coefficients in
a ring whose only unit is `1`. -/
theorem nonempty_representingContinuation [Subsingleton kˣ] {D₀ : DGMorseRegionDatum E φ₀ y₀ k}
    {D₁ : DGMorseRegionDatum E' φ₁ y₁ k} {φ : C(M, M')}
    (h : IsAdaptedPseudoGradient.IsMorseSmaleMap D₀.isAdapted D₁.isAdapted φ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) : Nonempty (D₀.RepresentingContinuation D₁ φ) := by
  obtain ⟨T, hT⟩ := h.exists_continuationRepresentsFundamentalClasses D₁.isMorse D₀.level_ne
    D₁.level_ne D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse hφ D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.representsFundamentalClasses D₁.representsFundamentalClasses
  exact ⟨⟨h, T, hT⟩⟩

end RepresentingContinuation

section

variable {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y}
  {k : Type} [CommRing k]

/-! ### Direct map data -/

/-- **A direct map datum** between DG Morse data `D₀` and `D₁` of regions `W₀` and `W₁`, along a map
`g : M → M'` sending `W₀` into `W₁` and a homotopy `Hj` from `φ₀` to `φ₁ ∘ g` on `W₀`: a smooth
Morse–Smale map which sends the closure of `W₀` into `W₁`, a homotopy from `g` to it through maps
sending `W₀` into `W₁`, and a chain system on its spaces of continuation trajectories representing
their fundamental classes.

The coefficient ring `k` is required to have `1` as its only unit, such as `ZMod 2`: the
fundamental classes of the continuation spaces are then unique, so no choice of orientations is
needed. Over a ring with other units they would have to be induced by orientations. -/
structure DirectMapDatum [Subsingleton kˣ] (D₀ : DGMorseRegionDatum E φ₀ y₀ k)
    (D₁ : DGMorseRegionDatum E' φ₁ y₀ k) {g : C(M, M')} {hg : MapsTo g W₀ W₁}
    (Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))) where
  /-- The Morse–Smale map. -/
  map : C(M, M')
  contMDiff_map : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ map
  mapsTo_closure : MapsTo map (closure W₀) W₁
  /-- The homotopy from `g` to the Morse–Smale map. -/
  mapHomotopy : g.Homotopy map
  mapHomotopy_mem : ∀ t, ∀ x ∈ W₀, mapHomotopy (t, x) ∈ W₁
  /-- The representing chain system on the continuation spaces along the Morse–Smale map. -/
  continuation : D₀.RepresentingContinuation D₁ map

namespace DirectMapDatum

variable [Subsingleton kˣ] {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  {g : C(M, M')} {hg : MapsTo g W₀ W₁} {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))}
  (T : D₀.DirectMapDatum D₁ Hj)

/-- The Morse–Smale map of a direct map datum sends `W₀` into `W₁`. -/
theorem mapsTo : MapsTo T.map W₀ W₁ := T.mapsTo_closure.mono_left subset_closure

/-- **The homotopy of evaluation maps** of a direct map datum: from the evaluation map of `D₀` back
to `φ₀`, to `φ₁ ∘ g` by `Hj`, to `φ₁` composed with the Morse–Smale map, and to the evaluation map
of `D₁` composed with it. -/
def evalHomotopy : D₀.eval.Homotopy (D₁.eval.comp (T.map.mapsToRestrict T.mapsTo)) :=
  D₀.evalHomotopy.symm.trans <| Hj.trans <|
    ((ContinuousMap.Homotopy.refl φ₁).comp
      (T.mapHomotopy.mapsToRestrict hg T.mapsTo T.mapHomotopy_mem)).trans <|
        D₁.evalHomotopy.compContinuousMap _

/-- The homotopy of evaluation maps is the concatenation of the recorded homotopies. -/
theorem evalHomotopy_def :
    T.evalHomotopy =
      D₀.evalHomotopy.symm.trans (Hj.trans
        (((ContinuousMap.Homotopy.refl φ₁).comp
          (T.mapHomotopy.mapsToRestrict hg T.mapsTo T.mapHomotopy_mem)).trans
            (D₁.evalHomotopy.compContinuousMap _))) :=
  (rfl)

variable [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]

/-- **The direct cocycle** of a direct map datum, from the Barraud–Cornea cocycle of `D₀` to that of
`D₁`: the continuation cocycle along the Morse–Smale map, evaluated along the homotopy of evaluation
maps `evalHomotopy`. -/
def cocycle : ContinuationCocycle D₀.cocycle D₁.cocycle :=
  D₀.isAdapted.regionTrackCocycle D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated
    D₁.isSublevelSaturated D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₀.level_ne D₁.level_ne
    D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.eval_eq D₁.eval_eq T.map T.mapsTo
    T.evalHomotopy T.continuation.chainSystem

/-- The direct cocycle of a direct map datum is the continuation cocycle of the regions along its
Morse–Smale map and its homotopy of evaluation maps. -/
theorem cocycle_def :
    T.cocycle =
      D₀.isAdapted.regionTrackCocycle D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated
        D₁.isSublevelSaturated D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₀.level_ne D₁.level_ne
        D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.eval_eq D₁.eval_eq T.map
        T.mapsTo T.evalHomotopy T.continuation.chainSystem :=
  (rfl)

/-- **The direct map** of a direct map datum: the morphism of DG Morse complexes induced by its
direct cocycle, natural in the DG local system. -/
def hom : D₀.complexFunctor.{uM} ⟶ D₁.complexFunctor :=
  cocycleHom T.cocycle

/-- The direct map is the morphism induced by the direct cocycle. -/
theorem hom_def : T.hom.{uM} = cocycleHom T.cocycle :=
  (rfl)

/-- The direct map at a DG local system is the continuation map of the direct cocycle. -/
@[simp]
theorem hom_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    T.hom.app 𝓕 = T.cocycle.continuationHom 𝓕.isDGRightModule := by
  rw [hom_def, cocycleHom_app]

end DirectMapDatum

/-! ### Existence -/

/-- **Direct map data exist along smooth maps.** Let `D₀` and `D₁` be DG Morse data of regions `W₀`
of `M` and `W₁` of `M'`, with coefficients in a ring whose only unit is `1`, such as `ZMod 2`. Let
`W₁` be open, with no critical point of the Morse function of `D₁` on its frontier. Then every
smooth map `g : M → M'` sending `W₀` into `W₁`, with a homotopy from `φ₀` to `φ₁ ∘ g`, has a direct
map datum from `D₀` to `D₁`. -/
theorem nonempty_directMapDatum [Subsingleton kˣ] (D₀ : DGMorseRegionDatum E φ₀ y₀ k)
    (D₁ : DGMorseRegionDatum E' φ₁ y₀ k) (hW₁ : IsOpen W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) D₁.morseFunction x ≠ 0) {g : C(M, M')}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) (hgW : MapsTo g W₀ W₁)
    (Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hgW))) :
    Nonempty (D₀.DirectMapDatum D₁ Hj) := by
  obtain ⟨φ, F, hφ, hMS, hφW, hF⟩ :=
    IsAdaptedPseudoGradient.exists_homotopy_isMorseSmaleMap_mapsTo D₀.isAdapted D₁.isAdapted
      D₀.isMorse D₁.isMorse hW₁ D₁.isSublevelSaturated hfr g hg hgW
  obtain ⟨T⟩ := nonempty_representingContinuation hMS (hφ.of_le (by simp))
  exact ⟨⟨φ, hφ, hφW, F, hF, T⟩⟩

/-! ### The direct system of a sequence -/

section Sequence

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℝ (F n)]
  [∀ n, FiniteDimensional ℝ (F n)] {N : ℕ → Type} [∀ n, TopologicalSpace (N n)]
  [∀ n, ChartedSpace (F n) (N n)] [∀ n, IsManifold 𝓘(ℝ, F n) ∞ (N n)] [∀ n, CompactSpace (N n)]
  [∀ n, T2Space (N n)] {W : ∀ n, Set (N n)} [∀ n, DecidablePred (· ∈ W n)] [Subsingleton kˣ]
  {φ : ∀ n, C(W n, Y)} (D : ∀ n, DGMorseRegionDatum (F n) (φ n) y₀ k)
  [∀ n, DecidableEq (criticalPoints 𝓘(ℝ, F n) (D n).morseFunction)]
  {g : ∀ n, C(N n, N (n + 1))} {hg : ∀ n, MapsTo (g n) (W n) (W (n + 1))}
  {Hj : ∀ n, (φ n).Homotopy ((φ (n + 1)).comp ((g n).mapsToRestrict (hg n)))}
  (T : ∀ n, (D n).DirectMapDatum (D (n + 1)) (Hj n))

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

/-- The continuation cocycle of the direct system from `i` to `j` is the composite of the direct
cocycles of `T i, …, T (j - 1)`. -/
@[simp]
theorem directSystem_ν {i j : ℕ} (hij : i ≤ j) :
    (directSystem D T).ν hij =
      ContinuationCocycle.compSequence (loopChain_isDGAlgebra Y y₀ k) (fun n ↦ (T n).cocycle) hij :=
  (rfl)

/-- The continuation cocycle of the direct system from `n` to `n + 1` is the direct cocycle of
`T n`. It is not a simp lemma: simp proves it from `directSystem_ν` and
`ContinuationCocycle.compSequence_le_succ`. -/
theorem directSystem_ν_le_succ (n : ℕ) : (directSystem D T).ν n.le_succ = (T n).cocycle :=
  ContinuationCocycle.compSequence_le_succ (loopChain_isDGAlgebra Y y₀ k) _ n

/-- The transition map of the direct system from `n` to `n + 1` is the map in cohomology of the
direct map of `T n`. -/
theorem directSystem_homologyFunctor_map_le_succ (𝓕 : DGLocalSystem.{uM} Y y₀ k) (p : ℤ) (n : ℕ) :
    ((directSystem D T).homologyFunctor 𝓕.isDGRightModule p).map (homOfLE n.le_succ) =
      HomologicalComplex.homologyMap ((T n).hom.app 𝓕) p := by
  rw [ContinuationSystem.homologyFunctor_map, directSystem_ν_le_succ, DirectMapDatum.hom_app]
  -- Both sides are the map in homology of the continuation map of `(T n).cocycle`. They differ
  -- only in how its source and target are written: as the twisted complexes of the cocycles
  -- `(directSystem D T).m n` and `.m (n + 1)` on the left, as the DG Morse complexes of `D n` and
  -- `D (n + 1)` on the right. These agree by `directSystem_m` and
  -- `complexFunctor_eq_twistedCochainComplexFunctor`, which hold by `rfl`; the goal is only
  -- type-correct up to this unfolding, so `rw` or `simp` with them fail, and `rfl` closes it.
  rfl

end Sequence

/-! ### Direct data, which use a change of evaluation map -/

/-- **A direct datum** along a map `j : W₀ → W₁` of regions with DG Morse data `D₀` and `D₁`: a
Morse–Smale map of class `C¹` between the manifolds which sends `W₀` into `W₁`, a homotopy from `j`
to its restriction, a marked homotopy of the chain system of `D₀`, through which the change of
evaluation map acts on chains, and a continuation chain system along the Morse–Smale map
representing the fundamental classes of the continuation spaces. The evaluation map of `D₁` is
required to send the images of the critical points in `W₀` to the base point.

In contrast to `TauCeti.DGMorseRegionDatum.DirectMapDatum`, which has no such requirement, `k` may
be any commutative ring. -/
structure DirectDatum (D₀ : DGMorseRegionDatum E φ₀ y₀ k) (D₁ : DGMorseRegionDatum E' φ₁ y₀ k)
    (j : C(W₀, W₁)) [DecidablePred (· ∈ W₀)] where
  /-- The Morse–Smale map. -/
  toMap : C(M, M')
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 toMap
  mapsTo : MapsTo toMap W₀ W₁
  /-- The homotopy from the given map of regions to the restriction of the Morse–Smale map. -/
  homotopyMap : j.Homotopy (toMap.mapsToRestrict mapsTo)
  eval_map_eq : ∀ x : criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀,
    D₁.eval.comp (toMap.mapsToRestrict mapsTo) ⟨x, x.property⟩ = y₀
  /-- The marked homotopy which makes the change of evaluation map act on chains. -/
  markedHomotopy : (D₀.isAdapted.regionChainSystem D₀.isMorse D₀.subset_closure_range_level
    D₀.isSublevelSaturated D₀.level_ne D₀.chainSystem).MarkedHomotopy
      (D₀.isAdapted.length_regionLevelPath_morseBrokenTrajectorySpaceComp D₀.isMorse
        D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne)
  /-- The representing chain system on the continuation spaces along the Morse–Smale map. -/
  continuation : D₀.RepresentingContinuation D₁ toMap

namespace DirectDatum

variable {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k} {j : C(W₀, W₁)}
  [DecidablePred (· ∈ W₀)]

/-- **Direct data exist along every Morse–Smale map** `ψ` of class `C¹` whose restriction to the
regions is homotopic to `j`, with coefficients in a ring whose only unit is `1`, as soon as the
evaluation map of the target sends the images under `ψ` of the critical points in the source region
to the base point. -/
theorem exists_toMap_eq [Subsingleton kˣ] {ψ : C(M, M')}
    (hψ : IsAdaptedPseudoGradient.IsMorseSmaleMap D₀.isAdapted D₁.isAdapted ψ)
    (hψ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ψ) (hW : MapsTo ψ W₀ W₁)
    (hj : j.Homotopic (ψ.mapsToRestrict hW))
    (hy : ∀ x : criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀,
      D₁.eval.comp (ψ.mapsToRestrict hW) ⟨x, x.property⟩ = y₀) :
    ∃ T : DirectDatum D₀ D₁ j, T.toMap = ψ := by
  obtain ⟨H⟩ := hj
  obtain ⟨Tm⟩ := D₀.isAdapted.nonempty_regionChainSystem_markedHomotopy D₀.isMorse
    D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne (S := D₀.chainSystem)
  obtain ⟨T⟩ := nonempty_representingContinuation hψ hψ'
  exact ⟨⟨ψ, hψ', hW, H, hy, Tm, T⟩, rfl⟩

variable (T : DirectDatum D₀ D₁ j) (K : φ₀.Homotopy (φ₁.comp j))

/-- **The homotopy between the evaluation maps** of a direct datum, from the evaluation map of
the source to the one of the target composed with the Morse–Smale map `ψ`: the composite
`θ₀ ∼ φ₀ ∼ φ₁ ∘ j ∼ φ₁ ∘ ψ ∼ θ₁ ∘ ψ` of the recorded homotopies. -/
def evalHomotopy : D₀.eval.Homotopy (D₁.eval.comp (T.toMap.mapsToRestrict T.mapsTo)) :=
  D₀.evalHomotopy.symm.trans <| K.trans <|
    ((ContinuousMap.Homotopy.refl φ₁).comp T.homotopyMap).trans
      (D₁.evalHomotopy.compContinuousMap _)

/-- The homotopy between the evaluation maps is the composite of the recorded homotopies. -/
theorem evalHomotopy_def :
    T.evalHomotopy K =
      D₀.evalHomotopy.symm.trans (K.trans
        (((ContinuousMap.Homotopy.refl φ₁).comp T.homotopyMap).trans
          (D₁.evalHomotopy.compContinuousMap _))) :=
  (rfl)

variable [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]

/-- **The direct map of a direct datum**, natural in the DG local system: the change of
evaluation map along `evalHomotopy`, followed by the continuation map along the Morse–Smale map.
Both complexes have coefficients in the same DG local system on `Y`, so no pullback along the
identity of `Y` occurs, in contrast to
`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexDirectHom`. -/
def hom : D₀.complexFunctor.{uM} ⟶ D₁.complexFunctor.{uM} where
  app 𝓕 := D₀.isAdapted.dgMorseRegionComplexCollapseHom D₀.isMorse D₀.subset_closure_range_level
      D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq (T.evalHomotopy K)
      T.markedHomotopy 𝓕 ≫
    (D₀.isAdapted.regionContinuationCocycle T.toMap D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated
      D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₀.level_ne
      D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level T.eval_map_eq
      D₁.eval_eq T.continuation.chainSystem).continuationHom 𝓕.isDGRightModule
  naturality _ _ ψ :=
    (D₀.isAdapted.dgMorseRegionComplexCollapseHom_naturality_assoc _ _ _ _ _ _ _ _ ψ _).trans <|
      (Category.assoc _ _ _).trans <| (whisker_eq _
        (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm).trans
          (Category.assoc _ _ _).symm

/-- The direct map at a DG local system is the change of evaluation map followed by the continuation
map along the Morse–Smale map. -/
theorem hom_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (T.hom K).app 𝓕 =
      D₀.isAdapted.dgMorseRegionComplexCollapseHom D₀.isMorse D₀.subset_closure_range_level
          D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq (T.evalHomotopy K)
          T.markedHomotopy 𝓕 ≫
        (D₀.isAdapted.regionContinuationCocycle T.toMap D₁.isAdapted D₁.isMorse
          D₀.isSublevelSaturated D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale
          D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
          D₁.subset_closure_range_level T.eval_map_eq D₁.eval_eq
          T.continuation.chainSystem).continuationHom 𝓕.isDGRightModule :=
  (rfl)

end DirectDatum

end

/-- **The direct map is a quasi-isomorphism exactly when the continuation map along the Morse–Smale
map is**: the change of evaluation map is a quasi-isomorphism. In particular this does not depend on
the homotopy `K`. -/
theorem DirectDatum.quasiIso_hom_app_iff {Y : Type} [TopologicalSpace Y] {φ₀ : C(W₀, Y)}
    {φ₁ : C(W₁, Y)} {y₀ : Y} {k : Type} [CommRing k] {D₀ : DGMorseRegionDatum E φ₀ y₀ k}
    {D₁ : DGMorseRegionDatum E' φ₁ y₀ k} {j : C(W₀, W₁)} [DecidablePred (· ∈ W₀)]
    [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
    (T : DirectDatum D₀ D₁ j) (K : φ₀.Homotopy (φ₁.comp j)) (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    QuasiIso ((T.hom K).app 𝓕) ↔
      QuasiIso ((D₀.isAdapted.regionContinuationCocycle T.toMap D₁.isAdapted D₁.isMorse
        D₀.isSublevelSaturated D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale
        D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
        D₁.subset_closure_range_level T.eval_map_eq D₁.eval_eq
        T.continuation.chainSystem).continuationHom 𝓕.isDGRightModule) := by
  have := D₀.isAdapted.quasiIso_dgMorseRegionComplexCollapseHom D₀.isMorse
    D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq
    (T.evalHomotopy K) T.markedHomotopy D₀.isMorseSmale 𝓕
  rw [hom_app]
  -- The collapse map is typed into `dgMorseRegionComplex`, which unfolds to the
  -- `twistedCochainComplex` that is the source of the continuation map; instance search does not
  -- see through this wrapper, so the quasi-isomorphism instance is passed by name.
  exact quasiIso_iff_comp_left (hφ := this) _ _

end DGMorseRegionDatum

end TauCeti
