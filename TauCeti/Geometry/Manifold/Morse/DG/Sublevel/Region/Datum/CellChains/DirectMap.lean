/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Homotopy.Lift
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
public import TauCeti.Topology.PathSpace.Moore.OverMap
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Prism
import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap.Fibration

/-!
# Functoriality of the DG Morse homology of regions over every commutative ring

Let `W₀` and `W₁` be regions of closed manifolds with maps `φ₀ : W₀ → Y` and `φ₁ : W₁ → Y` to a
based space, with DG Morse data `D₀` and `D₁` over a commutative ring `k`. A map `W₀ → W₁` over `Y`,
up to a homotopy or, more flexibly, a family of Moore paths (`TauCeti.MooreOverMap`), should induce
maps between the DG Morse homologies with coefficients in the DG local systems on `Y`. This file
constructs these **direct maps** over every commutative ring, when `W₁` is a union of path
components of a strict sublevel, and proves that they are functorial, depend only on the homotopy
class of the map over `Y`, and are natural in the DG local system.

## The construction

Choose cell chains `Γ₀` of `D₀` and `Γ₁` of `D₁` (`TauCeti.DGMorseRegionDatum.CellChains`). They
give maps out of the free left modules twisted by the Barraud–Cornea cocycles,

`K_{D₀} → C_*(θ₀^* P_{y₀} Y)` and `K_{D₁} → C_*(θ₁^* P_{y₀} Y)`,

where `θ₀` and `θ₁` are the evaluation maps of the data, and the second one is a quasi-isomorphism.
A map `f` over `Y` from `θ₀` to `θ₁` pushes the first target forward to the second. A **direct
cocycle** (`TauCeti.DGMorseRegionDatum.CellChains.IsDirectCocycle`) is a continuation cocycle
`K_{D₀} → K_{D₁}` which covers this push-forward up to homotopy. Direct cocycles exist, and are
unique up to a parametrized cocycle, because `K_{D₀}` is semi-free. The direct map in homology
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap`) is the map which they all induce.

No transversality is needed, and no orientation of spaces of continuation trajectories: a direct
cocycle is characterised by its lifting property. When `1` is the only unit of `k`, the continuation
cocycles given by chains on the spaces of continuation trajectories
(`TauCeti.DGMorseRegionDatum.DirectMapDatum`) are direct cocycles
(`TauCeti.DGMorseRegionDatum.DirectMapDatum.isDirectCocycle`), so they induce the direct map in
homology (`TauCeti.DGMorseRegionDatum.DirectMapDatum.whiskerRight_hom`). In general the direct map
depends on the cell chains: over `ℤ`, changing the orientation of an unstable manifold changes signs
in it.

With coefficients in the DG local system of a map `p : Z → Y`, the direct map is the map which
the map over `Y` induces on the homology of the homotopy pullbacks of `p`. This is proved in
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap.Fibration`.

## Independence of the datum

For two data of the same map `φ : W → Y`, with different Morse functions, pseudo-gradients,
evaluation maps and chain systems, the direct maps of the identity are inverse isomorphisms. So the
DG Morse homology does not depend on the datum, over every commutative ring
(`TauCeti.DGMorseRegionDatum.nonempty_complexFunctor_comp_homologyFunctor_iso`), as long as `W` is a
union of path components of a strict sublevel of both Morse functions and the chain systems extend
to the Latour cells.

## Main definitions

* `TauCeti.DGMorseRegionDatum.evalOverMap`: the map between the evaluation maps of two data induced
  by a map over `Y`.
* `TauCeti.DGMorseRegionDatum.CellChains.IsDirectCocycle`: direct cocycles.
* `TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap`: the direct map in homology.
* `TauCeti.DGMorseRegionDatum.CellChains.directHomologyIso`: the isomorphism induced by a homotopy
  equivalence over `Y`.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `exists_isDirectCocycle`, `IsDirectCocycle.nonempty_parametrizedCocycle`: existence and uniqueness
  of direct cocycles.
* `IsDirectCocycle.directHomologyMap_eq`: every direct cocycle computes the direct map.
* `directHomologyMap_eq_of_homotopic`: homotopy invariance.
* `directHomologyMap_id`, `directHomologyMap_comp`: functoriality.

In the namespace `TauCeti.DGMorseRegionDatum`:

* `ofTrack_symm_comp_evalOverMap_homotopic`: up to homotopy, the map between evaluation maps
  corresponds to the given map under the homotopies of the data.
* `DirectMapDatum.augment_cellChainSystem_eq_sum`: the condition on augmentations at the critical
  points of index `0`, for all cell chains of the two data of a direct map datum.
* `DirectMapDatum.isDirectCocycle`: when `1` is the only unit, the continuation cocycle of a direct
  map datum is a direct cocycle.
* `DirectMapDatum.whiskerRight_hom`: when `1` is the only unit, the morphism of DG Morse complexes
  of a direct map datum induces the direct map in homology.
* `nonempty_complexFunctor_comp_homologyFunctor_iso`: independence of the datum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7
  and 9.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M''] {W₂ : Set M''}
  {k : Type} [CommRing k]

/-! ### Direct cocycles -/

section DirectCocycle

variable {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
  {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {φ₂ : C(W₂, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  {D₂ : DGMorseRegionDatum E'' φ₂ y₀ k}

variable (D₀ D₁) in
/-- **The map between evaluation maps** induced by a map `j` over `Y` from `φ₀` to `φ₁`: it has the
same underlying map `W₀ → W₁`, and follows the homotopy from `φ₀` to the evaluation map of `D₀`
backwards, then the paths of `j`, then the homotopy from `φ₁` to the evaluation map of `D₁`. -/
def evalOverMap (j : MooreOverMap φ₀ φ₁) : MooreOverMap D₀.eval D₁.eval :=
  ((MooreOverMap.ofTrack D₁.evalHomotopy).comp j).comp (.ofTrack D₀.evalHomotopy.symm)

variable (D₀ D₁) in
/-- The map between evaluation maps is a composite along the recorded homotopies. -/
theorem evalOverMap_def (j : MooreOverMap φ₀ φ₁) :
    evalOverMap D₀ D₁ j =
      ((MooreOverMap.ofTrack D₁.evalHomotopy).comp j).comp (.ofTrack D₀.evalHomotopy.symm) :=
  (rfl)

variable (D₀ D₁) in
/-- The map between evaluation maps has the same underlying map `W₀ → W₁` as `j`. -/
@[simp]
theorem toMap_evalOverMap (j : MooreOverMap φ₀ φ₁) : (evalOverMap D₀ D₁ j).toMap = j.toMap := by
  simp [evalOverMap]

variable (D₀) in
/-- The map between evaluation maps induced by the identity is homotopic to the identity: the
homotopy of `D₀` is followed backwards and then forwards. -/
theorem evalOverMap_id_homotopic : (evalOverMap D₀ D₀ (.id φ₀)).Homotopic (.id D₀.eval) := by
  simpa [evalOverMap] using MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack D₀.evalHomotopy.symm

variable (D₀ D₁) in
/-- Homotopic maps over `Y` induce homotopic maps between evaluation maps. -/
theorem _root_.TauCeti.MooreOverMap.Homotopic.evalOverMap {j j' : MooreOverMap φ₀ φ₁}
    (hj : j.Homotopic j') :
    (DGMorseRegionDatum.evalOverMap D₀ D₁ j).Homotopic (DGMorseRegionDatum.evalOverMap D₀ D₁ j') :=
  (hj.comp_right (.ofTrack D₁.evalHomotopy)).comp_left _

variable (D₀ D₁ D₂) in
/-- Up to homotopy, the maps between evaluation maps compose: in the middle, the homotopy of `D₁` is
followed forwards and backwards. -/
theorem evalOverMap_comp_homotopic (j : MooreOverMap φ₀ φ₁) (j' : MooreOverMap φ₁ φ₂) :
    ((evalOverMap D₁ D₂ j').comp (evalOverMap D₀ D₁ j)).Homotopic
      (evalOverMap D₀ D₂ (j'.comp j)) := by
  have h := (((MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack D₁.evalHomotopy).comp_left
    (j.comp (.ofTrack D₀.evalHomotopy.symm))).comp_right
      ((MooreOverMap.ofTrack D₂.evalHomotopy).comp j'))
  simpa only [evalOverMap, MooreOverMap.comp_assoc, MooreOverMap.id_comp] using h

variable (D₀ D₁) in
/-- The map between evaluation maps induced by `j`, followed by the homotopy of `D₁` backwards, is
homotopic to the homotopy of `D₀` followed backwards and then `j`. -/
theorem ofTrack_symm_comp_evalOverMap_homotopic (j : MooreOverMap φ₀ φ₁) :
    ((MooreOverMap.ofTrack D₁.evalHomotopy.symm).comp (evalOverMap D₀ D₁ j)).Homotopic
      (j.comp (.ofTrack D₀.evalHomotopy.symm)) := by
  simpa only [evalOverMap_def, MooreOverMap.comp_assoc, MooreOverMap.id_comp] using
    (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack D₁.evalHomotopy).comp_left
      (j.comp (.ofTrack D₀.evalHomotopy.symm))

/-- The map over `Y` of a direct map datum, which follows its homotopy of evaluation maps, is
homotopic to the map between evaluation maps induced by the map `g : W₀ → W₁` and the homotopy `Hj`
along which the datum is given. -/
theorem DirectMapDatum.ofHomotopy_evalHomotopy_homotopic [Subsingleton kˣ] {g : C(M, M')}
    {hg : MapsTo g W₀ W₁} {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))}
    (T : D₀.DirectMapDatum D₁ Hj) :
    (MooreOverMap.ofHomotopy _ T.evalHomotopy).Homotopic
      (evalOverMap D₀ D₁ (.ofHomotopy _ Hj)) := by
  set G := T.mapHomotopy.mapsToRestrict hg T.mapsTo T.mapHomotopy_mem
  set K := (ContinuousMap.Homotopy.refl φ₁).comp G
  set L := D₁.evalHomotopy.compContinuousMap (T.map.mapsToRestrict T.mapsTo)
  set ψ := MooreOverMap.ofComp (T.map.mapsToRestrict T.mapsTo) D₁.eval
  -- Split the concatenated homotopy into its four pieces.
  have h₁ : (MooreOverMap.ofTrack (Hj.trans (K.trans L))).Homotopic
      (((MooreOverMap.ofTrack L).comp (.ofTrack K)).comp (.ofTrack Hj)) :=
    (MooreOverMap.homotopic_ofTrack_trans _ _).trans
      ((MooreOverMap.homotopic_ofTrack_trans K L).comp_left _)
  have h₂ := ((MooreOverMap.homotopic_ofTrack_trans D₀.evalHomotopy.symm _).trans
    (h₁.comp_left _)).comp_right ψ
  -- Move the Morse–Smale map to the front, and contract the homotopy from `g` to it.
  have h₃ := ((MooreOverMap.homotopic_ofComp_comp_ofTrack G φ₁).comp_right
    (.ofTrack D₁.evalHomotopy)).comp_left
      ((MooreOverMap.ofTrack Hj).comp (.ofTrack D₀.evalHomotopy.symm))
  rw [T.evalHomotopy_def, ← MooreOverMap.ofComp_comp_ofTrack, evalOverMap_def,
    ← MooreOverMap.ofComp_comp_ofTrack]
  refine h₂.trans ?_
  simpa only [ψ, L, ← MooreOverMap.comp_assoc,
    MooreOverMap.ofComp_comp_ofTrack_compContinuousMap] using h₃

variable [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] [DecidablePred (· ∈ W₂)]

namespace CellChains

/-- **A direct cocycle** for a map `f` over `Y` between the evaluation maps `θ₀` and `θ₁` of
`D₀` and `D₁`, and cell chains `Γ₀` and `Γ₁`: a continuation cocycle `ν` between the
Barraud–Cornea cocycles which is a homotopy lift, along the evaluated chains of `Γ₁`, of the
push-forward along `f` of the evaluated chains of `Γ₀`. So `ν` covers
`C_*(θ₀^* P_{y₀} Y) → C_*(θ₁^* P_{y₀} Y)` up to homotopy. -/
def IsDirectCocycle (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains) (f : MooreOverMap D₀.eval D₁.eval)
    (ν : ContinuationCocycle D₀.cocycle D₁.cocycle) : Prop :=
  ν.toRowFinite.IsHomotopyLift (cubicalChainModuleGrading (MoorePathPullback D₁.eval y₀) Unit k)
    (cubicalChainModuleDifferential (MoorePathPullback D₁.eval y₀) Unit k)
    (cubicalChainModuleLinearMap k (f.pathMap y₀) ∘ Γ₀.evaluatedChain) Γ₁.evaluatedChain

/-- A continuation cocycle is a direct cocycle if and only if its row-finite form is a homotopy lift
of the pushed-forward evaluated chains of `Γ₀` along the evaluated chains of `Γ₁`. -/
theorem isDirectCocycle_iff {Γ₀ : D₀.CellChains} {Γ₁ : D₁.CellChains}
    {f : MooreOverMap D₀.eval D₁.eval} {ν : ContinuationCocycle D₀.cocycle D₁.cocycle} :
    Γ₀.IsDirectCocycle Γ₁ f ν ↔
      ν.toRowFinite.IsHomotopyLift (cubicalChainModuleGrading (MoorePathPullback D₁.eval y₀) Unit k)
        (cubicalChainModuleDifferential (MoorePathPullback D₁.eval y₀) Unit k)
        (cubicalChainModuleLinearMap k (f.pathMap y₀) ∘ Γ₀.evaluatedChain) Γ₁.evaluatedChain :=
  Iff.rfl

variable {Γ₀ : D₀.CellChains} {Γ₁ : D₁.CellChains} {Γ₂ : D₂.CellChains}
  {f g : MooreOverMap D₀.eval D₁.eval} {ν ν' : ContinuationCocycle D₀.cocycle D₁.cocycle}

/-- The identity cocycle is a direct cocycle for the identity. -/
theorem isDirectCocycle_refl [DecidableEq (criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀)]
    (Γ₀ : D₀.CellChains) :
    Γ₀.IsDirectCocycle Γ₀ (.id D₀.eval)
      (.refl (loopChain_isDGAlgebra Y y₀ k).map_one_eq_zero D₀.cocycle) := by
  rw [isDirectCocycle_iff, MooreOverMap.pathMap_id, cubicalChainModuleLinearMap_id,
    ContinuationCocycle.toRowFinite_refl (loopChain_isDGAlgebra Y y₀ k)]
  exact RowFiniteContinuationCocycle.isHomotopyLift_refl

/-- **Composites of direct cocycles** are direct cocycles for the composite over `Y`. -/
theorem IsDirectCocycle.comp (h : Γ₀.IsDirectCocycle Γ₁ f ν) {f' : MooreOverMap D₁.eval D₂.eval}
    {μ : ContinuationCocycle D₁.cocycle D₂.cocycle} (h' : Γ₁.IsDirectCocycle Γ₂ f' μ) :
    Γ₀.IsDirectCocycle Γ₂ (f'.comp f) (ν.comp (loopChain_isDGAlgebra Y y₀ k) μ) := by
  rw [isDirectCocycle_iff] at h h' ⊢
  rw [MooreOverMap.pathMap_comp, ContinuationCocycle.toRowFinite_comp
    (loopChain_isDGAlgebra Y y₀ k)]
  -- The push-forward along `f'`, as a map of modules over the chains on the Moore loops.
  let F := cubicalChainModuleLeftMap (H := Unit) (H' := Unit) (R := k) (f'.pathMap y₀)
    f'.pathMap_smul
  have hF : ⇑F = cubicalChainModuleLinearMap k (f'.pathMap y₀) :=
    funext (cubicalChainModuleLeftMap_apply _ _)
  have h₁ := h.map F (𝒩' := cubicalChainModuleGrading (MoorePathPullback D₂.eval y₀) Unit k)
    (dN' := cubicalChainModuleDifferential (MoorePathPullback D₂.eval y₀) Unit k)
    (fun hy ↦ by rw [hF]; exact cubicalChainModuleLinearMap_mem _ hy)
    (fun y ↦ by rw [hF, cubicalChainModuleDifferential_linearMap])
  rw [hF] at h₁
  convert h₁.comp (cubicalChainModule_isDGLeftModule (MooreLoopSpace Y y₀)
    (MoorePathPullback D₂.eval y₀) Unit k) h' using 1
  ext1 x
  simp only [Function.comp_apply, cubicalChainModuleLinearMap_linearMap]

/-- **Direct cocycles only depend on the homotopy class** of the map over `Y`: a direct cocycle for
`f` is one for every map over `Y` homotopic to `f`. -/
theorem IsDirectCocycle.of_homotopic (h : Γ₀.IsDirectCocycle Γ₁ f ν) (hfg : f.Homotopic g) :
    Γ₀.IsDirectCocycle Γ₁ g ν := by
  obtain ⟨H, hH⟩ := hfg.exists_homotopy_pathMap y₀
  have h₀ := (RowFiniteContinuationCocycle.isHomotopyLift_refl_of_homotopy
    (hA := loopChain_isDGAlgebra Y y₀ k) (T := cubicalChainModulePrismLast k H)
    (cubicalChainModulePrismLast_smul H hH) (cubicalChainModulePrismLast_mem H)
    (cubicalChainModuleDifferential_prismLast_add_prismLast_differential H) Γ₀.evaluatedChain_mem
    Γ₀.linearCombination_evaluatedChain).comp (cubicalChainModule_isDGLeftModule
      (MooreLoopSpace Y y₀) (MoorePathPullback D₁.eval y₀) Unit k) (isDirectCocycle_iff.1 h)
  rwa [RowFiniteContinuationCocycle.refl_comp, ← isDirectCocycle_iff] at h₀

end CellChains

omit [DecidablePred (· ∈ W₀)] in
/-- At a critical point `x` of index `0` in `W₀`, the chain of the Latour cell of `x` has the same
augmentation as the chains of the continuation spaces leaving `x`, followed by the chains of the
Latour cells of the critical points in `W₁`. This holds for all cell chains of `D₀` and `D₁`. -/
theorem DirectMapDatum.augment_cellChainSystem_eq_sum [Subsingleton kˣ] {g : C(M, M')}
    {hg : MapsTo g W₀ W₁} {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))}
    (T : D₀.DirectMapDatum D₁ Hj) (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains)
    (x : criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀)
    (hx : manifoldMorseIndex 𝓘(ℝ, E) D₀.morseFunction x = 0) :
    NormalizedCubicalChain.augment _ k (Γ₀.cellChainSystem.chain x 0) =
      ∑ r : criticalPointsIn 𝓘(ℝ, E') D₁.morseFunction W₁,
        NormalizedCubicalChain.augment _ k (T.continuation.chainSystem.chain x r 0) *
          NormalizedCubicalChain.augment _ k (Γ₁.cellChainSystem.chain r 0) := by
  classical
  obtain ⟨ν₀, hν₀, hΓ₀⟩ := Γ₀.exists_isRepresenting
  obtain ⟨ν₁, hν₁, hΓ₁⟩ := Γ₁.exists_isRepresenting
  obtain ⟨μ, hμ, hT⟩ := (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff _ _ _ _ _).1
    T.continuation.representsFundamentalClasses
  refine (T.continuation.isMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting
    D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne
    T.continuation.chainSystem Γ₀.cellChainSystem Γ₁.cellChainSystem hT (fun x y _ ↦ hμ x y)
    (fun x _ ↦ hν₀ x) hΓ₀ (fun x _ ↦ hν₁ x) hΓ₁ hx).trans ?_
  -- No continuation trajectory goes from `W₀` to a critical point outside `W₁`.
  refine Finset.sum_congr_set (criticalPointsIn 𝓘(ℝ, E') D₁.morseFunction W₁) _ _
    (fun _ _ ↦ rfl) fun r hr ↦ ?_
  have := D₀.isAdapted.isEmpty_morseContinuationSpace_of_mem_of_notMem T.map D₁.isAdapted D₁.isMorse
    D₀.isSublevelSaturated D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale
    D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level
    x r x.property hr
  rw [Subsingleton.elim (T.continuation.chainSystem.chain x r 0) 0, map_zero, zero_mul]

/-- **The cocycle of a direct map datum is a direct cocycle.** When `1` is the only unit of the
coefficients, let `T` be a direct map datum, with a Morse–Smale map `ψ` and a homotopy `H` from the
evaluation map of `D₀` to that of `D₁` composed with `ψ`. The continuation cocycle of `T`, given by
the spaces of continuation trajectories along `ψ`, is a direct cocycle for `ψ` and the tracks of
`H`, for all cell chains. -/
theorem DirectMapDatum.isDirectCocycle [Subsingleton kˣ] {g : C(M, M')} {hg : MapsTo g W₀ W₁}
    {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))} (T : D₀.DirectMapDatum D₁ Hj)
    (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains) :
    Γ₀.IsDirectCocycle Γ₁ (.ofHomotopy _ T.evalHomotopy) T.cocycle := by
  rw [CellChains.isDirectCocycle_iff, CellChains.evaluatedChain_def,
    CellChains.evaluatedChain_def, cocycle_def]
  -- The rows of `D₀.cocycle` are those of the region cocycle by
  -- `TauCeti.DGMorseRegionDatum.cocycle_def`, proved by `rfl`. As `D₀.cocycle` also occurs in the
  -- type of the continuation cocycle, it is not rewritten: the region result is given by `exact`.
  exact RowFiniteContinuationCocycle.isHomotopyLift_iff.2 <|
    D₀.isAdapted.exists_homotopy_pathMap_evaluatedChain_regionCellEvaluation D₁.isAdapted
    D₁.isMorse D₀.isSublevelSaturated D₁.isSublevelSaturated D₀.isMorseSmale D₁.isMorseSmale
    D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level
    T.map T.mapsTo D₀.eval_eq D₁.eval_eq T.evalHomotopy T.continuation.chainSystem
    Γ₀.cellChainSystem Γ₁.cellChainSystem Unit (T.augment_cellChainSystem_eq_sum Γ₀ Γ₁)

end DirectCocycle

/-! ### Existence and uniqueness of direct cocycles -/

section Homology

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {φ₂ : C(W₂, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  {D₂ : DGMorseRegionDatum E'' φ₂ y₀ k}
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] [DecidablePred (· ∈ W₂)]

namespace CellChains

variable {Γ₀ : D₀.CellChains} {Γ₁ : D₁.CellChains} {Γ₂ : D₂.CellChains}
  {f g : MooreOverMap D₀.eval D₁.eval} {ν ν' : ContinuationCocycle D₀.cocycle D₁.cocycle}

variable (Γ₀ Γ₁ f) in
/-- **Direct cocycles exist** for every map over `Y` into a sublevel region. -/
theorem exists_isDirectCocycle (h₁ : D₁.IsSublevelRegion) : ∃ ν, Γ₀.IsDirectCocycle Γ₁ f ν := by
  have hd (x) : Finsupp.linearCombination (loopChainAlgebra Y y₀ k)
      (cubicalChainModuleLinearMap k (f.pathMap y₀) ∘ Γ₀.evaluatedChain)
        (D₀.cocycle.toRowFinite.m x) =
      cubicalChainModuleDifferential (MoorePathPullback D₁.eval y₀) Unit k
        ((cubicalChainModuleLinearMap k (f.pathMap y₀) ∘ Γ₀.evaluatedChain) x) := by
    rw [Function.comp_apply, cubicalChainModuleDifferential_linearMap,
      ← Γ₀.linearCombination_evaluatedChain x,
      cubicalChainModuleLinearMap_linearCombination _ f.pathMap_smul]
  obtain ⟨ν, hν⟩ := exists_rowFiniteContinuationCocycle_homotopy
    D₀.cocycle.wellFounded_mem_support_toRowFinite
    (cubicalChainModule_isDGLeftModule (MooreLoopSpace Y y₀) (MoorePathPullback D₁.eval y₀) Unit k)
    (fun x ↦ cubicalChainModuleLinearMap_mem _ (Γ₀.evaluatedChain_mem x)) Γ₁.evaluatedChain_mem hd
    (Γ₁.exists_differential_eq_and_linearCombination_add_eq h₁)
  exact ⟨.ofRowFinite ν, by
    rwa [isDirectCocycle_iff, ContinuationCocycle.toRowFinite_ofRowFinite,
      RowFiniteContinuationCocycle.isHomotopyLift_iff]⟩

/-- **Direct cocycles into a sublevel region are unique up to homotopy**: any two for the same map
over `Y` and the same cell chains are related by a parametrized cocycle. -/
theorem IsDirectCocycle.nonempty_parametrizedCocycle (h : Γ₀.IsDirectCocycle Γ₁ f ν)
    (h' : Γ₀.IsDirectCocycle Γ₁ f ν') (h₁ : D₁.IsSublevelRegion) :
    Nonempty (ParametrizedCocycle ν ν') := by
  obtain ⟨η⟩ := RowFiniteContinuationCocycle.IsHomotopyLift.nonempty_rowFiniteParametrizedCocycle
    (isDirectCocycle_iff.1 h) (isDirectCocycle_iff.1 h')
    D₀.cocycle.wellFounded_mem_support_toRowFinite
    (cubicalChainModule_isDGLeftModule (MooreLoopSpace Y y₀) (MoorePathPullback D₁.eval y₀) Unit k)
    Γ₁.evaluatedChain_mem (Γ₁.exists_differential_eq_and_linearCombination_add_eq h₁)
  exact ⟨.ofRowFinite η (by simp) (by simp) (by simp) (by simp)⟩

/-! ### Direct maps in homology -/

/-- Direct cocycles for homotopic maps over `Y` induce the same maps in homology. -/
theorem IsDirectCocycle.homologyMap_eq (h : Γ₀.IsDirectCocycle Γ₁ f ν)
    (h' : Γ₀.IsDirectCocycle Γ₁ g ν') (hfg : f.Homotopic g) (h₁ : D₁.IsSublevelRegion)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (n : ℤ) :
    HomologicalComplex.homologyMap (ν.continuationHom 𝓕.isDGRightModule) n =
      HomologicalComplex.homologyMap (ν'.continuationHom 𝓕.isDGRightModule) n := by
  obtain ⟨η⟩ := (h.of_homotopic hfg).nonempty_parametrizedCocycle h' h₁
  exact ((η.homotopy 𝓕.isDGRightModule).homologyMap_eq n).symm

variable (Γ₀ Γ₁) in
/-- **The direct map in DG Morse homology** of a map `j` over `Y` from `φ₀` to `φ₁`, into a sublevel
region, over every commutative ring and for given cell chains: the map in homology induced by any
direct cocycle for the map between evaluation maps induced by `j`. It is natural in the DG local
system. -/
def directHomologyMap (h₁ : D₁.IsSublevelRegion) (j : MooreOverMap φ₀ φ₁) (n : ℤ) :
    D₀.complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ n ⟶
      D₁.complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  Functor.whiskerRight
    (cocycleHom (Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁).choose) _

variable {j j' : MooreOverMap φ₀ φ₁}

/-- **Every direct cocycle computes the direct map in homology**: the direct map is the map in
homology of the morphism of DG Morse complexes induced by any direct cocycle. -/
theorem IsDirectCocycle.directHomologyMap_eq (h : Γ₀.IsDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) ν)
    (h₁ : D₁.IsSublevelRegion) (n : ℤ) :
    Γ₀.directHomologyMap.{uM} Γ₁ h₁ j n = Functor.whiskerRight (cocycleHom ν) _ := by
  ext 𝓕 : 2
  rw [directHomologyMap, Functor.whiskerRight_app, Functor.whiskerRight_app,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyFunctor_map, cocycleHom_app,
    cocycleHom_app]
  -- Both sides are maps in homology of continuation maps. Their sources and targets are written as
  -- DG Morse complexes in the goal and as twisted complexes in `IsDirectCocycle.homologyMap_eq`,
  -- which agree by `complexFunctor_eq_twistedCochainComplexFunctor`, proved by `rfl`.
  exact (Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁).choose_spec.homologyMap_eq h
    (.refl _) h₁ 𝓕 n

/-- At a DG local system, every direct cocycle computes the direct map in homology. -/
theorem IsDirectCocycle.directHomologyMap_app (h : Γ₀.IsDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) ν)
    (h₁ : D₁.IsSublevelRegion) (n : ℤ) (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (Γ₀.directHomologyMap Γ₁ h₁ j n).app 𝓕 =
      HomologicalComplex.homologyMap (ν.continuationHom 𝓕.isDGRightModule) n := by
  rw [h.directHomologyMap_eq h₁, Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map,
    cocycleHom_app]
  -- The two sides differ only in how the source and target of the continuation map are written:
  -- as DG Morse complexes and as twisted complexes, which agree by
  -- `complexFunctor_eq_twistedCochainComplexFunctor`, proved by `rfl`.
  rfl

/-- **Homotopy invariance**: homotopic maps over `Y` have the same direct map in homology. -/
theorem directHomologyMap_eq_of_homotopic (h₁ : D₁.IsSublevelRegion) (hj : j.Homotopic j')
    (n : ℤ) : Γ₀.directHomologyMap.{uM} Γ₁ h₁ j n = Γ₀.directHomologyMap Γ₁ h₁ j' n := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  rw [hν.directHomologyMap_eq h₁, (hν.of_homotopic (hj.evalOverMap D₀ D₁)).directHomologyMap_eq h₁]

/-- The direct map of the identity is the identity. -/
@[simp]
theorem directHomologyMap_id (Γ₀ : D₀.CellChains)
    (h₀ : D₀.IsSublevelRegion) (n : ℤ) :
    Γ₀.directHomologyMap.{uM} Γ₀ h₀ (.id φ₀) n = 𝟙 _ := by
  classical
  rw [((isDirectCocycle_refl Γ₀).of_homotopic
    (evalOverMap_id_homotopic D₀).symm).directHomologyMap_eq h₀, cocycleHom_refl,
    Functor.whiskerRight_id']

/-- **Functoriality**: the direct map of a composite over `Y` is the composite of the direct
maps. -/
@[reassoc]
theorem directHomologyMap_comp (h₁ : D₁.IsSublevelRegion) (h₂ : D₂.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (j' : MooreOverMap φ₁ φ₂) (n : ℤ) :
    Γ₀.directHomologyMap.{uM} Γ₁ h₁ j n ≫ Γ₁.directHomologyMap Γ₂ h₂ j' n =
      Γ₀.directHomologyMap Γ₂ h₂ (j'.comp j) n := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  obtain ⟨μ, hμ⟩ := Γ₁.exists_isDirectCocycle Γ₂ (evalOverMap D₁ D₂ j') h₂
  rw [hν.directHomologyMap_eq h₁, hμ.directHomologyMap_eq h₂,
    ((hν.comp hμ).of_homotopic (evalOverMap_comp_homotopic D₀ D₁ D₂ j j')).directHomologyMap_eq h₂,
    cocycleHom_comp, Functor.whiskerRight_comp]

variable (Γ₀ Γ₁) in
/-- **Homotopy equivalences over `Y` between sublevel regions induce isomorphisms in DG Morse
homology**, natural in the DG local system. -/
def directHomologyIso (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (i : MooreOverMap φ₁ φ₀) (hij : (i.comp j).Homotopic (.id φ₀))
    (hji : (j.comp i).Homotopic (.id φ₁)) (n : ℤ) :
    D₀.complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      D₁.complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ n where
  hom := Γ₀.directHomologyMap Γ₁ h₁ j n
  inv := Γ₁.directHomologyMap Γ₀ h₀ i n
  hom_inv_id := by
    rw [directHomologyMap_comp, directHomologyMap_eq_of_homotopic h₀ hij, directHomologyMap_id]
  inv_hom_id := by
    rw [directHomologyMap_comp, directHomologyMap_eq_of_homotopic h₁ hji, directHomologyMap_id]

@[simp]
theorem directHomologyIso_hom (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (i : MooreOverMap φ₁ φ₀) (hij : (i.comp j).Homotopic (.id φ₀))
    (hji : (j.comp i).Homotopic (.id φ₁)) (n : ℤ) :
    (Γ₀.directHomologyIso.{uM} Γ₁ h₀ h₁ j i hij hji n).hom = Γ₀.directHomologyMap Γ₁ h₁ j n :=
  (rfl)

@[simp]
theorem directHomologyIso_inv (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (i : MooreOverMap φ₁ φ₀) (hij : (i.comp j).Homotopic (.id φ₀))
    (hji : (j.comp i).Homotopic (.id φ₁)) (n : ℤ) :
    (Γ₀.directHomologyIso.{uM} Γ₁ h₀ h₁ j i hij hji n).inv = Γ₁.directHomologyMap Γ₀ h₀ i n :=
  (rfl)

end CellChains

/-- **The direct map of a direct map datum induces the direct map in homology.** When `1` is the
only unit of the coefficients, let `T` be a direct map datum along `g : W₀ → W₁` and a homotopy `Hj`
from `φ₀` to `φ₁ ∘ g`, into a sublevel region. The morphism of DG Morse complexes of `T`, given by
the spaces of continuation trajectories, induces in homology the direct map of `g` and the tracks of
`Hj`, for all cell chains. -/
theorem DirectMapDatum.whiskerRight_hom [Subsingleton kˣ] {g : C(M, M')} {hg : MapsTo g W₀ W₁}
    {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))} (T : D₀.DirectMapDatum D₁ Hj)
    (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains) (h₁ : D₁.IsSublevelRegion) (n : ℤ) :
    Functor.whiskerRight T.hom.{uM} (HomologicalComplex.homologyFunctor _ _ n) =
      Γ₀.directHomologyMap Γ₁ h₁ (.ofHomotopy _ Hj) n := by
  rw [((T.isDirectCocycle Γ₀ Γ₁).of_homotopic
    T.ofHomotopy_evalHomotopy_homotopic).directHomologyMap_eq h₁, DirectMapDatum.hom_def]

/-- **The DG Morse homology of a region does not depend on the datum**, over every commutative ring:
let `D` and `D'` be DG Morse data for the same map `φ₀ : W₀ → Y`, for whose Morse functions `W₀` is
a union of path components of a strict sublevel, and whose chain systems extend to the Latour cells.
Then their DG Morse homologies are isomorphic, naturally in the DG local system. The isomorphism is
the direct map of the identity for a choice of cell chains
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyIso`). -/
theorem nonempty_complexFunctor_comp_homologyFunctor_iso {D D' : DGMorseRegionDatum E φ₀ y₀ k}
    (h : D.IsSublevelRegion) (h' : D'.IsSublevelRegion)
    (hD : D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem)
    (hD' : D'.isAdapted.ExtendsToLatourCells D'.level_ne D'.chainSystem) (n : ℤ) :
    Nonempty (D.complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      D'.complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ n) := by
  obtain ⟨Γ⟩ := nonempty_cellChains_iff.2 hD
  obtain ⟨Γ'⟩ := nonempty_cellChains_iff.2 hD'
  exact ⟨Γ.directHomologyIso Γ' h h' (.id φ₀) (.id φ₀)
    (by rw [MooreOverMap.id_comp]) (by rw [MooreOverMap.id_comp]) n⟩

end Homology

end TauCeti.DGMorseRegionDatum
