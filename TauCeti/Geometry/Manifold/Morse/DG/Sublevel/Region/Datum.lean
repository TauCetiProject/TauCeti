/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.ChainSystem
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Homotopy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.Stable.Existence
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting

/-!
# DG Morse data on a region of a closed manifold

Let `W` be a region of a closed manifold `M`, `φ : W → Y` a continuous map, and `y₀` a point of `Y`.
To compute the homology of `W` with coefficients in the pullback along `φ` of a DG local system on
`(Y, y₀)` by Morse theory, one chooses

* a Morse function `f` on `M` for whose sublevels `W` is saturated
  (`TauCeti.IsSublevelSaturated`), for instance one having `W` as a strict sublevel;
* an adapted pseudo-gradient satisfying the Morse–Smale condition;
* levels recording its broken trajectories;
* a map `θ : W → Y` sending every critical point of `f` in `W` to `y₀`, with a homotopy from `φ` to
  `θ`;
* a twisting chain system on the trajectory spaces representing their fundamental classes.

Such a choice is a **DG Morse datum** of `W` (`TauCeti.DGMorseRegionDatum`). It has a DG Morse
complex for every DG local system `𝓕` on `(Y, y₀)`
(`TauCeti.DGMorseRegionDatum.complexFunctor`), functorial in `𝓕` and sending quasi-isomorphisms to
quasi-isomorphisms. The homotopy from `φ` to `θ` is part of the datum because the comparison of the
complexes of two data depends on it: a homotopy from `φ` to itself moves the base point along loops,
which act on the homology. The complex itself uses only `θ`.

For coefficients in any commutative ring, a DG Morse datum with a given Morse function exists as
soon as `W` is open and saturated and its critical points are mapped into the path component of `y₀`
(`TauCeti.DGMorseRegionDatum.exists_morseFunction_eq`), and its chain system can be chosen to extend
to the Latour cells (`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`). This is not part of
the definition, because over rings such as `ℤ`, on a manifold which is not orientable, it is not
kept by the passage to the opposite Morse function `-f`.

When `1` is the only unit of the ring, as in `ZMod 2`, the chain system of every datum extends to
the Latour cells (`TauCeti.DGMorseRegionDatum.extendsToLatourCells`), and the homology
does not depend on `θ` and on the chain system
(`TauCeti.DGMorseRegionDatum.nonempty_homology_complexFunctor_iso`).

## Main definitions

* `TauCeti.DGMorseRegionDatum`: a DG Morse datum of a region.
* `TauCeti.DGMorseRegionDatum.complexFunctor`: its DG Morse complex, as a functor of the DG local
  system.
* `TauCeti.DGMorseRegionDatum.cocycle`: its Barraud–Cornea cocycle, whose twisted complexes are the
  DG Morse complexes.
* `TauCeti.DGMorseRegionDatum.IsSublevelRegion`: the region is a union of path components of a
  strict sublevel of the Morse function of the datum.

## Main results

* `TauCeti.DGMorseRegionDatum.exists_morseFunction_eq`: existence for a given Morse function.
* `TauCeti.DGMorseRegionDatum.extendsToLatourCells`: when `1` is the only unit, the chain system of
  every datum extends to the Latour cells.
* `TauCeti.DGMorseRegionDatum.quasiIso_complexFunctor_map`: invariance under quasi-isomorphisms of
  DG local systems.
* `TauCeti.DGMorseRegionDatum.nonempty_homology_complexFunctor_iso`: independence of the evaluation
  map and of the chain system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

/-- **A DG Morse datum** of a region `W` of a closed manifold `M`, for a map `φ : W → Y`, a base
point `y₀` of `Y`, and coefficients in `k`: a Morse function for whose sublevels `W` is saturated,
with a Morse–Smale pseudo-gradient and levels recording its broken trajectories, a map `θ : W → Y`
sending the critical points in `W` to `y₀`, with a homotopy from `φ` to `θ`, and a twisting chain
system representing the fundamental classes of the trajectory spaces. -/
structure DGMorseRegionDatum (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] {W : Set M} {Y : Type*}
    [TopologicalSpace Y] (φ : C(W, Y)) (y₀ : Y) (k : Type) [CommRing k] where
  /-- The Morse function. -/
  morseFunction : M → ℝ
  isMorse : IsMorse 𝓘(ℝ, E) morseFunction
  isSublevelSaturated : IsSublevelSaturated morseFunction W
  /-- The pseudo-gradient. -/
  pseudoGradient : (x : M) → TangentSpace 𝓘(ℝ, E) x
  isAdapted : IsAdaptedPseudoGradient morseFunction pseudoGradient
  isMorseSmale : isAdapted.IsMorseSmale
  /-- The levels on which the broken trajectories are recorded. -/
  level : ℕ → ℝ
  level_ne : ∀ i (x : criticalPoints 𝓘(ℝ, E) morseFunction), level i ≠ morseFunction x
  subset_closure_range_level : ∀ x y : criticalPoints 𝓘(ℝ, E) morseFunction,
    Ioo (morseFunction y) (morseFunction x) ⊆ closure (range level)
  /-- The evaluation map, which collapses the critical points in `W`. -/
  eval : C(W, Y)
  /-- The homotopy to the evaluation map. It is recorded, and not only its existence, since the
  comparison of the DG Morse complexes of two data depends on it. -/
  evalHomotopy : φ.Homotopy eval
  eval_eq : ∀ x : criticalPointsIn 𝓘(ℝ, E) morseFunction W, eval ⟨x, x.property⟩ = y₀
  /-- The critical points are finite in number, by compactness; an enumeration is recorded. -/
  [fintypeCriticalPoints : Fintype (criticalPoints 𝓘(ℝ, E) morseFunction)]
  /-- The twisting chain system on the trajectory spaces. -/
  chainSystem : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, E) morseFunction ↦
      (manifoldMorseIndex 𝓘(ℝ, E) morseFunction x : ℤ))
    (isAdapted.morseBrokenTrajectorySpaceComp level_ne) k
  representsFundamentalClasses : isAdapted.RepresentsFundamentalClasses level_ne chainSystem

namespace DGMorseRegionDatum

attribute [instance] fintypeCriticalPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W : Set M} {k : Type} [CommRing k]

section

variable {Y : Type*} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y}

/-- **DG Morse data exist for every Morse function.** Let `f` be a Morse function on a closed
manifold, `W` an open region saturated for the sublevels of `f`, and `φ : W → Y` a map sending each
critical point of `f` in `W` to a point which can be joined to `y₀`. With coefficients in any
commutative ring, there is a DG Morse datum of `W` with Morse function `f` whose chain system
extends to the Latour cells. -/
theorem exists_morseFunction_eq {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
    (hWo : IsOpen W) (hW : IsSublevelSaturated f W)
    (h : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, Joined (φ ⟨x, x.property⟩) y₀) :
    ∃ D : DGMorseRegionDatum E φ y₀ k, D.morseFunction = f ∧
      D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem := by
  obtain ⟨X, hX, hMS⟩ := hf.exists_isMorseSmale
  obtain ⟨c, hc, hdense⟩ := hf.exists_levels
  obtain ⟨θ, hθ, hθy⟩ := hf.exists_homotopic_forall_criticalPointsIn_eq hWo φ h
  have := hf.finite_criticalPoints.fintype
  obtain ⟨S, hS, hS'⟩ :=
    hMS.exists_representsFundamentalClasses_and_extendsToLatourCells hf hc hdense k
  exact ⟨⟨f, hf, hW, X, hX, hMS, c, hc, hdense, θ, hθ.some, hθy, S, hS⟩, rfl, hS'⟩

variable (D : DGMorseRegionDatum E φ y₀ k)

/-- The region of a DG Morse datum is a **sublevel region** if it is a union of path components of a
strict sublevel of the Morse function of the datum. -/
def IsSublevelRegion : Prop :=
  ∃ b : ℝ, W ⊆ {m | D.morseFunction m < b} ∧
    ∀ x ∈ W, pathComponentIn {m | D.morseFunction m < b} x ⊆ W

variable {D} in
/-- A sublevel region is a union of path components of some strict sublevel. -/
theorem isSublevelRegion_iff : D.IsSublevelRegion ↔
    ∃ b : ℝ, W ⊆ {m | D.morseFunction m < b} ∧
      ∀ x ∈ W, pathComponentIn {m | D.morseFunction m < b} x ⊆ W :=
  Iff.rfl

/-- When `1` is the only unit of the coefficient ring, the chain system of every DG Morse datum
extends to the Latour cells. -/
theorem extendsToLatourCells [Subsingleton kˣ] :
    D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem :=
  D.representsFundamentalClasses.extendsToLatourCells D.isMorseSmale D.isMorse D.level_ne
    D.subset_closure_range_level

variable [DecidablePred (· ∈ W)]

/-- **The DG Morse complex of a DG Morse datum**, as a functor of the DG local system on
`(Y, y₀)`. -/
@[expose] def complexFunctor : DGLocalSystem.{uM} Y y₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  D.isAdapted.dgMorseRegionComplexFunctor D.isMorse D.subset_closure_range_level
    D.isSublevelSaturated D.level_ne D.eval_eq D.chainSystem

/-- The DG Morse complex of a DG Morse datum is the DG Morse complex of its saturated region. -/
theorem complexFunctor_def :
    D.complexFunctor =
      D.isAdapted.dgMorseRegionComplexFunctor.{uM} D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne D.eval_eq D.chainSystem :=
  (rfl)

/-- The DG Morse complex of a DG Morse datum at a DG local system is the DG Morse complex of its
saturated region. -/
@[simp]
theorem complexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.complexFunctor.obj 𝓕 =
      D.isAdapted.dgMorseRegionComplex D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne D.eval_eq D.chainSystem 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the DG Morse complexes of a DG Morse datum through the
morphism of twisted complexes of the Barraud–Cornea cocycle of its region. -/
@[simp]
theorem complexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} (ψ : 𝓕 ⟶ 𝓖) :
    D.complexFunctor.map ψ =
      (D.isAdapted.regionBarraudCorneaCocycle D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne D.eval_eq D.chainSystem).twistedCochainComplexMap
          𝓕.isDGRightModule 𝓖.isDGRightModule ψ :=
  (rfl)

/-- **The Barraud–Cornea cocycle of a DG Morse datum**: the cocycle of its region, whose twisted
complexes are the DG Morse complexes of the datum. -/
@[expose] def cocycle :
    TwistingCocycle (R := k) (A := loopChainAlgebra Y y₀ k)
      (cubicalChainGrading (MooreLoopSpace Y y₀) k)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) k)
      (criticalPointsIn 𝓘(ℝ, E) D.morseFunction W)
      fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (x : M) : ℤ) :=
  D.isAdapted.regionBarraudCorneaCocycle D.isMorse D.subset_closure_range_level
    D.isSublevelSaturated D.level_ne D.eval_eq D.chainSystem

/-- The Barraud–Cornea cocycle of a DG Morse datum is the Barraud–Cornea cocycle of its saturated
region. -/
theorem cocycle_def :
    D.cocycle =
      D.isAdapted.regionBarraudCorneaCocycle D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne D.eval_eq D.chainSystem :=
  (rfl)

/-- The entry at `(x, y)` of the Barraud–Cornea cocycle of a DG Morse datum is the push-forward of
the chain of the trajectory space from `x` to `y` along its evaluation into Moore loops. -/
@[simp]
theorem cocycle_m (x y : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W) :
    D.cocycle.m x y =
      cubicalChainSumMap k (mooreLoopEvaluation
        (D.isAdapted.source_regionLevelPath D.isMorse D.subset_closure_range_level
          D.isSublevelSaturated)
        (D.isAdapted.target_regionLevelPath D.isMorse D.subset_closure_range_level
          D.isSublevelSaturated) D.eval_eq x y) (D.chainSystem.chain x y) :=
  D.isAdapted.regionBarraudCorneaCocycle_m _ _ _ _ _ _ x y

/-- The DG Morse complexes of a DG Morse datum are the twisted complexes of its Barraud–Cornea
cocycle. -/
theorem complexFunctor_eq_twistedCochainComplexFunctor :
    D.complexFunctor.{uM} =
      D.cocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k) :=
  (rfl)

/-- A quasi-isomorphism of DG local systems induces a quasi-isomorphism of the DG Morse complexes of
a DG Morse datum. -/
theorem quasiIso_complexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} {ψ : 𝓕 ⟶ 𝓖}
    (hψ : DGRightModuleCat.IsQuasiIso ψ) : QuasiIso (D.complexFunctor.map ψ) :=
  D.isAdapted.quasiIso_dgMorseRegionComplexFunctor_map _ _ _ _ _ _ hψ

end

/-- **The DG Morse homology of a DG Morse datum depends only on its Morse function, its
pseudo-gradient and its levels**: with coefficients in a ring whose only unit is `1`, such as
`ZMod 2`, replacing the evaluation map by any map `θ` homotopic to `φ` and sending the critical
points in `W` to `y₀`, and the chain system by any one representing the fundamental classes, gives
isomorphic homology for every DG local system. -/
theorem nonempty_homology_complexFunctor_iso [Subsingleton kˣ] {Y : Type} [TopologicalSpace Y]
    {φ : C(W, Y)} {y₀ : Y} (D : DGMorseRegionDatum E φ y₀ k) [DecidablePred (· ∈ W)] {θ : C(W, Y)}
    (hθ : φ.Homotopic θ)
    (hθy : ∀ x : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W, θ ⟨x, x.property⟩ = y₀)
    {S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) D.morseFunction ↦
        (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction x : ℤ))
      (D.isAdapted.morseBrokenTrajectorySpaceComp D.level_ne) k}
    (hS : D.isAdapted.RepresentsFundamentalClasses D.level_ne S)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (n : ℤ) :
    Nonempty ((D.complexFunctor.obj 𝓕).homology n ≅
      (D.isAdapted.dgMorseRegionComplex D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne hθy S 𝓕).homology n) :=
  D.isMorseSmale.nonempty_homology_dgMorseRegionComplex_iso D.isMorse D.subset_closure_range_level
    D.representsFundamentalClasses hS D.isSublevelSaturated D.eval_eq hθy
    (ContinuousMap.Homotopic.symm ⟨D.evalHomotopy⟩ |>.trans hθ) 𝓕 n

end DGMorseRegionDatum

end TauCeti
