/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Representing
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region
import TauCeti.Topology.Homotopy.Extension.Finite

/-!
# DG Morse homology of a saturated region does not depend on the chain system

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient
satisfying the Morse–Smale condition, and let `W` be a region of `M` saturated for the sublevels of
`f`, such as a strict sublevel or a union of path components of one. The DG Morse complex of `W`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplex`), with coefficients in a DG local system on
`(Y, y₀)`, is built from two choices: a twisting chain system on the trajectory spaces, and a map
`θ : W → Y` sending the critical points in `W` to `y₀`. This file shows that both choices exist, and
that the homology does not depend on them.

* **The chain system.** A homotopy of twisting chain systems restricts to the critical points in
  `W`, and gives an isomorphism of the DG Morse complexes of `W`, natural in the DG local system
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexFunctorIsoOfHomotopy`). With coefficients
  in a ring whose only unit is `1`, such as `ZMod 2`, two chain systems representing the fundamental
  classes of the trajectory spaces
  (`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses`) are homotopic, so they give
  isomorphic complexes.
* **The evaluation map.** Usually a map `φ : W → Y` is given which does not collapse the critical
  points. If `W` is open and the images of its critical points can be joined to `y₀`, then `φ` is
  homotopic to a map `θ` sending all of them to `y₀`
  (`TauCeti.IsMorse.exists_homotopic_forall_criticalPointsIn_eq`), because a finite set of points of
  a manifold has the homotopy extension property. Two such maps are homotopic to each other, through
  a homotopy which moves the base point along loops.

Together, the DG Morse homology of `W` depends only on the homotopy class of `φ`, on the function,
on the pseudo-gradient and on the levels recording the trajectories
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homology_dgMorseRegionComplex_iso`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `RepresentsFundamentalClasses`: a twisting chain system represents the fundamental classes of the
  trajectory spaces relative to their boundaries.
* `regionHomotopyCocycle`: the continuation cocycle of a homotopy of chain systems on a region.
* `dgMorseRegionComplexFunctorIsoOfHomotopy`: the isomorphism of DG Morse complexes of a region
  given by a homotopy of chain systems.

## Main results

* `TauCeti.IsMorse.exists_homotopic_forall_criticalPointsIn_eq`: a map on an open region is
  homotopic to one collapsing the critical points.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_representsFundamentalClasses`: chain systems
  representing the fundamental classes exist, for coefficients whose only unit is `1`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseRegionComplexFunctor_iso`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homology_dgMorseRegionComplex_iso`:
  independence of the chain system, and of the chain system and the evaluation map.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Propositions 5.2.6 and 5.2.8 and
  Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Collapsing the critical points -/

/-- **Evaluation maps collapsing the critical points exist.** Let `f` be a Morse function on a
compact manifold, `W` an open subset, and `φ : W → Y` a map sending each critical point of `f` in
`W` to a point which can be joined to `y₀`. Then `φ` is homotopic to a map sending every critical
point of `f` in `W` to `y₀`. -/
theorem IsMorse.exists_homotopic_forall_criticalPointsIn_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] {f : M → ℝ}
    (hf : IsMorse 𝓘(ℝ, E) f) {W : Set M} (hW : IsOpen W) {Y : Type*} [TopologicalSpace Y]
    (φ : C(W, Y)) {y₀ : Y}
    (h : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, Joined (φ ⟨x, x.property⟩) y₀) :
    ∃ θ : C(W, Y), φ.Homotopic θ ∧
      ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀ := by
  -- An open subset is charted on the model space of the manifold.
  let : ChartedSpace E W := inferInstanceAs (ChartedSpace E (⟨W, hW⟩ : TopologicalSpace.Opens M))
  obtain ⟨θ, hθ, hθy⟩ := (hf.finite_criticalPoints.preimage
    (Subtype.val_injective (p := (· ∈ W))).injOn).exists_homotopic_forall_eq E φ (y₀ := y₀)
      fun x hx ↦ h ⟨⟨x, hx⟩, x.property⟩
  exact ⟨θ, hθ, fun x ↦ hθy _ x.val.property⟩

namespace IsAdaptedPseudoGradient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-! ### Homotopies of chain systems -/

section Homotopy

variable {Y : Type*} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

section Cocycle

variable {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S S' : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- **The continuation cocycle of a homotopy of chain systems on a saturated region** `W`, between
the Barraud–Cornea cocycles of `W` for `S` and `S'`: the matrix `1 + q_* h` of push-forwards of the
chains `h` of the homotopy between critical points in `W`, along the evaluation `q` of the broken
trajectories in `W` into Moore loops. -/
def regionHomotopyCocycle (T : S.Homotopy S') :
    ContinuationCocycle (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S)
      (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S') :=
  (T.restrict (criticalPointsIn 𝓘(ℝ, E) f W)
    (hX.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf hdense hW)).continuationCocycle
      (mooreLoopEvaluation (hX.source_regionLevelPath hf hdense hW)
        (hX.target_regionLevelPath hf hdense hW) hθ)
      (mooreLoopEvaluation_mul _ _ hθ
        (hX.regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc))

/-- The entries of the continuation cocycle of a homotopy of chain systems on a saturated region:
the Kronecker symbol plus the push-forward of the chain of the homotopy into Moore loops. -/
@[simp]
theorem regionHomotopyCocycle_ν (T : S.Homotopy S') (x y : criticalPointsIn 𝓘(ℝ, E) f W) :
    (hX.regionHomotopyCocycle hf hdense hW hc hθ T).ν x y =
      (1 : Matrix _ _ (loopChainAlgebra Y y₀ R)) x y +
        cubicalChainSumMap R (mooreLoopEvaluation (hX.source_regionLevelPath hf hdense hW)
          (hX.target_regionLevelPath hf hdense hW) hθ x y) (T.chain x y) := by
  rw [regionHomotopyCocycle, TwistingChainSystem.Homotopy.continuationCocycle_ν,
    TwistingChainSystem.Homotopy.restrict_chain]

end Cocycle

variable {S S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
  (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- **The continuation cocycle of a homotopy of chain systems on a saturated region is invertible**
under the Morse–Smale condition, for chain systems graded by the Morse index: there are no
trajectories between critical points of equal index. -/
theorem isUnit_regionHomotopyCocycle (hMS : hX.IsMorseSmale) (T : S.Homotopy S') :
    IsUnit (Matrix.of (hX.regionHomotopyCocycle hf hdense hW hc hθ T).ν) :=
  TwistingChainSystem.Homotopy.isUnit_continuationCocycle _ _ fun x y hxy ↦ by
    have := hMS.isEmpty_morseBrokenTrajectorySpace_of_le (c := c) hf (x := x) (y := y)
      (by exact_mod_cast hxy.le)
    exact Subsingleton.elim _ _

/-- **Homotopic chain systems give isomorphic DG Morse complexes of a saturated region**, naturally
in the DG local system, under the Morse–Smale condition: the isomorphism of functors given at each
DG local system by the continuation map of
`TauCeti.IsAdaptedPseudoGradient.regionHomotopyCocycle`. -/
def dgMorseRegionComplexFunctorIsoOfHomotopy (hMS : hX.IsMorseSmale) (T : S.Homotopy S') :
    hX.dgMorseRegionComplexFunctor.{uM} hf hdense hW hc hθ S ≅
      hX.dgMorseRegionComplexFunctor.{uM} hf hdense hW hc hθ S' :=
  NatIso.ofComponents
    (fun 𝓕 ↦ (hX.regionHomotopyCocycle hf hdense hW hc hθ T).continuationIsoOfIsUnit
      (hX.isUnit_regionHomotopyCocycle hf hdense hW hc hθ hMS T) 𝓕.isDGRightModule)
    fun {𝓕 𝓖} ψ ↦ by
      rw [ContinuationCocycle.continuationIsoOfIsUnit_hom,
        ContinuationCocycle.continuationIsoOfIsUnit_hom, dgMorseRegionComplexFunctor_map,
        dgMorseRegionComplexFunctor_map]
      exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm

/-- The isomorphism of DG Morse complexes of a saturated region given by a homotopy of chain systems
is the continuation map of its continuation cocycle. -/
@[simp]
theorem dgMorseRegionComplexFunctorIsoOfHomotopy_hom_app (hMS : hX.IsMorseSmale)
    (T : S.Homotopy S') (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseRegionComplexFunctorIsoOfHomotopy hf hdense hW hc hθ hMS T).hom.app 𝓕 =
      (hX.regionHomotopyCocycle hf hdense hW hc hθ T).continuationHom 𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_hom ..

end Homotopy

end IsAdaptedPseudoGradient

/-! ### Chain systems representing the fundamental classes -/

namespace IsAdaptedPseudoGradient

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type} [CommRing k]

/-- A twisting chain system on the compactified trajectory spaces `L(x, y)` of a Morse function
**represents the fundamental classes** if its chain at each pair with `ind y < ind x` represents a
class of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` which generates the local homology at every
unbroken trajectory. -/
def RepresentsFundamentalClasses (S : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k) :
    Prop :=
  ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
    (∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ x y)) ∧
    TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ

/-- A twisting chain system represents the fundamental classes when it represents, relative to the
boundaries of the trajectory spaces, a family of classes which are fundamental classes at the pairs
with `ind y < ind x`. -/
theorem representsFundamentalClasses_iff {S : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k} :
    hX.RepresentsFundamentalClasses hc S ↔ ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ :=
  Iff.rfl

namespace IsMorseSmale

variable {hX} {hc} [Countable ι] [Subsingleton kˣ] (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include h hf hdense

variable (hc k) in
/-- **Chain systems representing the fundamental classes exist**
(Barraud–Damian–Humilière–Oancea, Proposition 5.2.6, when `1` is the only unit of `k`). -/
theorem exists_representsFundamentalClasses :
    ∃ S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k, hX.RepresentsFundamentalClasses hc S :=
  let ⟨μ, hμ, S, hS⟩ := h.exists_isRepresenting_of_subsingleton_units hf hc hdense k
  ⟨S, μ, hμ, hS⟩

variable {S S' : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
  (hX.morseBrokenTrajectorySpaceComp hc) k}
  (hS : hX.RepresentsFundamentalClasses hc S) (hS' : hX.RepresentsFundamentalClasses hc S')
  {W : Set M} (hW : IsSublevelSaturated f W) [DecidablePred (· ∈ W)]
include hS hS'

/-- **The DG Morse complex of a saturated region does not depend on the chain system**: two chain
systems representing the fundamental classes give isomorphic DG Morse complexes, naturally in the DG
local system. -/
theorem nonempty_dgMorseRegionComplexFunctor_iso {Y : Type*} [TopologicalSpace Y] {θ : C(W, Y)}
    {y₀ : Y} (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀) :
    Nonempty (hX.dgMorseRegionComplexFunctor.{uM} hf hdense hW hc hθ S ≅
      hX.dgMorseRegionComplexFunctor.{uM} hf hdense hW hc hθ S') := by
  classical
  obtain ⟨μ, hμ, hS⟩ := hS
  obtain ⟨μ', hμ', hS'⟩ := hS'
  exact (h.nonempty_homotopy_of_subsingleton_units hf hc hdense k hμ hμ' hS hS').map
    (hX.dgMorseRegionComplexFunctorIsoOfHomotopy hf hdense hW hc hθ h)

/-- **The DG Morse homology of a saturated region depends neither on the chain system nor on the
evaluation map up to homotopy.** Let `S` and `S'` be chain systems representing the fundamental
classes, and let `θ` and `θ'` be homotopic maps on the region, both sending its critical points to
`y₀`. Then the DG Morse complexes built from `(θ, S)` and from `(θ', S')` have isomorphic homology,
for every DG local system. -/
theorem nonempty_homology_dgMorseRegionComplex_iso {Y : Type} [TopologicalSpace Y]
    {θ θ' : C(W, Y)} {y₀ : Y} (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
    (hθ' : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ' ⟨x, x.property⟩ = y₀) (hθθ' : θ.Homotopic θ')
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (n : ℤ) :
    Nonempty ((hX.dgMorseRegionComplex hf hdense hW hc hθ S 𝓕).homology n ≅
      (hX.dgMorseRegionComplex hf hdense hW hc hθ' S' 𝓕).homology n) := by
  classical
  obtain ⟨H⟩ := hθθ'
  obtain ⟨T⟩ := hX.nonempty_regionChainSystem_markedHomotopy hf hdense hW hc (S := S)
  obtain ⟨e⟩ := h.nonempty_dgMorseRegionComplexFunctor_iso.{uM} hf hdense hS hS' hW hθ'
  exact ⟨hX.dgMorseRegionHomologyCollapseIso hf hdense hW hc hθ hθ' H T h 𝓕 n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (e.app 𝓕)⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
