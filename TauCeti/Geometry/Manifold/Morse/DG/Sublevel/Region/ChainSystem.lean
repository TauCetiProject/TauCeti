/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Representing
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region

/-!
# DG Morse homology of a saturated region does not depend on the chain system

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient
satisfying the Morse–Smale condition, and let `W` be a region of `M` saturated for the sublevels of
`f`, such as a strict sublevel or a union of path components of one. The DG Morse complex of `W`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplex`), with coefficients in a DG local system on
`(Y, y₀)`, is built from two choices: a twisting chain system on the trajectory spaces, and a map
`θ : W → Y` sending the critical points in `W` to `y₀`. This file shows that the homology does not
depend on these choices. Both choices exist, by results proved elsewhere and recalled below.

* **The chain system.** A homotopy of twisting chain systems restricts to the critical points in
  `W`, and gives an isomorphism of the DG Morse complexes of `W`, natural in the DG local system
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexFunctorIsoOfHomotopy`). The zero homotopy
  gives the identity and a composite of homotopies gives the composite isomorphism
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexFunctorIsoOfHomotopy_refl`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexFunctorIsoOfHomotopy_trans`). With
  coefficients in a ring whose only unit is `1`, such as `ZMod 2`, two chain systems representing
  the fundamental classes of the trajectory spaces
  (`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing`) are homotopic, so they give
  isomorphic complexes. Such chain systems exist over every commutative ring
  (`exists_representsFundamentalClasses_and_hasRepresentingCellChains`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting`).
* **The evaluation map.** Usually a map `φ : W → Y` is given which does not collapse the critical
  points. If `W` is open and the images of its critical points can be joined to `y₀`, then `φ` is
  homotopic to a map `θ` sending all of them to `y₀`
  (`TauCeti.IsMorse.exists_homotopic_forall_criticalPointsIn_eq`, in
  `TauCeti.Geometry.Manifold.Morse.CriticalPoints.Homotopy`), because a finite set of points of a
  manifold has the homotopy extension property. Two such maps are homotopic to each other, through
  a homotopy which moves the base point along loops.

Together, the DG Morse homology of `W` depends only on the homotopy class of `φ`, on the homotopy
class of the chain system, on the function, on the pseudo-gradient and on the levels recording the
trajectories
(`IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homology_dgMorseRegionComplex_iso_of_homotopy`),
and with coefficients in a ring whose only unit is `1` not even on the chain system
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homology_dgMorseRegionComplex_iso`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionHomotopyCocycle`: the continuation cocycle of a homotopy of chain systems on a region.
* `dgMorseRegionComplexFunctorIsoOfHomotopy`: the isomorphism of DG Morse complexes of a region
  given by a homotopy of chain systems.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.regionHomotopyCocycle_refl`,
  `TauCeti.IsAdaptedPseudoGradient.regionHomotopyCocycle_trans`: the continuation cocycle of the
  zero homotopy is the Kronecker cocycle, and that of a composite is the product.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexFunctorIsoOfHomotopy_refl`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexFunctorIsoOfHomotopy_trans`: the
  corresponding identity and composition laws of the isomorphisms of DG Morse complexes.
* `IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homology_dgMorseRegionComplex_iso_of_homotopy`:
  independence of a homotopy class of chain systems and of the evaluation map.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseRegionComplexFunctor_iso`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homology_dgMorseRegionComplex_iso`:
  with coefficients in a ring whose only unit is `1`, independence of the chain system, and of the
  chain system and the evaluation map.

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

universe u uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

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

variable (S) in
/-- The continuation cocycle of the zero homotopy on a saturated region is the Kronecker cocycle. -/
@[simp]
theorem regionHomotopyCocycle_refl :
    hX.regionHomotopyCocycle hf hdense hW hc hθ (.refl S) =
      .refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero _ := by
  ext x y
  simp

/-- **The continuation cocycle of a composite of homotopies on a saturated region is the product**
of their continuation cocycles. -/
@[simp]
theorem regionHomotopyCocycle_trans
    {S'' : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R} (T : S.Homotopy S')
    (T' : S'.Homotopy S'') :
    hX.regionHomotopyCocycle hf hdense hW hc hθ
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) =
      (hX.regionHomotopyCocycle hf hdense hW hc hθ T).comp (loopChain_isDGAlgebra Y y₀ R)
        (hX.regionHomotopyCocycle hf hdense hW hc hθ T') := by
  rw [regionHomotopyCocycle, TwistingChainSystem.Homotopy.restrict_trans,
    TwistingChainSystem.Homotopy.continuationCocycle_trans]
  -- Both sides are products of the same entries `1 + q_* h`; compare them entry by entry.
  refine ContinuationCocycle.ext fun x y ↦ ?_
  simp only [ContinuationCocycle.comp_ν_apply, regionHomotopyCocycle_ν,
    TwistingChainSystem.Homotopy.continuationCocycle_ν,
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

/-- The inverse of the isomorphism of DG Morse complexes of a saturated region given by a homotopy
of chain systems is the continuation map of the inverse of its continuation cocycle. -/
@[simp]
theorem dgMorseRegionComplexFunctorIsoOfHomotopy_inv_app (hMS : hX.IsMorseSmale)
    (T : S.Homotopy S') (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseRegionComplexFunctorIsoOfHomotopy hf hdense hW hc hθ hMS T).inv.app 𝓕 =
      ((hX.regionHomotopyCocycle hf hdense hW hc hθ T).inverse (loopChain_isDGAlgebra Y y₀ R)
        ↑(hX.isUnit_regionHomotopyCocycle hf hdense hW hc hθ hMS T).unit⁻¹
        (hX.isUnit_regionHomotopyCocycle hf hdense hW hc hθ hMS T).mul_val_inv
        (hX.isUnit_regionHomotopyCocycle hf hdense hW hc hθ hMS T).val_inv_mul).continuationHom
          𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_inv ..

variable (S) in
/-- The isomorphism of DG Morse complexes of a saturated region given by the zero homotopy is the
identity. -/
@[simp]
theorem dgMorseRegionComplexFunctorIsoOfHomotopy_refl (hMS : hX.IsMorseSmale) :
    hX.dgMorseRegionComplexFunctorIsoOfHomotopy.{uM} hf hdense hW hc hθ hMS (.refl S) =
      Iso.refl _ :=
  Iso.ext <| NatTrans.ext <| funext fun 𝓕 ↦ by
    rw [dgMorseRegionComplexFunctorIsoOfHomotopy_hom_app, regionHomotopyCocycle_refl,
      ContinuationCocycle.continuationHom_refl, Iso.refl_hom, NatTrans.id_app]
    -- The object of `dgMorseRegionComplexFunctor` at `𝓕` is by definition the twisted complex of
    -- the region cocycle, so the two identities agree; a rewrite is blocked by the dependent type.
    rfl

/-- **The isomorphism of DG Morse complexes of a saturated region given by a composite of
homotopies is the composite of their isomorphisms.** -/
@[simp]
theorem dgMorseRegionComplexFunctorIsoOfHomotopy_trans (hMS : hX.IsMorseSmale)
    {S'' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T : S.Homotopy S') (T' : S'.Homotopy S'') :
    hX.dgMorseRegionComplexFunctorIsoOfHomotopy.{uM} hf hdense hW hc hθ hMS
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) =
      hX.dgMorseRegionComplexFunctorIsoOfHomotopy hf hdense hW hc hθ hMS T ≪≫
        hX.dgMorseRegionComplexFunctorIsoOfHomotopy hf hdense hW hc hθ hMS T' :=
  Iso.ext <| NatTrans.ext <| funext fun 𝓕 ↦ by
    rw [Iso.trans_hom, NatTrans.comp_app, dgMorseRegionComplexFunctorIsoOfHomotopy_hom_app,
      dgMorseRegionComplexFunctorIsoOfHomotopy_hom_app,
      dgMorseRegionComplexFunctorIsoOfHomotopy_hom_app, regionHomotopyCocycle_trans,
      ContinuationCocycle.continuationHom_comp]
    -- The two sides compose the same maps, in the category of twisted complexes on the left and
    -- through `dgMorseRegionComplexFunctor`, whose objects are by definition the twisted
    -- complexes, on the right.
    rfl

end Homotopy

/-! ### Independence of a homotopy class of chain systems and of the evaluation map -/

section Invariance

variable {Y R : Type u} [TopologicalSpace Y] [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidablePred (· ∈ W)]
  {S S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}

variable {hX hc} in
/-- **The DG Morse homology of a saturated region depends neither on the chain system up to
homotopy nor on the evaluation map up to homotopy.** Let `S` and `S'` be homotopic chain systems,
and let `θ` and `θ'` be homotopic maps on the region, both sending its critical points to `y₀`.
Then the DG Morse complexes built from `(θ, S)` and from `(θ', S')` have isomorphic homology, for
every DG local system, over any commutative ring. -/
theorem IsMorseSmale.nonempty_homology_dgMorseRegionComplex_iso_of_homotopy
    (h : hX.IsMorseSmale) (T : S.Homotopy S') {θ θ' : C(W, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
    (hθ' : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ' ⟨x, x.property⟩ = y₀) (hθθ' : θ.Homotopic θ')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    Nonempty ((hX.dgMorseRegionComplex hf hdense hW hc hθ S 𝓕).homology n ≅
      (hX.dgMorseRegionComplex hf hdense hW hc hθ' S' 𝓕).homology n) := by
  classical
  obtain ⟨H⟩ := hθθ'
  obtain ⟨T₀⟩ := hX.nonempty_regionChainSystem_markedHomotopy hf hdense hW hc (S := S)
  exact ⟨hX.dgMorseRegionHomologyCollapseIso hf hdense hW hc hθ hθ' H T₀ h 𝓕 n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((hX.dgMorseRegionComplexFunctorIsoOfHomotopy hf hdense hW hc hθ' h T).app 𝓕)⟩

end Invariance

end IsAdaptedPseudoGradient

namespace IsAdaptedPseudoGradient

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  {hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x}
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type} [CommRing k]

/-! ### Independence of the chain system and of the evaluation map -/

namespace IsMorseSmale

variable [Countable ι] [Subsingleton kˣ] (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include h hf hdense

variable {S S' : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
  (hX.morseBrokenTrajectorySpaceComp hc) k}
  (hS : hX.RepresentsFundamentalClasses hc S) (hS' : hX.RepresentsFundamentalClasses hc S')
  {W : Set M} (hW : IsSublevelSaturated f W) [DecidablePred (· ∈ W)]
include hS hS'

/-- **The DG Morse complex of a saturated region does not depend on the chain system**: with
coefficients in a ring whose only unit is `1`, such as `ZMod 2`, two chain systems representing the
fundamental classes give isomorphic DG Morse complexes, naturally in the DG local system. -/
theorem nonempty_dgMorseRegionComplexFunctor_iso {Y : Type*} [TopologicalSpace Y] {θ : C(W, Y)}
    {y₀ : Y} (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀) :
    Nonempty (hX.dgMorseRegionComplexFunctor.{uM} hf hdense hW hc hθ S ≅
      hX.dgMorseRegionComplexFunctor.{uM} hf hdense hW hc hθ S') := by
  classical
  obtain ⟨μ, hμ, hS⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  obtain ⟨μ', hμ', hS'⟩ := (hX.representsFundamentalClasses_iff hc).1 hS'
  exact (h.nonempty_homotopy_of_subsingleton_units hf hc hdense k hμ hμ' hS hS').map
    (hX.dgMorseRegionComplexFunctorIsoOfHomotopy hf hdense hW hc hθ h)

/-- **The DG Morse homology of a saturated region depends neither on the chain system nor on the
evaluation map up to homotopy.** Let the coefficient ring have `1` as its only unit, such as
`ZMod 2`. Let `S` and `S'` be chain systems representing the fundamental classes, and let `θ` and
`θ'` be homotopic maps on the region, both sending its critical points to `y₀`. Then the DG Morse
complexes built from `(θ, S)` and from `(θ', S')` have isomorphic homology, for every DG local
system. -/
theorem nonempty_homology_dgMorseRegionComplex_iso {Y : Type} [TopologicalSpace Y]
    {θ θ' : C(W, Y)} {y₀ : Y} (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
    (hθ' : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ' ⟨x, x.property⟩ = y₀) (hθθ' : θ.Homotopic θ')
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (n : ℤ) :
    Nonempty ((hX.dgMorseRegionComplex hf hdense hW hc hθ S 𝓕).homology n ≅
      (hX.dgMorseRegionComplex hf hdense hW hc hθ' S' 𝓕).homology n) := by
  classical
  obtain ⟨μ, hμ, hS⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  obtain ⟨μ', hμ', hS'⟩ := (hX.representsFundamentalClasses_iff hc).1 hS'
  obtain ⟨T⟩ := h.nonempty_homotopy_of_subsingleton_units hf hc hdense k hμ hμ' hS hS'
  exact h.nonempty_homology_dgMorseRegionComplex_iso_of_homotopy hf hdense hW T hθ hθ' hθθ' 𝓕 n

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
