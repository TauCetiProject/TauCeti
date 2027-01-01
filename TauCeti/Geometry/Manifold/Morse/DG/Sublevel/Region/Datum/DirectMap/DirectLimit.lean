/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap

/-!
# The direct limit of the direct system of a sequence of DG Morse data

Let `W₀, W₁, …` be regions of closed manifolds with maps `φₙ : Wₙ → Y` to a based space, let `Dₙ` be
a DG Morse datum of every `φₙ`, with coefficients in a ring whose only unit is `1`, and let `Tₙ` be
direct map data from `Dₙ` to `Dₙ₊₁`. They define a continuation system
(`TauCeti.DGMorseRegionDatum.directSystem`), and the direct limit of its cohomology is a functor of
the DG local system on `Y`. The maps from the DG Morse homologies of the regions to this direct
limit are `TauCeti.ContinuationSystem.toDirectLimitFunctor` of the direct system, and the universal
property of the direct limit, for natural maps and for maps at a single DG local system, is that of
`TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients` for an arbitrary continuation
system. This file states this universal property with compatibility required only for consecutive
regions, along the direct maps of the direct map data.

Over an arbitrary commutative ring, the direct limit of the DG Morse homologies of a sequence of
regions is defined from cell chains of the data instead of direct map data, in
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit`. The two direct
limits are compared there (`TauCeti.DGMorseRegionDatum.CellChains.directSystemLimitIso`).

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum`:

* `directSystemLimitDesc`, `directSystemLimitDescApp`: the maps out of the direct limit of the
  direct system of a sequence of direct map data induced by compatible maps out of the DG Morse
  homologies of the regions, naturally in the DG local system and at one DG local system.

## Main results

In the same namespace:

* `whiskerRight_hom_comp_toDirectLimitFunctor`: the maps from the regions are compatible with the
  direct maps.
* `toDirectLimitFunctor_directSystemLimitDesc`: the natural map induced by compatible natural maps
  restricts to each of them.
* `toDirectLimitFunctor_app_directSystemLimitDescApp`: the same at one DG local system.

Maps out of the direct limit are determined by the regions by
`TauCeti.ContinuationSystem.directLimitFunctor_hom_ext` and
`TauCeti.ContinuationSystem.directLimitFunctor_obj_hom_ext`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

universe uM

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y} {k : Type} [CommRing k] [Subsingleton kˣ]
  {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] {N : ℕ → Type} [∀ n, TopologicalSpace (N n)]
  [∀ n, ChartedSpace (E n) (N n)] [∀ n, IsManifold 𝓘(ℝ, E n) ∞ (N n)] [∀ n, CompactSpace (N n)]
  [∀ n, T2Space (N n)] {W : ∀ n, Set (N n)} [∀ n, DecidablePred (· ∈ W n)]
  {φ : ∀ n, C(W n, Y)} {D : ∀ n, DGMorseRegionDatum (E n) (φ n) y₀ k}
  [∀ n, DecidableEq (criticalPoints 𝓘(ℝ, E n) (D n).morseFunction)]
  {g : ∀ n, C(N n, N (n + 1))} {hg : ∀ n, Set.MapsTo (g n) (W n) (W (n + 1))}
  {Hj : ∀ n, (φ n).Homotopy ((φ (n + 1)).comp ((g n).mapsToRestrict (hg n)))}
  (T : ∀ n, (D n).DirectMapDatum (D (n + 1)) (Hj n)) (q : ℤ)

/-- The maps to the direct limit of a direct system are compatible with the direct maps of the
direct map data. The reassociated form is not a simp lemma: simp proves it from this one. -/
@[simp, reassoc]
theorem whiskerRight_hom_comp_toDirectLimitFunctor (n : ℕ) :
    Functor.whiskerRight (T n).hom.{uM} (HomologicalComplex.homologyFunctor _ _ q) ≫
      (directSystem D T).toDirectLimitFunctor.{0, 0, 0, uM} q (n + 1) =
        (directSystem D T).toDirectLimitFunctor.{0, 0, 0, uM} q n :=
  -- At `𝓕`, the composite is that of the map in homology of `(T n).hom.app 𝓕` with the map to the
  -- direct limit, and that map in homology is the transition map of the direct system.
  NatTrans.ext <| funext fun 𝓕 ↦
    (eq_whisker (directSystem_homologyFunctor_map_le_succ D T 𝓕 q n).symm _).trans
      ((directSystem D T).homologyFunctor_map_comp_toDirectLimitFunctor_app q (homOfLE n.le_succ) 𝓕)

section App

variable {T q} {𝓕 : DGLocalSystem.{uM} Y y₀ k} {P : ModuleCat.{uM} k}

/-- Maps out of the DG Morse homologies of the regions which are compatible with the direct maps of
consecutive regions are compatible with all continuation maps of the direct system. -/
private theorem homologyMap_continuationNatTrans_app_comp
    {f : ∀ n, ((D n).complexFunctor.obj 𝓕).homology q ⟶ P}
    (hf : ∀ n, HomologicalComplex.homologyMap ((T n).hom.app 𝓕) q ≫ f (n + 1) = f n)
    ⦃n m : ℕ⦄ (hnm : n ≤ m) :
    HomologicalComplex.homologyMap ((((directSystem D T).ν hnm).continuationNatTrans
      (loopChain_isDGAlgebra Y y₀ k)).app 𝓕) q ≫ f m = f n := by
  let α : (directSystem D T).homologyFunctor 𝓕.isDGRightModule q ⟶ (Functor.const ℕ).obj P :=
    NatTrans.ofSequence f fun n ↦ by
      rw [directSystem_homologyFunctor_map_le_succ]
      -- `hf n` is the naturality square at `n`, with the objects of the direct system written as
      -- the DG Morse homologies of the regions, which they are by definition.
      exact (hf n).trans (Category.comp_id _).symm
  -- This is the naturality of `α`, whose component at `n` is `f n` by `NatTrans.ofSequence_app`.
  exact (eq_whisker ((directSystem D T).homologyMap_continuationNatTrans_app q hnm 𝓕) _).trans
    ((α.naturality (homOfLE hnm)).trans (Category.comp_id _))

/-- **The universal property of the direct limit of a direct system at a DG local system** `𝓕`: maps
out of the DG Morse homologies of the regions with coefficients in `𝓕`, compatible with the direct
maps of the direct map data, induce a map out of the direct limit at `𝓕`. -/
def directSystemLimitDescApp (f : ∀ n, ((D n).complexFunctor.obj 𝓕).homology q ⟶ P)
    (hf : ∀ n, HomologicalComplex.homologyMap ((T n).hom.app 𝓕) q ≫ f (n + 1) = f n) :
    ((directSystem D T).directLimitFunctor.{0, 0, 0, uM} q).obj 𝓕 ⟶ P :=
  ContinuationSystem.directLimitFunctorDescApp.{0, 0, 0, uM} f
    (homologyMap_continuationNatTrans_app_comp hf)

/-- The map induced by compatible maps at a DG local system restricts to each of them. -/
@[reassoc (attr := simp)]
theorem toDirectLimitFunctor_app_directSystemLimitDescApp
    (f : ∀ n, ((D n).complexFunctor.obj 𝓕).homology q ⟶ P)
    (hf : ∀ n, HomologicalComplex.homologyMap ((T n).hom.app 𝓕) q ≫ f (n + 1) = f n) (n : ℕ) :
    ((directSystem D T).toDirectLimitFunctor.{0, 0, 0, uM} q n).app 𝓕 ≫
      directSystemLimitDescApp f hf = f n :=
  ContinuationSystem.toDirectLimitFunctor_app_descApp.{0, 0, 0, uM} (S := directSystem D T) f _ n

end App

variable {G : DGLocalSystem.{uM} Y y₀ k ⥤ ModuleCat.{uM} k}

/-- **The universal property of the direct limit of a direct system**: natural maps out of the DG
Morse homologies of the regions, compatible with the direct maps of the direct map data, induce a
natural map out of the direct limit. -/
def directSystemLimitDesc
    (f : ∀ n, (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶ G)
    (hf : ∀ n,
      Functor.whiskerRight (T n).hom (HomologicalComplex.homologyFunctor _ _ q) ≫ f (n + 1) = f n) :
    (directSystem D T).directLimitFunctor.{0, 0, 0, uM} q ⟶ G :=
  ContinuationSystem.directLimitFunctorDesc.{0, 0, 0, uM} (S := directSystem D T) f fun _ _ hnm ↦
    NatTrans.ext <| funext fun 𝓕 ↦
      homologyMap_continuationNatTrans_app_comp (T := T) (f := fun n ↦ (f n).app 𝓕)
        (fun n ↦ NatTrans.congr_app (hf n) 𝓕) hnm

/-- The natural map induced by compatible natural maps restricts to each of them. -/
@[reassoc (attr := simp)]
theorem toDirectLimitFunctor_directSystemLimitDesc
    (f : ∀ n, (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶ G)
    (hf : ∀ n,
      Functor.whiskerRight (T n).hom (HomologicalComplex.homologyFunctor _ _ q) ≫ f (n + 1) = f n)
    (n : ℕ) :
    (directSystem D T).toDirectLimitFunctor.{0, 0, 0, uM} q n ≫ directSystemLimitDesc T q f hf =
      f n :=
  ContinuationSystem.toDirectLimitFunctor_desc.{0, 0, 0, uM} (S := directSystem D T) f _ n

end TauCeti.DGMorseRegionDatum
