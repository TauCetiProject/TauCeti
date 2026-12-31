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
the DG local system on `Y`. This file constructs the natural maps from the DG Morse homologies of
the regions to this direct limit, and proves its universal property for natural maps.

Over an arbitrary commutative ring, the direct limit of the DG Morse homologies of a sequence of
regions is defined from cell chains of the data instead of direct map data, in
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit`. The two direct
limits are compared there (`TauCeti.DGMorseRegionDatum.CellChains.directSystemLimitIso`).

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum`:

* `toDirectSystemLimit`: the map from the DG Morse homology of a region to the direct limit of the
  direct system of a sequence of direct map data.
* `directSystemLimitDesc`: the natural map out of this direct limit induced by compatible natural
  maps out of the DG Morse homologies of the regions.

## Main results

In the same namespace:

* `whiskerRight_hom_comp_toDirectSystemLimit`: the maps from the regions are compatible with the
  direct maps.
* `toDirectSystemLimit_desc`, `directSystemLimit_hom_ext`: the universal property of the direct
  limit.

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

/-- **The map from a region to the direct limit of a direct system**: over a ring whose only unit is
`1`, the natural map from the DG Morse homology of the region `W n` to the direct limit of the
direct system `TauCeti.DGMorseRegionDatum.directSystem` of the direct map data `T`. -/
def toDirectSystemLimit (n : ℕ) :
    (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶
      (directSystem D T).directLimitFunctor.{0, 0, 0, uM} q where
  app 𝓕 := colimit.ι ((directSystem D T).homologyFunctor 𝓕.isDGRightModule q) n
  naturality 𝓕 𝓖 f := by
    have H := (directSystem D T).ι_directLimitFunctor_map q f n
    rw [ContinuationSystem.homologyFunctorMap_app] at H
    -- `H` is the naturality square, with the DG Morse complexes of `D n` written as the twisted
    -- complexes of the cocycle `(directSystem D T).m n`; both agree by definition.
    exact H.symm

/-- The map from a region to the direct limit of a direct system at a DG local system is the
inclusion into the colimit. -/
theorem toDirectSystemLimit_app (n : ℕ)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (toDirectSystemLimit T q n).app 𝓕 =
      colimit.ι ((directSystem D T).homologyFunctor 𝓕.isDGRightModule q) n :=
  (rfl)

/-- The maps to the direct limit of a direct system are compatible with the direct maps of the
direct map data. -/
@[reassoc (attr := simp)]
theorem whiskerRight_hom_comp_toDirectSystemLimit (n : ℕ) :
    Functor.whiskerRight (T n).hom.{uM} (HomologicalComplex.homologyFunctor _ _ q) ≫
      toDirectSystemLimit T q (n + 1) = toDirectSystemLimit T q n :=
  NatTrans.ext <| funext fun 𝓕 ↦ by
    rw [NatTrans.comp_app, Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map,
      ← directSystem_homologyFunctor_map_le_succ]
    exact colimit.w ((directSystem D T).homologyFunctor 𝓕.isDGRightModule q) (homOfLE n.le_succ)

variable {G : DGLocalSystem.{uM} Y y₀ k ⥤ ModuleCat.{uM} k}

/-- **The universal property of the direct limit of a direct system**: natural maps out of the DG
Morse homologies of the regions, compatible with the direct maps of the direct map data, induce a
natural map out of the direct limit. -/
def directSystemLimitDesc
    (f : ∀ n, (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶ G)
    (hf : ∀ n,
      Functor.whiskerRight (T n).hom (HomologicalComplex.homologyFunctor _ _ q) ≫ f (n + 1) = f n) :
    (directSystem D T).directLimitFunctor.{0, 0, 0, uM} q ⟶ G where
  app 𝓕 := colimit.desc ((directSystem D T).homologyFunctor 𝓕.isDGRightModule q)
    { pt := G.obj 𝓕
      ι := NatTrans.ofSequence (fun n ↦ (f n).app 𝓕) fun n ↦ by
        rw [directSystem_homologyFunctor_map_le_succ]
        -- `hf n` at `𝓕` is the naturality square at `n`, with the objects of the direct system
        -- written as the DG Morse homologies of the regions, which they are by definition.
        exact (NatTrans.congr_app (hf n) 𝓕).trans (Category.comp_id _).symm }
  naturality 𝓕 𝓖 u := colimit.hom_ext fun n ↦ by
    have H := (toDirectSystemLimit T q n).naturality u
    rw [toDirectSystemLimit_app, toDirectSystemLimit_app] at H
    -- The maps from the regions are natural, and the components at `n` of the cocones are the maps
    -- `(f n).app`. The goal writes the sources of the maps from the regions as the objects of
    -- `(directSystem D T).coefficientHomologyFunctor q`, which they are by definition, so the
    -- steps are composed as terms rather than rewritten.
    refine (Category.assoc _ _ _).symm.trans ((eq_whisker H.symm _).trans ?_)
    refine (Category.assoc _ _ _).trans ((whisker_eq _ (colimit.ι_desc
      (F := (directSystem D T).homologyFunctor 𝓖.isDGRightModule q) _ n)).trans ?_)
    refine ((f n).naturality u).trans ?_
    exact Eq.symm (colimit.ι_desc_assoc
      (F := (directSystem D T).homologyFunctor 𝓕.isDGRightModule q) _ n _)

/-- The natural map induced by compatible natural maps restricts to each of them. -/
@[reassoc (attr := simp)]
theorem toDirectSystemLimit_desc
    (f : ∀ n, (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶ G)
    (hf : ∀ n,
      Functor.whiskerRight (T n).hom (HomologicalComplex.homologyFunctor _ _ q) ≫ f (n + 1) = f n)
    (n : ℕ) : toDirectSystemLimit T q n ≫ directSystemLimitDesc T q f hf = f n :=
  -- The component at `n` of the cocone is `(f n).app 𝓕`, by `NatTrans.ofSequence_app`.
  NatTrans.ext <| funext fun 𝓕 ↦
    colimit.ι_desc (F := (directSystem D T).homologyFunctor 𝓕.isDGRightModule q) _ n

/-- Natural maps out of the direct limit of a direct system are determined by the regions. -/
theorem directSystemLimit_hom_ext
    {f f' : (directSystem D T).directLimitFunctor.{0, 0, 0, uM} q ⟶ G}
    (H : ∀ n, toDirectSystemLimit T q n ≫ f = toDirectSystemLimit T q n ≫ f') : f = f' :=
  NatTrans.ext <| funext fun 𝓕 ↦ colimit.hom_ext fun n ↦ NatTrans.congr_app (H n) 𝓕

end TauCeti.DGMorseRegionDatum
