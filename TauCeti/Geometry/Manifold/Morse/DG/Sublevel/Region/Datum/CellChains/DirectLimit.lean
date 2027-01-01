/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap.DirectLimit
public import TauCeti.Topology.PathSpace.Moore.OverMap.Iterate
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.CategoryTheory.Filtered.Interleaving

/-!
# Direct limits of the DG Morse homology of regions over every commutative ring

Let `W₀, W₁, …` be regions of closed manifolds with maps `φₙ : Wₙ → Y` to a based space, and let
`jₙ : Wₙ → Wₙ₊₁` be maps over `Y` up to Moore paths (`TauCeti.MooreOverMap`). Choose a DG Morse
datum `Dₙ` of every `φₙ` over a commutative ring `k`, for which `Wₙ` is a union of path components
of a strict sublevel, and cell chains `Γₙ` of `Dₙ`. The direct maps in homology
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap`) of the maps `jₙ` make the DG Morse
homologies of the regions a sequence of functors of the DG local system on `Y`. This file defines
its direct limit, `TauCeti.DGMorseRegionDatum.CellChains.directLimitHomology`, and proves:

* its universal property, for natural maps and for maps at a single DG local system, and the
  description of its elements: every class comes from a region of the sequence, and a class of a
  region vanishes in the direct limit exactly when it vanishes at a later region;
* its invariance under quasi-isomorphisms of DG local systems;
* its functoriality for maps `iₙ : Wₙ → W'ₙ` over `Y` between two sequences, which commute with the
  maps `jₙ` and `j'ₙ` up to homotopy over `Y`, and its invariance under homotopies over `Y` of the
  maps `iₙ`;
* a criterion for the maps `iₙ` to induce an isomorphism, when they are not homotopy equivalences:
  the two sequences have the same direct limit if they are interleaved over `Y`, that is, if every
  `W'ₙ` maps back to a later region `Wₙ₊ₘ`, inversely to the maps `iₙ` up to homotopy and up to the
  maps of the sequences;
* its independence of the data `Dₙ` and of the cell chains `Γₙ`, for a fixed sequence of regions and
  maps over `Y`: this is the case where the maps `iₙ` are identities.

No data relating consecutive regions are chosen besides the maps `jₙ`. This is in contrast to
`TauCeti.DGMorseRegionDatum.directSystem`, the continuation system of a sequence of direct map data,
which count continuation trajectories and need a ring whose only unit is `1`. Over such a ring, the
direct limit of the continuation system of direct map data along maps `gₙ : Wₙ → Wₙ₊₁` and
homotopies over `Y` is the direct limit of this file for the maps `jₙ` they define, for all cell
chains (`TauCeti.DGMorseRegionDatum.CellChains.directSystemLimitIso`). The maps from the regions to
the direct limit of the continuation system, and its universal property, are in
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap.DirectLimit`.

For the coefficients in the DG local system of a map `p : Z → Y`, the direct limit is compared with
the homology of `Z` in
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit.Fibration`.

The main example is the free loop space of a closed Riemannian manifold, with the regions of closed
broken geodesics of bounded energy, in
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem`.

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `directHomologySequence`: the sequence of DG Morse homologies, along the direct maps.
* `directLimitHomology`: its direct limit, as a functor of the DG local system.
* `toDirectLimitHomology`: the map to it from the DG Morse homology of a region.
* `directLimitHomologyDesc`, `directLimitHomologyDescApp`: the maps out of it induced by compatible
  maps out of the DG Morse homologies of the regions, naturally in the DG local system and at one DG
  local system.
* `directLimitHomologyCocone`, `isColimitDirectLimitHomologyCocone`: the direct limit at one DG
  local system, as a colimit cocone.
* `directLimitHomologyMap`: the map induced by maps over `Y` between the regions of two sequences.
* `directLimitHomologyIso`: the isomorphism between the direct limits for two choices of data.
* `directSystemLimitIso`: over a ring whose only unit is `1`, the isomorphism with the direct limit
  of the continuation system of a sequence of direct map data.

## Main results

In the same namespace:

* `directLimitHomology_hom_ext`, `directLimitHomology_obj_hom_ext`: maps out of the direct limit are
  determined by the regions.
* `exists_toDirectLimitHomology_app_eq`, `toDirectLimitHomology_app_eq_zero_iff`: the elements of
  the direct limit.
* `isIso_directLimitHomology_map`: invariance under quasi-isomorphisms of DG local systems.
* `directLimitHomologyMap_id`, `directLimitHomologyMap_comp`: functoriality.
* `directLimitHomologyMap_eq_of_homotopic`: homotopic maps over `Y` induce the same map.
* `isIso_directLimitHomologyMap_of_interleaving`: interleaved sequences have the same direct limit.
* `directLimitHomologyIso_hom`, `directLimitHomologyIso_inv`: the isomorphisms for different choices
  of data are maps induced by the identities.
* `directLimitHomologyIso_refl`, `directLimitHomologyIso_symm`, `directLimitHomologyIso_trans`:
  compatibility of the isomorphisms for different choices of data.
* `toDirectLimitFunctor_comp_directSystemLimitIso_hom`,
  `toDirectLimitHomology_comp_directSystemLimitIso_inv`: the comparison with the continuation system
  of direct map data is compatible with the maps from the regions.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum.CellChains

universe uM

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y} {k : Type} [CommRing k]
  {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] {N : ℕ → Type} [∀ n, TopologicalSpace (N n)]
  [∀ n, ChartedSpace (E n) (N n)] [∀ n, IsManifold 𝓘(ℝ, E n) ∞ (N n)] [∀ n, CompactSpace (N n)]
  [∀ n, T2Space (N n)] {W : ∀ n, Set (N n)} [∀ n, DecidablePred (· ∈ W n)]
  {φ : ∀ n, C(W n, Y)} {D : ∀ n, DGMorseRegionDatum (E n) (φ n) y₀ k}

/-! ### The direct limit -/

section DirectLimit

variable (Γ : ∀ n, (D n).CellChains) (h : ∀ n, (D n).IsSublevelRegion)
  (j : ∀ n, MooreOverMap (φ n) (φ (n + 1))) (q : ℤ)

/-- **The sequence of the DG Morse homologies of a sequence of regions**, in cohomological degree
`q`, along the direct maps in homology of the maps `j n` over `Y`, as functors of the DG local
system. It is exposed so that these direct maps typecheck as maps between its objects. -/
@[expose] def directHomologySequence : ℕ ⥤ DGLocalSystem.{uM} Y y₀ k ⥤ ModuleCat.{uM} k :=
  Functor.ofSequence
    (X := fun n ↦ (D n).complexFunctor ⋙ HomologicalComplex.homologyFunctor _ _ q)
    fun n ↦ (Γ n).directHomologyMap (Γ (n + 1)) (h (n + 1)) (j n) q

@[simp]
theorem directHomologySequence_obj (n : ℕ) :
    (directHomologySequence.{uM} Γ h j q).obj n =
      (D n).complexFunctor ⋙ HomologicalComplex.homologyFunctor _ _ q :=
  (rfl)

@[simp]
theorem directHomologySequence_map_succ (n : ℕ) :
    (directHomologySequence.{uM} Γ h j q).map (homOfLE n.le_succ) =
      (Γ n).directHomologyMap (Γ (n + 1)) (h (n + 1)) (j n) q :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- The maps of the sequence of DG Morse homologies between arbitrary regions are the direct maps in
homology of the iterates of the maps `j n`. -/
theorem directHomologySequence_map_homOfLE_add (n m : ℕ) :
    (directHomologySequence.{uM} Γ h j q).map (homOfLE (n.le_add_right m)) =
      (Γ n).directHomologyMap (Γ (n + m)) (h (n + m)) (.iterate j n m) q := by
  induction m with
  | zero =>
    rw [MooreOverMap.iterate_zero]
    -- Here `n + 0` is `n` by definition, and `homOfLE _ : n ⟶ n` is the identity since morphisms of
    -- `ℕ` are unique, so the left-hand side is the map of the sequence at `𝟙 n`.
    exact ((directHomologySequence.{uM} Γ h j q).map_id n).trans
      (directHomologyMap_id (Γ n) (h n) q).symm
  | succ m ih =>
    rw [MooreOverMap.iterate_succ]
    -- The maps of the sequence compose, and so do the direct maps. The objects of the sequence are
    -- written as in `directHomologySequence_obj`, so the steps are matched by unification.
    have hcomp := directHomologyMap_comp.{uM} (Γ₀ := Γ n) (Γ₁ := Γ (n + m)) (Γ₂ := Γ (n + m + 1))
      (h (n + m)) (h (n + m + 1)) (.iterate j n m) (j (n + m)) q
    rw [← ih, ← directHomologySequence_map_succ Γ h j q (n + m)] at hcomp
    exact ((directHomologySequence.{uM} Γ h j q).map_comp (homOfLE (n.le_add_right m))
      (homOfLE (n + m).le_succ)).trans hcomp

/-- **The direct limit of the DG Morse homologies of a sequence of regions**, in cohomological
degree `q`, along the direct maps in homology, as a functor of the DG local system. -/
def directLimitHomology : DGLocalSystem.{uM} Y y₀ k ⥤ ModuleCat.{uM} k :=
  colimit (directHomologySequence.{uM} Γ h j q)

/-- **The map from a region to the direct limit**: the natural map from the DG Morse homology of the
region `W n` to the direct limit. -/
def toDirectLimitHomology (n : ℕ) :
    (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶
      directLimitHomology Γ h j q :=
  colimit.ι (directHomologySequence.{uM} Γ h j q) n

/-- The maps to the direct limit are compatible with the maps of the sequence. -/
@[reassoc]
theorem directHomologySequence_map_comp_toDirectLimitHomology {n m : ℕ} (hnm : n ≤ m) :
    (directHomologySequence.{uM} Γ h j q).map (homOfLE hnm) ≫ toDirectLimitHomology Γ h j q m =
      toDirectLimitHomology Γ h j q n :=
  colimit.w (directHomologySequence.{uM} Γ h j q) (homOfLE hnm)

/-- The maps to the direct limit are compatible with the direct maps. -/
@[reassoc (attr := simp)]
theorem directHomologyMap_comp_toDirectLimitHomology (n : ℕ) :
    (Γ n).directHomologyMap.{uM} (Γ (n + 1)) (h (n + 1)) (j n) q ≫
        toDirectLimitHomology Γ h j q (n + 1) = toDirectLimitHomology Γ h j q n := by
  rw [← directHomologySequence_map_succ Γ h j q n]
  exact directHomologySequence_map_comp_toDirectLimitHomology Γ h j q n.le_succ

end DirectLimit

/-! ### The universal property and the elements of the direct limit -/

section UniversalProperty

variable {Γ : ∀ n, (D n).CellChains} {h : ∀ n, (D n).IsSublevelRegion}
  {j : ∀ n, MooreOverMap (φ n) (φ (n + 1))} {q : ℤ}

section Natural

variable {G : DGLocalSystem.{uM} Y y₀ k ⥤ ModuleCat.{uM} k}

/-- **The universal property of the direct limit**: natural maps out of the DG Morse homologies of
the regions, compatible with the direct maps, induce a natural map out of the direct limit. -/
def directLimitHomologyDesc
    (f : ∀ n, (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶ G)
    (hf : ∀ n, (Γ n).directHomologyMap (Γ (n + 1)) (h (n + 1)) (j n) q ≫ f (n + 1) = f n) :
    directLimitHomology Γ h j q ⟶ G :=
  colimit.desc (directHomologySequence.{uM} Γ h j q)
    { pt := G
      ι := NatTrans.ofSequence f fun n ↦ by
        rw [directHomologySequence_map_succ]
        -- `hf n` is the naturality square at `n`, with the objects of the sequence written as in
        -- `directHomologySequence_obj`; `rw` cannot use it up to this unfolding.
        exact (hf n).trans (Category.comp_id _).symm }

/-- The natural map induced by compatible natural maps restricts to each of them. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_desc
    (f : ∀ n, (D n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ q ⟶ G)
    (hf : ∀ n, (Γ n).directHomologyMap (Γ (n + 1)) (h (n + 1)) (j n) q ≫ f (n + 1) = f n) (n : ℕ) :
    toDirectLimitHomology Γ h j q n ≫ directLimitHomologyDesc f hf = f n := by
  rw [toDirectLimitHomology, directLimitHomologyDesc]
  -- The component at `n` of the cocone is `f n`, by `NatTrans.ofSequence_app`, with its source
  -- written as in `directHomologySequence_obj`.
  exact colimit.ι_desc _ n

/-- Natural maps out of the direct limit are determined by the regions. -/
theorem directLimitHomology_hom_ext {g g' : directLimitHomology Γ h j q ⟶ G}
    (H : ∀ n, toDirectLimitHomology Γ h j q n ≫ g = toDirectLimitHomology Γ h j q n ≫ g') :
    g = g' :=
  colimit.hom_ext H

end Natural

variable {𝓕 : DGLocalSystem.{uM} Y y₀ k} {P : ModuleCat.{uM} k}

/-- **The universal property of the direct limit at a DG local system** `𝓕`: maps out of the DG
Morse homologies of the regions with coefficients in `𝓕`, compatible with the direct maps, induce a
map out of the direct limit at `𝓕`. -/
def directLimitHomologyDescApp (f : ∀ n, ((D n).complexFunctor.obj 𝓕).homology q ⟶ P)
    (hf : ∀ n, ((Γ n).directHomologyMap (Γ (n + 1)) (h (n + 1)) (j n) q).app 𝓕 ≫ f (n + 1) = f n) :
    (directLimitHomology Γ h j q).obj 𝓕 ⟶ P :=
  (colimitObjIsoColimitCompEvaluation (directHomologySequence Γ h j q) 𝓕).hom ≫
    colimit.desc (directHomologySequence Γ h j q ⋙ (evaluation _ _).obj 𝓕)
      { pt := P
        ι := NatTrans.ofSequence f fun n ↦ by
          rw [Functor.comp_map, directHomologySequence_map_succ]
          -- `hf n` is the naturality square at `n`, with the objects of the sequence written as in
          -- `directHomologySequence_obj` and evaluated at `𝓕`.
          exact (hf n).trans (Category.comp_id _).symm }

/-- The map induced by compatible maps at a DG local system restricts to each of them. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_app_descApp (f : ∀ n, ((D n).complexFunctor.obj 𝓕).homology q ⟶ P)
    (hf : ∀ n, ((Γ n).directHomologyMap (Γ (n + 1)) (h (n + 1)) (j n) q).app 𝓕 ≫ f (n + 1) = f n)
    (n : ℕ) :
    (toDirectLimitHomology Γ h j q n).app 𝓕 ≫ directLimitHomologyDescApp f hf = f n := by
  rw [toDirectLimitHomology, directLimitHomologyDescApp]
  -- The component at `n` of the cocone is `f n`, by `NatTrans.ofSequence_app`, with its source
  -- written as in `directHomologySequence_obj` and evaluated at `𝓕`.
  exact (colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc _ n 𝓕 _).trans (colimit.ι_desc _ n)

/-- Maps out of the direct limit at a DG local system are determined by the regions. -/
theorem directLimitHomology_obj_hom_ext {g g' : (directLimitHomology Γ h j q).obj 𝓕 ⟶ P}
    (H : ∀ n, (toDirectLimitHomology Γ h j q n).app 𝓕 ≫ g =
      (toDirectLimitHomology Γ h j q n).app 𝓕 ≫ g') : g = g' :=
  colimit_obj_ext H

variable (Γ h j q 𝓕) in
/-- The cocone of the maps from the regions to the direct limit at a DG local system `𝓕`. It is
exposed so that its apex is the direct limit in the types of the maps out of it. -/
@[expose] def directLimitHomologyCocone :
    Cocone (directHomologySequence Γ h j q ⋙ (evaluation _ _).obj 𝓕) where
  pt := (directLimitHomology Γ h j q).obj 𝓕
  ι.app n := (toDirectLimitHomology Γ h j q n).app 𝓕
  -- The component at `𝓕` of `directHomologySequence_map_comp_toDirectLimitHomology`, as `f` is
  -- `homOfLE f.le`.
  ι.naturality _ _ f :=
    (NatTrans.congr_app (directHomologySequence_map_comp_toDirectLimitHomology Γ h j q f.le)
      𝓕).trans (Category.comp_id _).symm

@[simp]
theorem directLimitHomologyCocone_ι_app (n : ℕ) :
    (directLimitHomologyCocone Γ h j q 𝓕).ι.app n = (toDirectLimitHomology Γ h j q n).app 𝓕 :=
  (rfl)

variable (Γ h j q 𝓕) in
/-- **The direct limit at a DG local system** `𝓕` is the colimit of the DG Morse homologies of the
regions with coefficients in `𝓕`. -/
def isColimitDirectLimitHomologyCocone : IsColimit (directLimitHomologyCocone Γ h j q 𝓕) :=
  -- Within this module, `directLimitHomology` and `toDirectLimitHomology` unfold to the colimit
  -- and its maps, so the cocone is the image of the colimit cocone under evaluation at `𝓕`.
  isColimitOfPreserves ((evaluation _ _).obj 𝓕)
    (colimit.isColimit (directHomologySequence.{uM} Γ h j q))

/-- **Every class of the direct limit comes from a region of the sequence.** -/
theorem exists_toDirectLimitHomology_app_eq (x : (directLimitHomology Γ h j q).obj 𝓕) :
    ∃ n y, (toDirectLimitHomology Γ h j q n).app 𝓕 y = x :=
  (isColimitDirectLimitHomologyCocone Γ h j q 𝓕).exists_ι_apply_eq_of_cocone_objs
    IsFilteredOrEmpty.cocone_objs x

/-- **A class of a region vanishes in the direct limit** exactly when it vanishes at a later region,
under the map of the sequence. -/
theorem toDirectLimitHomology_app_eq_zero_iff {n : ℕ}
    (y : ((D n).complexFunctor.obj 𝓕).homology q) :
    (toDirectLimitHomology Γ h j q n).app 𝓕 y = 0 ↔ ∃ m, ∃ hnm : n ≤ m,
      ((directHomologySequence Γ h j q).map (homOfLE hnm)).app 𝓕 y = 0 :=
  (isColimitDirectLimitHomologyCocone Γ h j q 𝓕).ι_apply_eq_zero_iff_of_isDirectedOrder y

/-- **Invariance under quasi-isomorphisms**: a quasi-isomorphism of DG local systems on `Y` induces
an isomorphism of the direct limits. -/
theorem isIso_directLimitHomology_map {𝓖 : DGLocalSystem.{uM} Y y₀ k} {f : 𝓕 ⟶ 𝓖}
    (hf : DGRightModuleCat.IsQuasiIso f) : IsIso ((directLimitHomology Γ h j q).map f) := by
  let F := directHomologySequence.{uM} Γ h j q
  let α := Functor.whiskerLeft F ((evaluation _ _).map f)
  have (n : ℕ) : IsIso (α.app n) := by
    have := (D n).quasiIso_complexFunctor_map hf
    -- By `directHomologySequence_obj`, the component at `n` is the map induced by `f` in the
    -- homology of the DG Morse complexes of `D n`.
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap ((D n).complexFunctor.map f) q))
  have := NatIso.isIso_of_isIso_app α
  have : IsIso (colimMap α) := inferInstanceAs (IsIso (colim.map α))
  rw [directLimitHomology, ← isIso_comp_right_iff _ (colimitObjIsoColimitCompEvaluation F 𝓖).hom,
    colimit_map_colimitObjIsoColimitCompEvaluation_hom]
  infer_instance

end UniversalProperty

/-! ### Functoriality -/

section Map

variable {E' : ℕ → Type*} [∀ n, NormedAddCommGroup (E' n)] [∀ n, NormedSpace ℝ (E' n)]
  [∀ n, FiniteDimensional ℝ (E' n)] {N' : ℕ → Type} [∀ n, TopologicalSpace (N' n)]
  [∀ n, ChartedSpace (E' n) (N' n)] [∀ n, IsManifold 𝓘(ℝ, E' n) ∞ (N' n)]
  [∀ n, CompactSpace (N' n)] [∀ n, T2Space (N' n)] {W' : ∀ n, Set (N' n)}
  [∀ n, DecidablePred (· ∈ W' n)] {φ' : ∀ n, C(W' n, Y)}
  {D' : ∀ n, DGMorseRegionDatum (E' n) (φ' n) y₀ k}
  {E'' : ℕ → Type*} [∀ n, NormedAddCommGroup (E'' n)] [∀ n, NormedSpace ℝ (E'' n)]
  [∀ n, FiniteDimensional ℝ (E'' n)] {N'' : ℕ → Type} [∀ n, TopologicalSpace (N'' n)]
  [∀ n, ChartedSpace (E'' n) (N'' n)] [∀ n, IsManifold 𝓘(ℝ, E'' n) ∞ (N'' n)]
  [∀ n, CompactSpace (N'' n)] [∀ n, T2Space (N'' n)] {W'' : ∀ n, Set (N'' n)}
  [∀ n, DecidablePred (· ∈ W'' n)] {φ'' : ∀ n, C(W'' n, Y)}
  {D'' : ∀ n, DGMorseRegionDatum (E'' n) (φ'' n) y₀ k}
  (Γ : ∀ n, (D n).CellChains) (Γ' : ∀ n, (D' n).CellChains) (Γ'' : ∀ n, (D'' n).CellChains)
  (h : ∀ n, (D n).IsSublevelRegion) (h' : ∀ n, (D' n).IsSublevelRegion)
  (h'' : ∀ n, (D'' n).IsSublevelRegion)
  {j : ∀ n, MooreOverMap (φ n) (φ (n + 1))} {j' : ∀ n, MooreOverMap (φ' n) (φ' (n + 1))}
  {j'' : ∀ n, MooreOverMap (φ'' n) (φ'' (n + 1))}

/-- **The map of direct limits induced by maps between the regions of two sequences**: maps `i n`
over `Y` which commute with the maps `j n` and `j' n` up to homotopy over `Y` induce a map of the
direct limits of the DG Morse homologies, natural in the DG local system. On the regions it is the
direct map of `i n` (`toDirectLimitHomology_comp_map`). -/
def directLimitHomologyMap (i : ∀ n, MooreOverMap (φ n) (φ' n))
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n))) (q : ℤ) :
    directLimitHomology.{uM} Γ h j q ⟶ directLimitHomology Γ' h' j' q :=
  directLimitHomologyDesc
    (fun n ↦ (Γ n).directHomologyMap (Γ' n) (h' n) (i n) q ≫ toDirectLimitHomology Γ' h' j' q n)
    fun n ↦ by
      rw [directHomologyMap_comp_assoc, directHomologyMap_eq_of_homotopic _ (hi n),
        ← directHomologyMap_comp_assoc (h' n), directHomologyMap_comp_toDirectLimitHomology]

/-- On the regions, the map of direct limits is the direct map in homology. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_comp_map (i : ∀ n, MooreOverMap (φ n) (φ' n))
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n))) (q : ℤ) (n : ℕ) :
    toDirectLimitHomology.{uM} Γ h j q n ≫ directLimitHomologyMap Γ Γ' h h' i hi q =
      (Γ n).directHomologyMap (Γ' n) (h' n) (i n) q ≫ toDirectLimitHomology Γ' h' j' q n := by
  rw [directLimitHomologyMap, toDirectLimitHomology_desc]

/-- The identities of the regions induce the identity of the direct limit. -/
@[simp]
theorem directLimitHomologyMap_id (q : ℤ) :
    directLimitHomologyMap.{uM} (j := j) (j' := j) Γ Γ h h (fun n ↦ .id (φ n))
      (fun n ↦ by rw [MooreOverMap.id_comp, MooreOverMap.comp_id]) q = 𝟙 _ :=
  directLimitHomology_hom_ext fun n ↦ by
    rw [toDirectLimitHomology_comp_map, directHomologyMap_id, Category.id_comp, Category.comp_id]

/-- **Functoriality of the direct limit**: composites over `Y` induce the composites of the maps of
direct limits. -/
@[reassoc]
theorem directLimitHomologyMap_comp (i : ∀ n, MooreOverMap (φ n) (φ' n))
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n)))
    (i' : ∀ n, MooreOverMap (φ' n) (φ'' n))
    (hi' : ∀ n, ((i' (n + 1)).comp (j' n)).Homotopic ((j'' n).comp (i' n))) (q : ℤ) :
    directLimitHomologyMap.{uM} Γ Γ' h h' i hi q ≫ directLimitHomologyMap Γ' Γ'' h' h'' i' hi' q =
      directLimitHomologyMap Γ Γ'' h h'' (fun n ↦ (i' n).comp (i n))
        (fun n ↦ by
          have H := ((hi n).comp_right (i' (n + 1))).trans
            (by simpa only [MooreOverMap.comp_assoc] using (hi' n).comp_left (i n))
          simpa only [MooreOverMap.comp_assoc] using H) q :=
  directLimitHomology_hom_ext fun n ↦ by
    rw [toDirectLimitHomology_comp_map_assoc, toDirectLimitHomology_comp_map,
      directHomologyMap_comp_assoc, toDirectLimitHomology_comp_map]

/-- **Homotopy invariance**: families of maps over `Y` which are homotopic over `Y` at every region
induce the same map of direct limits. -/
theorem directLimitHomologyMap_eq_of_homotopic {i i' : ∀ n, MooreOverMap (φ n) (φ' n)}
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n)))
    (hi' : ∀ n, ((i' (n + 1)).comp (j n)).Homotopic ((j' n).comp (i' n)))
    (H : ∀ n, (i n).Homotopic (i' n)) (q : ℤ) :
    directLimitHomologyMap.{uM} Γ Γ' h h' i hi q = directLimitHomologyMap Γ Γ' h h' i' hi' q :=
  directLimitHomology_hom_ext fun n ↦ by
    rw [toDirectLimitHomology_comp_map, toDirectLimitHomology_comp_map,
      directHomologyMap_eq_of_homotopic _ (H n)]

/-- **Interleaved sequences of regions have the same direct limit.** Let `i n : W n → W' n` be maps
over `Y` between the regions of two sequences, which commute with the maps of the sequences up to
homotopy. Suppose that for every `n` there is a map `s` over `Y` from `W' n` back to a later region
`W (n + m)`, such that both composites of `s` with the maps `i` are homotopic over `Y` to the
iterates of the maps of the sequences. Then the maps `i n` induce an isomorphism of the direct
limits. The maps `s` for different `n` need not be compatible. -/
theorem isIso_directLimitHomologyMap_of_interleaving (i : ∀ n, MooreOverMap (φ n) (φ' n))
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n)))
    (H : ∀ n, ∃ m, ∃ s : MooreOverMap (φ' n) (φ (n + m)),
      (s.comp (i n)).Homotopic (.iterate j n m) ∧
        ((i (n + m)).comp s).Homotopic (.iterate j' n m)) (q : ℤ) :
    IsIso (directLimitHomologyMap.{uM} Γ Γ' h h' i hi q) := by
  -- The direct maps of the `i n` form a morphism of sequences. Its source and target at `n` are
  -- written as in `directHomologySequence_obj`.
  let α : directHomologySequence.{uM} Γ h j q ⟶ directHomologySequence Γ' h' j' q :=
    NatTrans.ofSequence (fun n ↦ (Γ n).directHomologyMap (Γ' n) (h' n) (i n) q) fun n ↦ by
      rw [directHomologySequence_map_succ, directHomologySequence_map_succ]
      exact (directHomologyMap_comp (h (n + 1)) (h' (n + 1)) (j n) (i (n + 1)) q).trans
        ((directHomologyMap_eq_of_homotopic _ (hi n) q).trans
          (directHomologyMap_comp (h' n) (h' (n + 1)) (i n) (j' n) q).symm)
  -- The component of `α` at `n` is the direct map of `i n`.
  have hα (n : ℕ) : α.app n = (Γ n).directHomologyMap (Γ' n) (h' n) (i n) q :=
    NatTrans.ofSequence_app ..
  -- By definition, `toDirectLimitHomology` at `n` is the map `colimit.ι` of the sequence.
  refine (colimit.isColimit (directHomologySequence.{uM} Γ h j q)).isIso_of_interleaving
    (colimit.isColimit (directHomologySequence.{uM} Γ' h' j' q)) α _
    (fun n ↦ by rw [hα]; exact toDirectLimitHomology_comp_map Γ Γ' h h' i hi q n) fun n ↦ ?_
  obtain ⟨m, s, hs, hs'⟩ := H n
  refine ⟨n + m, homOfLE (n.le_add_right m),
    (Γ' n).directHomologyMap (Γ (n + m)) (h (n + m)) s q, ?_, ?_⟩
  · rw [directHomologySequence_map_homOfLE_add, hα]
    exact (directHomologyMap_comp (h' n) (h (n + m)) (i n) s q).trans
      (directHomologyMap_eq_of_homotopic _ hs q)
  · rw [directHomologySequence_map_homOfLE_add, hα]
    exact (directHomologyMap_comp (h (n + m)) (h' (n + m)) s (i (n + m)) q).trans
      (directHomologyMap_eq_of_homotopic _ hs' q)

end Map

/-! ### Independence of the data -/

section Independence

variable {D' D'' : ∀ n, DGMorseRegionDatum (E n) (φ n) y₀ k}
  (Γ : ∀ n, (D n).CellChains) (Γ' : ∀ n, (D' n).CellChains) (Γ'' : ∀ n, (D'' n).CellChains)
  (h : ∀ n, (D n).IsSublevelRegion) (h' : ∀ n, (D' n).IsSublevelRegion)
  (h'' : ∀ n, (D'' n).IsSublevelRegion) (j : ∀ n, MooreOverMap (φ n) (φ (n + 1))) (q : ℤ)

/-- **The direct limit does not depend on the DG Morse data and the cell chains**: the isomorphism,
natural in the DG local system, between the direct limits for two choices of data on the same
sequence of regions and maps over `Y`. On the regions it is the direct map of the identity
(`toDirectLimitHomology_comp_iso_hom`). -/
def directLimitHomologyIso :
    directLimitHomology.{uM} Γ h j q ≅ directLimitHomology Γ' h' j q where
  hom := directLimitHomologyMap Γ Γ' h h' (fun n ↦ .id (φ n))
    (fun n ↦ by rw [MooreOverMap.id_comp, MooreOverMap.comp_id]) q
  inv := directLimitHomologyMap Γ' Γ h' h (fun n ↦ .id (φ n))
    (fun n ↦ by rw [MooreOverMap.id_comp, MooreOverMap.comp_id]) q
  hom_inv_id := by simp [directLimitHomologyMap_comp]
  inv_hom_id := by simp [directLimitHomologyMap_comp]

/-- The isomorphism between the direct limits for two choices of data is the map of direct limits
induced by the identities of the regions. It is not a simp lemma, so that it does not rewrite the
left-hand side of `toDirectLimitHomology_comp_iso_hom`. -/
theorem directLimitHomologyIso_hom :
    (directLimitHomologyIso.{uM} Γ Γ' h h' j q).hom =
      directLimitHomologyMap Γ Γ' h h' (fun n ↦ .id (φ n))
        (fun n ↦ by rw [MooreOverMap.id_comp, MooreOverMap.comp_id]) q :=
  (rfl)

/-- The inverse of the isomorphism between the direct limits for two choices of data is the map of
direct limits induced by the identities of the regions. It is not a simp lemma, so that it does not
rewrite the left-hand side of `toDirectLimitHomology_comp_iso_inv`. -/
theorem directLimitHomologyIso_inv :
    (directLimitHomologyIso.{uM} Γ Γ' h h' j q).inv =
      directLimitHomologyMap Γ' Γ h' h (fun n ↦ .id (φ n))
        (fun n ↦ by rw [MooreOverMap.id_comp, MooreOverMap.comp_id]) q :=
  (rfl)

/-- On the regions, the isomorphism between the direct limits for two choices of data is the direct
map of the identity. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_comp_iso_hom (n : ℕ) :
    toDirectLimitHomology.{uM} Γ h j q n ≫ (directLimitHomologyIso Γ Γ' h h' j q).hom =
      (Γ n).directHomologyMap (Γ' n) (h' n) (.id (φ n)) q ≫ toDirectLimitHomology Γ' h' j q n := by
  rw [directLimitHomologyIso, toDirectLimitHomology_comp_map]

/-- The inverse of the isomorphism between the direct limits for two choices of data is the
isomorphism for the choices exchanged. -/
@[simp]
theorem directLimitHomologyIso_symm :
    (directLimitHomologyIso.{uM} Γ Γ' h h' j q).symm = directLimitHomologyIso Γ' Γ h' h j q :=
  (rfl)

/-- On the regions, the inverse of the isomorphism between the direct limits for two choices of data
is the direct map of the identity. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_comp_iso_inv (n : ℕ) :
    toDirectLimitHomology.{uM} Γ' h' j q n ≫ (directLimitHomologyIso Γ Γ' h h' j q).inv =
      (Γ' n).directHomologyMap (Γ n) (h n) (.id (φ n)) q ≫ toDirectLimitHomology Γ h j q n := by
  rw [← Iso.symm_hom, directLimitHomologyIso_symm, toDirectLimitHomology_comp_iso_hom]

/-- The isomorphism between the direct limits for the same data is the identity. -/
@[simp]
theorem directLimitHomologyIso_refl :
    directLimitHomologyIso.{uM} Γ Γ h h j q = Iso.refl _ :=
  Iso.ext <| directLimitHomologyMap_id Γ h q

/-- The isomorphisms between the direct limits for three choices of data compose. -/
@[simp]
theorem directLimitHomologyIso_trans :
    directLimitHomologyIso.{uM} Γ Γ' h h' j q ≪≫ directLimitHomologyIso Γ' Γ'' h' h'' j q =
      directLimitHomologyIso Γ Γ'' h h'' j q :=
  Iso.ext <| directLimitHomology_hom_ext fun n ↦ by
    simp [directHomologyMap_comp_assoc]

end Independence

/-! ### Direct limits along direct map data -/

section DirectSystem

variable [Subsingleton kˣ] [∀ n, DecidableEq (criticalPoints 𝓘(ℝ, E n) (D n).morseFunction)]
  {g : ∀ n, C(N n, N (n + 1))} {hg : ∀ n, Set.MapsTo (g n) (W n) (W (n + 1))}
  {Hj : ∀ n, (φ n).Homotopy ((φ (n + 1)).comp ((g n).mapsToRestrict (hg n)))}
  (Γ : ∀ n, (D n).CellChains) (h : ∀ n, (D n).IsSublevelRegion)
  (T : ∀ n, (D n).DirectMapDatum (D (n + 1)) (Hj n)) (q : ℤ)

/-- **Direct limits along direct map data**: over a ring whose only unit is `1`, the direct limit
of the direct system of direct map data `T n` along maps `g n` and homotopies `Hj n` is the direct
limit of the DG Morse homologies along the direct maps in homology of the maps over `Y` given by
`g n` and `Hj n`, for all cell chains, naturally in the DG local system. The isomorphism is
compatible with the maps from the regions (`toDirectLimitFunctor_comp_directSystemLimitIso_hom`). -/
def directSystemLimitIso :
    (directSystem D T).directLimitFunctor.{0, 0, 0, uM} q ≅
      directLimitHomology Γ h (fun n ↦ .ofHomotopy _ (Hj n)) q where
  hom := directSystemLimitDesc T q (toDirectLimitHomology Γ h _ q) fun n ↦ by
    rw [(T n).whiskerRight_hom (Γ n) (Γ (n + 1)) (h (n + 1))]
    exact directHomologyMap_comp_toDirectLimitHomology Γ h _ q n
  -- The maps from the regions to the direct limit of the direct system have the DG Morse complexes
  -- of `D n` as sources only up to unfolding `directSystem`, so the steps below are matched by
  -- unification instead of `rw`.
  inv := directLimitHomologyDesc ((directSystem D T).toDirectLimitFunctor.{0, 0, 0, uM} q)
    fun n ↦ (eq_whisker ((T n).whiskerRight_hom (Γ n) (Γ (n + 1)) (h (n + 1)) q).symm _).trans
      (whiskerRight_hom_comp_toDirectLimitFunctor T q n)
  hom_inv_id := ContinuationSystem.directLimitFunctor_hom_ext fun n ↦
    (toDirectLimitFunctor_directSystemLimitDesc_assoc ..).trans <|
      (toDirectLimitHomology_desc ..).trans (Category.comp_id _).symm
  inv_hom_id := directLimitHomology_hom_ext fun n ↦
    (toDirectLimitHomology_desc_assoc ..).trans <|
      (toDirectLimitFunctor_directSystemLimitDesc ..).trans (Category.comp_id _).symm

/-- The comparison of the direct limits along direct map data is compatible with the maps from the
regions. -/
@[reassoc (attr := simp)]
theorem toDirectLimitFunctor_comp_directSystemLimitIso_hom (n : ℕ) :
    (directSystem D T).toDirectLimitFunctor.{0, 0, 0, uM} q n ≫
      (directSystemLimitIso.{uM} Γ h T q).hom = toDirectLimitHomology Γ h _ q n := by
  rw [directSystemLimitIso]
  exact toDirectLimitFunctor_directSystemLimitDesc ..

/-- The inverse of the comparison of the direct limits along direct map data is compatible with the
maps from the regions. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_comp_directSystemLimitIso_inv (n : ℕ) :
    toDirectLimitHomology Γ h _ q n ≫ (directSystemLimitIso.{uM} Γ h T q).inv =
      (directSystem D T).toDirectLimitFunctor.{0, 0, 0, uM} q n :=
  (Iso.comp_inv_eq _).mpr (toDirectLimitFunctor_comp_directSystemLimitIso_hom Γ h T q n).symm

end DirectSystem

end TauCeti.DGMorseRegionDatum.CellChains
