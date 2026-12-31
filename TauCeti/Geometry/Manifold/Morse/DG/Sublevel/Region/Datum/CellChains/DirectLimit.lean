/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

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
  maps `jₙ` and `j'ₙ` up to homotopy over `Y`;
* its independence of the data `Dₙ` and of the cell chains `Γₙ`, for a fixed sequence of regions and
  maps over `Y`: this is the case where the maps `iₙ` are identities.

No data relating consecutive regions are chosen besides the maps `jₙ`. This is in contrast to
`TauCeti.DGMorseRegionDatum.directSystem`, the continuation system of a sequence of direct map data,
which count continuation trajectories and need a ring whose only unit is `1`.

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
* `directLimitHomologyMap`: the map induced by maps over `Y` between the regions of two sequences.
* `directLimitHomologyIso`: the isomorphism between the direct limits for two choices of data.

## Main results

In the same namespace:

* `directLimitHomology_hom_ext`, `directLimitHomology_obj_hom_ext`: maps out of the direct limit are
  determined by the regions.
* `exists_toDirectLimitHomology_app_eq`, `toDirectLimitHomology_app_eq_zero_iff`: the elements of
  the direct limit.
* `isIso_directLimitHomology_map`: invariance under quasi-isomorphisms of DG local systems.
* `directLimitHomologyMap_id`, `directLimitHomologyMap_comp`: functoriality.
* `directLimitHomologyIso_refl`, `directLimitHomologyIso_symm`, `directLimitHomologyIso_trans`:
  compatibility of the isomorphisms for different choices of data.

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

/-- **Every class of the direct limit comes from a region of the sequence.** -/
theorem exists_toDirectLimitHomology_app_eq (x : (directLimitHomology Γ h j q).obj 𝓕) :
    ∃ n y, (toDirectLimitHomology Γ h j q n).app 𝓕 y = x :=
  (isColimitOfPreserves ((evaluation _ _).obj 𝓕)
    (colimit.isColimit (directHomologySequence.{uM} Γ h j q))).exists_ι_apply_eq_of_cocone_objs
      IsFilteredOrEmpty.cocone_objs x

/-- **A class of a region vanishes in the direct limit** exactly when it vanishes at a later region,
under the map of the sequence. -/
theorem toDirectLimitHomology_app_eq_zero_iff {n : ℕ}
    (y : ((D n).complexFunctor.obj 𝓕).homology q) :
    (toDirectLimitHomology Γ h j q n).app 𝓕 y = 0 ↔ ∃ m, ∃ hnm : n ≤ m,
      ((directHomologySequence Γ h j q).map (homOfLE hnm)).app 𝓕 y = 0 := by
  constructor
  · intro hy
    -- The forgetful functor preserves the colimits of sequences in every universe, as it does for
    -- abelian groups. The instance is supplied by hand, as instance search gets stuck on universe
    -- constraints.
    have : PreservesColimitsOfShape ℕ (forget (ModuleCat.{uM} k)) :=
      inferInstanceAs (PreservesColimitsOfShape ℕ
        (forget₂ (ModuleCat.{uM} k) AddCommGrpCat ⋙ forget AddCommGrpCat))
    obtain ⟨m, f, _, hf⟩ := Concrete.isColimit_exists_of_rep_eq
      (directHomologySequence.{uM} Γ h j q ⋙ (evaluation _ _).obj 𝓕)
      (isColimitOfPreserves ((evaluation _ _).obj 𝓕) (colimit.isColimit _)) (i := n) (j := n) y 0
      (hy.trans (map_zero ((toDirectLimitHomology Γ h j q n).app 𝓕).hom).symm)
    exact ⟨m, leOfHom f, hf.trans (map_zero _)⟩
  · rintro ⟨m, hnm, hy⟩
    have H := NatTrans.congr_app
      (directHomologySequence_map_comp_toDirectLimitHomology Γ h j q hnm) 𝓕
    -- `H` factors the map from the region `n` through the region `m`, where `y` is mapped to `0`.
    -- Its source is written as an object of the sequence, as in `directHomologySequence_obj`.
    exact (ConcreteCategory.congr_hom H y).symm.trans
      ((congrArg ((toDirectLimitHomology Γ h j q m).app 𝓕).hom hy).trans (map_zero _))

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

end TauCeti.DGMorseRegionDatum.CellChains
