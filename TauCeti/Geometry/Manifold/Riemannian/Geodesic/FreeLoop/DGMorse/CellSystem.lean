/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit

/-!
# DG Morse homology of the free loop space over every commutative ring

Let `M` be a closed Riemannian manifold, `r` a radius at which every tangent ball is a normal
domain, `c > 0` a cut-off with `√(2c) < r`, and `γ₀` a free loop of `M`. The closed broken geodesics
with `n + 1` vertices and energy less than `c` in the path component of `γ₀` form a region `Wₙ` of
the closed manifold `Mⁿ⁺¹` (`TauCeti.Manifold.freeLoopRegion`), and repeating the base vertex maps
`Wₙ` into `Wₙ₊₁` without changing the broken geodesic. This file defines the DG Morse homology of
the component of `γ₀` in the free loop space `𝓛M`, with coefficients in a DG local system `𝓕` over
an arbitrary commutative ring, such as `ℤ`, as the direct limit

`HMₚ(𝓛M; 𝓕) = colimₙ HMₚ(Wₙ; 𝓕)`,

and proves that, for a fixed cut-off, it does not depend on the other choices.

The direct limit in `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit`
uses maps between the stages which count continuation trajectories. Such counts are available for
rings whose only unit is `1`; over other rings they need orientations of the continuation spaces.
Here the maps are instead the direct maps in homology of
`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap`, characterized by a lifting property. They
depend on chains on the Latour cells of each stage, which over `ℤ` record orientations of the
unstable manifolds. A **DG Morse cell system** (`TauCeti.Manifold.FreeLoopDGMorseCellSystem`)
therefore consists of a DG Morse datum on every `Wₙ` and of cell chains of each datum; no data
relating consecutive stages have to be chosen.

DG Morse cell systems exist for every closed Riemannian manifold, every loop `γ₀` and every
commutative ring (`TauCeti.Manifold.exists_nonempty_freeLoopDGMorseCellSystem`). For two systems
with the same cut-off, whose Morse functions, pseudo-gradients, evaluation maps, chain systems and
cell chains may all be different, there is an isomorphism between the DG Morse homologies, natural
in the DG local system (`TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIso`). It is
induced by the direct maps of the identities of the regions, and these isomorphisms are compatible
with each other: the one from a system to itself is the identity, and they compose.

When `1` is the only unit of the ring, the homology is that of the DG Morse systems of the file
cited above (`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoCellSystem`). So the
homology of these does not depend on the DG Morse data either
(`TauCeti.Manifold.FreeLoopDGMorseSystem.nonempty_homologyFunctor_iso`).

The independence of the cut-off, and the comparison with the homology of spaces over `𝓛M`, are not
proved here.

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseCellSystem`: DG Morse data with cell chains on the finite
  approximations of a component of the free loop space.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologySequence`: the sequence of the DG Morse
  homologies of the finite approximations.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctor`: the DG Morse homology of the free
  loop space, as a functor of the DG local system.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.toHomology`: the map to it from the DG Morse homology
  of a finite approximation.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.desc`: the map out of it induced by compatible maps
  out of the DG Morse homologies of the finite approximations.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIso`: the isomorphism between the DG
  Morse homologies of two systems.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.toCellSystem`: the cell system of a DG Morse system, over
  a ring whose only unit is `1`.

## Main results

* `TauCeti.Manifold.exists_freeLoopDGMorseCellSystem`,
  `TauCeti.Manifold.exists_nonempty_freeLoopDGMorseCellSystem`: existence over every commutative
  ring.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIso_refl`,
  `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIso_symm`,
  `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIso_trans`: compatibility of the
  isomorphisms between the homologies of different systems.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.isIso_homologyFunctor_map`: invariance under
  quasi-isomorphisms of DG local systems.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoCellSystem`: comparison with the direct
  limit along counts of continuation trajectories.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13, Propositions 13.2.2
  and 13.2.3 and Definition 13.3.1.
-/

public section

noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

universe uM

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}

/-- **A DG Morse cell system for the free loop space** of a closed Riemannian manifold `M`, over the
path component of a free loop `γ₀`, for a cut-off `c > 0` with `√(2c) < r` and with coefficients in
any commutative ring `k`: for every `n`, a DG Morse datum of the region of closed broken geodesics
with `n + 1` vertices and energy less than `c` in this component, for which the region is a union of
path components of a strict sublevel of the Morse function, together with cell chains of the datum.
The regions are empty for `c ≤ 0`, which is therefore excluded. -/
structure FreeLoopDGMorseCellSystem (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {c : ℝ}
    (hc : √(2 * c) < r) (γ₀ : MooreFreeLoopSpace M) (k : Type) [CommRing k] where
  cutoff_pos : 0 < c
  /-- The DG Morse data. -/
  datum (n : ℕ) :
    DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n (pathComponent γ₀)) γ₀ k
  isSublevelRegion (n : ℕ) : (datum n).IsSublevelRegion
  /-- The chains on the Latour cells. -/
  cellChains (n : ℕ) : (datum n).CellChains

namespace FreeLoopDGMorseCellSystem

variable {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {c : ℝ} {hc : √(2 * c) < r}
  {γ₀ : MooreFreeLoopSpace M} {k : Type} [CommRing k]
  (S S' S'' : FreeLoopDGMorseCellSystem hr hc γ₀ k)

/-! ### The DG Morse homology -/

open scoped Classical in
/-- **The direct map between consecutive stages** in DG Morse homology, natural in the DG local
system: the direct map in homology, for the cell chains of the system, of the map repeating the base
vertex. The DG Morse complexes are graded cohomologically, so that their homology in degree `p` is
their cohomology in degree `-p`. -/
def transition (p : ℤ) (n : ℕ) :
    (S.datum n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ (-p) ⟶
      (S.datum (n + 1)).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ (-p) :=
  (S.cellChains n).directHomologyMap (S.cellChains (n + 1)) (S.isSublevelRegion (n + 1))
    (.ofHomotopy _ (repeatFirstVertexHomotopy hr hc n (pathComponent γ₀))) (-p)

open scoped Classical in
/-- The direct map between consecutive stages is the direct map in homology of the map repeating the
base vertex, along the constant homotopy of the broken geodesic maps. -/
theorem transition_def (p : ℤ) (n : ℕ) :
    S.transition.{uM} p n =
      (S.cellChains n).directHomologyMap (S.cellChains (n + 1)) (S.isSublevelRegion (n + 1))
        (.ofHomotopy _ (repeatFirstVertexHomotopy hr hc n (pathComponent γ₀))) (-p) :=
  (rfl)

open scoped Classical in
/-- **The sequence of the DG Morse homologies of the finite approximations** in degree `p`, along
the direct maps, as functors of the DG local system. It is exposed so that the direct maps
`TauCeti.Manifold.FreeLoopDGMorseCellSystem.transition` typecheck as maps between its objects. -/
@[expose] def homologySequence (p : ℤ) :
    ℕ ⥤ DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k ⥤ ModuleCat.{uM} k :=
  Functor.ofSequence
    (X := fun n ↦ (S.datum n).complexFunctor ⋙ HomologicalComplex.homologyFunctor _ _ (-p))
    (S.transition p)

open scoped Classical in
@[simp]
theorem homologySequence_obj (p : ℤ) (n : ℕ) :
    (S.homologySequence.{uM} p).obj n =
      (S.datum n).complexFunctor ⋙ HomologicalComplex.homologyFunctor _ _ (-p) :=
  (rfl)

@[simp]
theorem homologySequence_map_succ (p : ℤ) (n : ℕ) :
    (S.homologySequence.{uM} p).map (homOfLE n.le_succ) = S.transition p n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- **The DG Morse homology of the free loop space** in degree `p` over the component of `γ₀`, with
coefficients in any commutative ring, as a functor of the DG local system on `(𝓛M, γ₀)`: the direct
limit, over the number of vertices, of the DG Morse homologies of the finite approximations. -/
abbrev homologyFunctor (p : ℤ) :
    DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k ⥤ ModuleCat.{uM} k :=
  colimit (S.homologySequence.{uM} p)

open scoped Classical in
/-- **The map from a finite approximation**: the natural map from the DG Morse homology of the
region with `n + 1` vertices to the DG Morse homology of the free loop space. -/
abbrev toHomology (n : ℕ) (p : ℤ) :
    (S.datum n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ (-p) ⟶
      S.homologyFunctor p :=
  colimit.ι (S.homologySequence.{uM} p) n

/-- The maps from the finite approximations are compatible with the direct maps. -/
@[reassoc (attr := simp)]
theorem transition_comp_toHomology (n : ℕ) (p : ℤ) :
    S.transition.{uM} p n ≫ S.toHomology (n + 1) p = S.toHomology n p := by
  rw [← homologySequence_map_succ]
  exact colimit.w (S.homologySequence.{uM} p) (homOfLE n.le_succ)

section UniversalProperty

variable {S} {p : ℤ} {G : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k ⥤ ModuleCat.{uM} k}

open scoped Classical in
/-- **The universal property of the DG Morse homology of the free loop space**: natural maps out of
the DG Morse homologies of the finite approximations, compatible with the direct maps, induce a
natural map out of the DG Morse homology of the free loop space. -/
def desc
    (f : ∀ n, (S.datum n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ (-p) ⟶ G)
    (hf : ∀ n, S.transition p n ≫ f (n + 1) = f n) : S.homologyFunctor p ⟶ G :=
  colimit.desc (S.homologySequence.{uM} p)
    { pt := G
      ι := NatTrans.ofSequence f fun n ↦ by
        rw [homologySequence_map_succ]
        exact (hf n).trans (Category.comp_id _).symm }

open scoped Classical in
/-- The map induced by compatible maps out of the homologies of the finite approximations restricts
to each of them. -/
@[reassoc (attr := simp)]
theorem toHomology_desc
    (f : ∀ n, (S.datum n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ (-p) ⟶ G)
    (hf : ∀ n, S.transition p n ≫ f (n + 1) = f n) (n : ℕ) : S.toHomology n p ≫ desc f hf = f n :=
  colimit.ι_desc _ n

/-- Natural maps out of the DG Morse homology of the free loop space are determined by the finite
approximations. -/
theorem hom_ext {g h : S.homologyFunctor p ⟶ G}
    (H : ∀ n, S.toHomology n p ≫ g = S.toHomology n p ≫ h) : g = h :=
  colimit.hom_ext H

end UniversalProperty

/-- **Invariance under quasi-isomorphisms**: a quasi-isomorphism of DG local systems on the free
loop space induces an isomorphism of the DG Morse homologies. -/
theorem isIso_homologyFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k}
    {f : 𝓕 ⟶ 𝓖} (hf : DGRightModuleCat.IsQuasiIso f) (p : ℤ) :
    IsIso ((S.homologyFunctor p).map f) := by
  classical
  let F := S.homologySequence.{uM} p
  let α : F ⋙ (evaluation _ _).obj 𝓕 ⟶ F ⋙ (evaluation _ _).obj 𝓖 :=
    Functor.whiskerLeft F ((evaluation _ _).map f)
  have (n : ℕ) : IsIso (α.app n) := by
    have := (S.datum n).quasiIso_complexFunctor_map hf
    -- By `homologySequence_obj`, the component at `n` is the map induced by `f` in the homology of
    -- the DG Morse complexes of `S.datum n`.
    exact inferInstanceAs
      (IsIso (HomologicalComplex.homologyMap ((S.datum n).complexFunctor.map f) (-p)))
  have := NatIso.isIso_of_isIso_app α
  have h𝓕 := isColimitOfPreserves ((evaluation _ (ModuleCat.{uM} k)).obj 𝓕) (colimit.isColimit F)
  have h𝓖 := isColimitOfPreserves ((evaluation _ (ModuleCat.{uM} k)).obj 𝓖) (colimit.isColimit F)
  have h : (S.homologyFunctor p).map f = (h𝓕.coconePointsIsoOfNatIso h𝓖 (asIso α)).hom :=
    h𝓕.hom_ext fun n ↦ by
      rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
      exact ((colimit.ι F n).naturality f).symm
  rw [h]
  infer_instance

/-! ### Independence of the choices -/

open scoped Classical in
/-- The direct maps of the identities of the regions commute with the direct maps between
consecutive stages. -/
private theorem transition_comp_directHomologyMap_id (p : ℤ) (n : ℕ) :
    S.transition.{uM} p n ≫ (S.cellChains (n + 1)).directHomologyMap (S'.cellChains (n + 1))
        (S'.isSublevelRegion (n + 1)) (.id _) (-p) =
      (S.cellChains n).directHomologyMap (S'.cellChains n) (S'.isSublevelRegion n) (.id _) (-p) ≫
        S'.transition p n := by
  rw [transition_def, transition_def, DGMorseRegionDatum.CellChains.directHomologyMap_comp,
    DGMorseRegionDatum.CellChains.directHomologyMap_comp, MooreOverMap.id_comp,
    MooreOverMap.comp_id]

open scoped Classical in
/-- The map between the sequences of DG Morse homologies of two systems, given by the direct maps of
the identities of the regions. -/
private def homologySequenceMap (p : ℤ) :
    S.homologySequence.{uM} p ⟶ S'.homologySequence p :=
  NatTrans.ofSequence
    (fun n ↦ (S.cellChains n).directHomologyMap (S'.cellChains n) (S'.isSublevelRegion n)
      (.id _) (-p))
    fun n ↦ by
      rw [homologySequence_map_succ, homologySequence_map_succ]
      exact S.transition_comp_directHomologyMap_id S' p n

private theorem homologySequenceMap_self (p : ℤ) :
    S.homologySequenceMap.{uM} S p = 𝟙 _ := by
  classical
  ext1
  ext1 n
  exact DGMorseRegionDatum.CellChains.directHomologyMap_id (S.cellChains n) _ _

private theorem homologySequenceMap_comp (p : ℤ) :
    S.homologySequenceMap.{uM} S' p ≫ S'.homologySequenceMap S'' p =
      S.homologySequenceMap S'' p := by
  classical
  ext1
  ext1 n
  refine (DGMorseRegionDatum.CellChains.directHomologyMap_comp (Γ₀ := S.cellChains n)
    (Γ₁ := S'.cellChains n) (Γ₂ := S''.cellChains n) _ _ _ _ _).trans ?_
  rw [MooreOverMap.id_comp]
  -- Both sides are the component at `n` of `homologySequenceMap`, which is given by `ofSequence`.
  rfl

/-- **The DG Morse homology of the free loop space does not depend on the choices**, over every
commutative ring: the isomorphism, natural in the DG local system, between the DG Morse homologies
of two DG Morse cell systems with the same cut-off. On the finite approximations it is the direct
map of the identity (`toHomology_comp_homologyFunctorIso_hom`). -/
def homologyFunctorIso (p : ℤ) : S.homologyFunctor.{uM} p ≅ S'.homologyFunctor p :=
  HasColimit.isoOfNatIso
    { hom := S.homologySequenceMap S' p
      inv := S'.homologySequenceMap S p
      hom_inv_id := by rw [homologySequenceMap_comp, homologySequenceMap_self]
      inv_hom_id := by rw [homologySequenceMap_comp, homologySequenceMap_self] }

private theorem ι_homologyFunctorIso_hom_eq (p : ℤ) (n : ℕ) :
    colimit.ι (S.homologySequence.{uM} p) n ≫ (S.homologyFunctorIso S' p).hom =
      (S.homologySequenceMap S' p).app n ≫ colimit.ι (S'.homologySequence.{uM} p) n :=
  HasColimit.ι_isoOfNatIso_hom _ n

private theorem ι_homologyFunctorIso_inv_eq (p : ℤ) (n : ℕ) :
    colimit.ι (S'.homologySequence.{uM} p) n ≫ (S.homologyFunctorIso S' p).inv =
      (S'.homologySequenceMap S p).app n ≫ colimit.ι (S.homologySequence.{uM} p) n :=
  HasColimit.ι_isoOfNatIso_inv _ n

open scoped Classical in
/-- On the finite approximations, the isomorphism between the DG Morse homologies of two systems is
the direct map of the identity of the region. -/
@[reassoc]
theorem toHomology_comp_homologyFunctorIso_hom (n : ℕ) (p : ℤ) :
    S.toHomology.{uM} n p ≫ (S.homologyFunctorIso S' p).hom =
      (S.cellChains n).directHomologyMap (S'.cellChains n) (S'.isSublevelRegion n) (.id _) (-p) ≫
        S'.toHomology n p :=
  S.ι_homologyFunctorIso_hom_eq S' p n

/-- The isomorphism from the DG Morse homology of a system to itself is the identity. -/
@[simp]
theorem homologyFunctorIso_refl (p : ℤ) : S.homologyFunctorIso.{uM} S p = Iso.refl _ :=
  Iso.ext <| colimit.hom_ext fun n ↦ by
    rw [ι_homologyFunctorIso_hom_eq, homologySequenceMap_self, NatTrans.id_app, Category.id_comp,
      Iso.refl_hom, Category.comp_id]

/-- The inverse of the isomorphism between the DG Morse homologies of two systems is the isomorphism
for the systems exchanged. -/
@[simp]
theorem homologyFunctorIso_symm (p : ℤ) :
    (S.homologyFunctorIso.{uM} S' p).symm = S'.homologyFunctorIso S p :=
  Iso.ext <| colimit.hom_ext fun n ↦ by
    rw [Iso.symm_hom, ι_homologyFunctorIso_inv_eq, ι_homologyFunctorIso_hom_eq]

/-- The isomorphisms between the DG Morse homologies of three systems compose. -/
@[simp]
theorem homologyFunctorIso_trans (p : ℤ) :
    S.homologyFunctorIso.{uM} S' p ≪≫ S'.homologyFunctorIso S'' p = S.homologyFunctorIso S'' p :=
  Iso.ext <| colimit.hom_ext fun n ↦ by
    rw [Iso.trans_hom, ← Category.assoc, ι_homologyFunctorIso_hom_eq, Category.assoc,
      ι_homologyFunctorIso_hom_eq, ι_homologyFunctorIso_hom_eq, ← homologySequenceMap_comp S S' S'',
      NatTrans.comp_app, Category.assoc]

end FreeLoopDGMorseCellSystem

/-! ### Comparison with counts of continuation trajectories -/

namespace FreeLoopDGMorseSystem

variable {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {k : Type} [CommRing k] [Subsingleton kˣ]
  {γ₀ : MooreFreeLoopSpace M} (S : FreeLoopDGMorseSystem hr k γ₀)

/-- **The cell system of a DG Morse system**, over a ring whose only unit is `1`: it has the same DG
Morse data, with chosen cell chains, and forgets the direct map data. -/
abbrev toCellSystem : FreeLoopDGMorseCellSystem hr S.sqrt_two_mul_cutoff_lt γ₀ k where
  cutoff_pos := S.cutoff_pos
  datum := S.datum
  isSublevelRegion n := (S.datum n).isSublevelRegion_freeLoopRegion hr S.sqrt_two_mul_cutoff_lt
    (fun _ hγ ↦ (pathComponent_congr hγ).subset) (S.setOf_morseFunction_lt_cutoff n)
  cellChains n := (S.datum n).latourCellChains

open scoped Classical in
/-- The direct maps of the direct map data of a DG Morse system induce in homology the direct maps
of its cell system. -/
theorem toCellSystem_transition_app (p : ℤ) (n : ℕ)
    (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) :
    (S.toCellSystem.transition p n).app 𝓕 =
      HomologicalComplex.homologyMap ((S.directMapDatum n).hom.app 𝓕) (-p) := by
  rw [FreeLoopDGMorseCellSystem.transition_def]
  -- The direct map datum acts on complexes; `whiskerRight` applies the homology functor to it.
  exact (congrArg (fun α ↦ α.app 𝓕) ((S.directMapDatum n).whiskerRight_hom
    (S.toCellSystem.cellChains n) (S.toCellSystem.cellChains (n + 1))
    (S.toCellSystem.isSublevelRegion (n + 1)) (-p))).symm

open scoped Classical in
/-- The maps from the finite approximations to the homology of a DG Morse system are compatible with
the direct maps of its cell system. -/
private theorem toCellSystem_transition_comp_toHomology (p : ℤ) (n : ℕ) :
    S.toCellSystem.transition.{uM} p n ≫ S.toHomology (n + 1) p = S.toHomology n p := by
  ext1
  ext1 𝓕
  rw [NatTrans.comp_app, toCellSystem_transition_app]
  exact S.homologyMap_hom_comp_toHomology n p 𝓕

open scoped Classical in
/-- **Direct limits along counts of continuation trajectories**: over a ring whose only unit is `1`,
the DG Morse homology of a DG Morse system, whose direct maps count continuation trajectories, is
that of its cell system, naturally in the DG local system. The isomorphism is compatible with the
maps from the finite approximations (`toHomology_comp_homologyFunctorIsoCellSystem_hom`). -/
def homologyFunctorIsoCellSystem (p : ℤ) :
    S.homologyFunctor.{uM} p ≅ S.toCellSystem.homologyFunctor p where
  hom :=
    { app := fun 𝓕 ↦ S.desc (fun n ↦ (S.toCellSystem.toHomology n p).app 𝓕) fun n ↦ by
          rw [← toCellSystem_transition_app]
          exact congrArg (fun α ↦ α.app 𝓕) (S.toCellSystem.transition_comp_toHomology n p)
      naturality := fun 𝓕 𝓖 f ↦ S.hom_ext fun n ↦ by
        rw [← (S.toHomology n p).naturality_assoc, toHomology_desc, toHomology_desc_assoc]
        exact (S.toCellSystem.toHomology n p).naturality f }
  inv := FreeLoopDGMorseCellSystem.desc (fun n ↦ S.toHomology n p)
    (S.toCellSystem_transition_comp_toHomology p)
  hom_inv_id := by
    ext1
    ext1 𝓕
    refine S.hom_ext fun n ↦ ?_
    rw [NatTrans.comp_app, toHomology_desc_assoc, ← NatTrans.comp_app,
      FreeLoopDGMorseCellSystem.toHomology_desc]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    refine FreeLoopDGMorseCellSystem.hom_ext fun n ↦ ?_
    rw [FreeLoopDGMorseCellSystem.toHomology_desc_assoc, Category.comp_id]
    ext1
    ext1 𝓕
    exact S.toHomology_desc _ _ n

open scoped Classical in
/-- The comparison of the two DG Morse homologies is compatible with the maps from the finite
approximations. -/
@[reassoc (attr := simp)]
theorem toHomology_comp_homologyFunctorIsoCellSystem_hom (n : ℕ) (p : ℤ) :
    S.toHomology n p ≫ (S.homologyFunctorIsoCellSystem.{uM} p).hom =
      S.toCellSystem.toHomology n p := by
  ext1
  ext1 𝓕
  exact S.toHomology_desc _ _ n

/-- **The DG Morse homology of a DG Morse system depends only on its cut-off**, over a ring whose
only unit is `1`: two DG Morse systems with the same cut-off, and with arbitrary DG Morse data and
direct map data, have isomorphic DG Morse homologies, naturally in the DG local system. -/
theorem nonempty_homologyFunctor_iso {S S' : FreeLoopDGMorseSystem hr k γ₀}
    (h : S.cutoff = S'.cutoff) (p : ℤ) :
    Nonempty (S.homologyFunctor.{uM} p ≅ S'.homologyFunctor p) := by
  suffices H : ∀ {c c' : ℝ} (hc : √(2 * c) < r) (hc' : √(2 * c') < r) (_ : c = c')
      (T : FreeLoopDGMorseCellSystem hr hc γ₀ k) (T' : FreeLoopDGMorseCellSystem hr hc' γ₀ k),
      Nonempty (T.homologyFunctor.{uM} p ≅ T'.homologyFunctor p) by
    obtain ⟨e⟩ := H _ _ h S.toCellSystem S'.toCellSystem
    exact ⟨S.homologyFunctorIsoCellSystem p ≪≫ e ≪≫ (S'.homologyFunctorIsoCellSystem p).symm⟩
  rintro c _ hc _ rfl T T'
  exact ⟨T.homologyFunctorIso T' p⟩

end FreeLoopDGMorseSystem

/-! ### Existence -/

section Existence

variable (γ₀ : MooreFreeLoopSpace M) (k : Type) [CommRing k]

/-- **DG Morse cell systems of the free loop space exist over every commutative ring.** Let `M` be a
closed Riemannian manifold whose tangent balls of radius `r` are normal domains. For each base loop
`γ₀`, every interval `(a, b)` with `0 ≤ a` and `2 b ≤ r²` contains a cut-off `t` with a DG Morse
cell system at `γ₀` with coefficients in `k`, whose Morse functions on the manifolds `Mⁿ⁺¹` have the
energy carriers as strict sublevels at `t`. -/
theorem exists_freeLoopDGMorseCellSystem (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : 2 * b ≤ r ^ 2) :
    ∃ t ∈ Ioo a b, ∃ ht : √(2 * t) < r, ∃ S : FreeLoopDGMorseCellSystem hr ht γ₀ k,
      ∀ n, {q | (S.datum n).morseFunction q < t} =
        (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 t := by
  obtain ⟨t, ht, htr, h⟩ := exists_forall_exists_dgMorseRegionDatum_freeLoopRegion hr k γ₀ hab hb
  choose D _ hlt hD using h
  exact ⟨t, ht, htr, ⟨ha.trans_lt ht.1, D, fun n ↦ (D n).isSublevelRegion_freeLoopRegion hr htr
    (fun _ hγ ↦ (pathComponent_congr hγ).subset) (hlt n),
      fun n ↦ (DGMorseRegionDatum.nonempty_cellChains_iff.2 (hD n)).some⟩, hlt⟩

/-- **Every closed Riemannian manifold has DG Morse cell systems of its free loop space**, at every
base loop `γ₀` and with coefficients in every commutative ring, such as `ℤ`. -/
theorem exists_nonempty_freeLoopDGMorseCellSystem :
    ∃ (r : ℝ) (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) (c : ℝ) (hc : √(2 * c) < r),
      Nonempty (FreeLoopDGMorseCellSystem hr hc γ₀ k) := by
  obtain ⟨r, hr₀, hr, -⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I := I) (M := M)
  obtain ⟨t, -, ht, S, -⟩ := exists_freeLoopDGMorseCellSystem γ₀ k hr le_rfl
    (b := r ^ 2 / 2) (by positivity) (by linarith)
  exact ⟨r, hr, t, ht, ⟨S⟩⟩

end Existence

end TauCeti.Manifold
