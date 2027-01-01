/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Interleaving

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

and proves that it depends neither on the cut-off nor on the other choices.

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

For two cut-offs `c ≤ c'`, which may belong to different normal radii, the inclusions of the regions
for `c` in those for `c'` induce an isomorphism between the DG Morse homologies, natural in the DG
local system (`TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIsoOfLE`). The inclusions
are not homotopy equivalences in general, but the two sequences of regions are interleaved over
`𝓛M`: finely sampled, the broken geodesics of energy less than `c'` become broken geodesics of
energy less than `c` with more vertices
(`TauCeti.Manifold.exists_homotopic_iterate_freeLoopRegionInclusion`). So the
homology depends only on the Riemannian manifold, the loop `γ₀` and the DG local system
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.nonempty_homologyFunctor_iso`).

The direct limit and these isomorphisms are the constructions of
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit` for an arbitrary
sequence of regions. The universal property, the description of the elements and the invariance
under quasi-isomorphisms of DG local systems are proved there, in the namespace
`TauCeti.DGMorseRegionDatum.CellChains`, and apply here since the declarations below are
abbreviations.

When `1` is the only unit of the ring, the homology is that of the DG Morse systems of the file
cited above (`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoCellSystem`), by the
comparison for arbitrary sequences of regions
(`TauCeti.DGMorseRegionDatum.CellChains.directSystemLimitIso`). So the homology of these does not
depend on the cut-off and the DG Morse data either
(`TauCeti.Manifold.FreeLoopDGMorseSystem.nonempty_homologyFunctor_iso`).

For the DG local system of a map `p` to `𝓛M`, the homology is identified with that of the part of
the source of `p` over the component of `γ₀`, over every commutative ring, in
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem.Fibration`. The
independence of the Riemannian metric is not proved here for general coefficients.

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseCellSystem`: DG Morse data with cell chains on the finite
  approximations of a component of the free loop space.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctor`: the DG Morse homology of the free
  loop space, as a functor of the DG local system.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.toHomology`: the map to it from the DG Morse homology
  of a finite approximation.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIso`: the isomorphism between the DG
  Morse homologies of two systems with the same cut-off.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorMapOfLE`,
  `TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctorIsoOfLE`: the map raising the cut-off,
  and the isomorphism it gives.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.toCellSystem`: the cell system of a DG Morse system, over
  a ring whose only unit is `1`.

## Main results

* `TauCeti.Manifold.exists_freeLoopDGMorseCellSystem`,
  `TauCeti.Manifold.exists_nonempty_freeLoopDGMorseCellSystem`: existence over every commutative
  ring.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.isIso_homologyFunctorMapOfLE`,
  `TauCeti.Manifold.FreeLoopDGMorseCellSystem.nonempty_homologyFunctor_iso`: independence of the
  cut-off.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoCellSystem`: comparison with the direct
  limit along counts of continuation trajectories.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13, Propositions 13.2.2
  and 13.2.3 and Definition 13.3.1.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set TauCeti.DGMorseRegionDatum.CellChains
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
  (S S' : FreeLoopDGMorseCellSystem hr hc γ₀ k)

/-! ### The DG Morse homology -/

open scoped Classical in
/-- **The DG Morse homology of the free loop space** in degree `p` over the component of `γ₀`, with
coefficients in any commutative ring, as a functor of the DG local system on `(𝓛M, γ₀)`: the direct
limit, over the number of vertices, of the DG Morse homologies of the finite approximations along
the direct maps in homology (`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap`), for the
cell chains of the system, of the maps repeating the base vertex, along the constant homotopies of
the broken geodesic maps. The DG Morse complexes are graded cohomologically, so that their homology
in degree `p` is their cohomology in degree `-p`. The universal property, the elements and the
invariance under quasi-isomorphisms are those of
`TauCeti.DGMorseRegionDatum.CellChains.directLimitHomology`. -/
abbrev homologyFunctor (p : ℤ) :
    DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k ⥤ ModuleCat.{uM} k :=
  directLimitHomology S.cellChains S.isSublevelRegion
    (fun n ↦ .ofHomotopy _ (repeatFirstVertexHomotopy hr hc n (pathComponent γ₀))) (-p)

open scoped Classical in
/-- **The map from a finite approximation**: the natural map from the DG Morse homology of the
region with `n + 1` vertices to the DG Morse homology of the free loop space. These maps are
compatible with the direct maps by
`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_comp_toDirectLimitHomology`. -/
abbrev toHomology (n : ℕ) (p : ℤ) :
    (S.datum n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ (-p) ⟶
      S.homologyFunctor p :=
  toDirectLimitHomology S.cellChains S.isSublevelRegion _ (-p) n

open scoped Classical in
/-- **The DG Morse homology of the free loop space does not depend on the choices**, over every
commutative ring: the isomorphism, natural in the DG local system, between the DG Morse homologies
of two DG Morse cell systems with the same cut-off. On the finite approximations it is the direct
map of the identity
(`TauCeti.DGMorseRegionDatum.CellChains.toDirectLimitHomology_comp_iso_hom`). -/
abbrev homologyFunctorIso (p : ℤ) : S.homologyFunctor.{uM} p ≅ S'.homologyFunctor p :=
  directLimitHomologyIso S.cellChains S'.cellChains S.isSublevelRegion S'.isSublevelRegion _ (-p)

/-! ### Independence of the cut-off -/

section Cutoff

variable {r' r'' : ℝ} {hr' : ∀ q : M, IsNormalDomain I M q (ball 0 r')}
  {hr'' : ∀ q : M, IsNormalDomain I M q (ball 0 r'')} {c' c'' : ℝ} {hc' : √(2 * c') < r'}
  {hc'' : √(2 * c'') < r''} (T : FreeLoopDGMorseCellSystem hr' hc' γ₀ k)
  (U : FreeLoopDGMorseCellSystem hr'' hc'' γ₀ k)

open scoped Classical in
/-- **Raising the cut-off**: the map, natural in the DG local system, from the DG Morse homology for
a cut-off `c` to the one for a cut-off `c' ≥ c`, induced by the inclusions of the regions
(`TauCeti.Manifold.freeLoopRegionInclusion`). The normal radii may be different. It is an
isomorphism (`isIso_homologyFunctorMapOfLE`). -/
def homologyFunctorMapOfLE (hcc' : c ≤ c') (p : ℤ) :
    S.homologyFunctor.{uM} p ⟶ T.homologyFunctor p :=
  directLimitHomologyMap S.cellChains T.cellChains S.isSublevelRegion T.isSublevelRegion
    (fun n ↦ freeLoopRegionInclusion hr hc hr' hc' hcc' n (pathComponent γ₀))
    (fun n ↦ freeLoopRegionInclusion_comp_repeatFirstVertex_homotopic hr hc hr' hc' hcc' n _) (-p)

open scoped Classical in
/-- On the finite approximations, the map raising the cut-off is the direct map of the inclusion of
the regions. -/
@[reassoc (attr := simp)]
theorem toHomology_comp_homologyFunctorMapOfLE (hcc' : c ≤ c') (n : ℕ) (p : ℤ) :
    S.toHomology.{uM} n p ≫ S.homologyFunctorMapOfLE T hcc' p =
      (S.cellChains n).directHomologyMap (T.cellChains n) (T.isSublevelRegion n)
        (freeLoopRegionInclusion hr hc hr' hc' hcc' n (pathComponent γ₀)) (-p) ≫
          T.toHomology n p :=
  toDirectLimitHomology_comp_map ..

open scoped Classical in
/-- For equal cut-offs, the map raising the cut-off is the isomorphism for two choices of DG Morse
data. -/
theorem homologyFunctorMapOfLE_refl (p : ℤ) :
    S.homologyFunctorMapOfLE.{uM} S' le_rfl p = (S.homologyFunctorIso S' p).hom :=
  directLimitHomology_hom_ext fun n ↦ by
    rw [toHomology_comp_homologyFunctorMapOfLE, toDirectLimitHomology_comp_iso_hom,
      freeLoopRegionInclusion_self]

open scoped Classical in
/-- The maps raising the cut-off compose. -/
@[reassoc]
theorem homologyFunctorMapOfLE_comp (hcc' : c ≤ c') (hcc'' : c' ≤ c'') (p : ℤ) :
    S.homologyFunctorMapOfLE.{uM} T hcc' p ≫ T.homologyFunctorMapOfLE U hcc'' p =
      S.homologyFunctorMapOfLE U (hcc'.trans hcc'') p :=
  directLimitHomology_hom_ext fun n ↦ by
    rw [toHomology_comp_homologyFunctorMapOfLE_assoc, toHomology_comp_homologyFunctorMapOfLE,
      toHomology_comp_homologyFunctorMapOfLE, directHomologyMap_comp_assoc,
      freeLoopRegionInclusion_comp_freeLoopRegionInclusion]

open scoped Classical in
/-- **Raising the cut-off does not change the DG Morse homology**, for every DG local system over
every commutative ring: the sequences of regions for the two cut-offs are interleaved over the free
loop space (`TauCeti.Manifold.exists_homotopic_iterate_freeLoopRegionInclusion`). -/
instance isIso_homologyFunctorMapOfLE (hcc' : c ≤ c') (p : ℤ) :
    IsIso (S.homologyFunctorMapOfLE.{uM} T hcc' p) :=
  isIso_directLimitHomologyMap_of_interleaving _ _ _ _ _ _
    (exists_homotopic_iterate_freeLoopRegionInclusion hr hc hr' hc' hcc' S.cutoff_pos
      fun _ hγ ↦ (pathComponent_congr hγ).subset) _

/-- **The DG Morse homology of the free loop space does not depend on the energy cut-off**: for
`c ≤ c'`, the isomorphism, natural in the DG local system, between the DG Morse homologies of two DG
Morse cell systems with cut-offs `c` and `c'`, induced by the inclusions of the regions. The normal
radii, the DG Morse data and the cell chains may all be different. -/
def homologyFunctorIsoOfLE (hcc' : c ≤ c') (p : ℤ) :
    S.homologyFunctor.{uM} p ≅ T.homologyFunctor p :=
  asIso (S.homologyFunctorMapOfLE T hcc' p)

@[simp]
theorem homologyFunctorIsoOfLE_hom (hcc' : c ≤ c') (p : ℤ) :
    (S.homologyFunctorIsoOfLE.{uM} T hcc' p).hom = S.homologyFunctorMapOfLE T hcc' p :=
  (rfl)

/-- **The DG Morse homology of the free loop space depends only on the Riemannian manifold, the base
loop and the DG local system**: any two DG Morse cell systems at the same base loop, for arbitrary
normal radii and energy cut-offs, have isomorphic DG Morse homologies, naturally in the DG local
system, over every commutative ring. -/
theorem nonempty_homologyFunctor_iso (p : ℤ) :
    Nonempty (S.homologyFunctor.{uM} p ≅ T.homologyFunctor p) :=
  (le_total c c').elim (fun h ↦ ⟨S.homologyFunctorIsoOfLE T h p⟩)
    fun h ↦ ⟨(T.homologyFunctorIsoOfLE S h p).symm⟩

end Cutoff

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
/-- **Direct limits along counts of continuation trajectories**: over a ring whose only unit is `1`,
the DG Morse homology of a DG Morse system, whose direct maps count continuation trajectories, is
that of its cell system, naturally in the DG local system. This is
`TauCeti.DGMorseRegionDatum.CellChains.directSystemLimitIso` for the finite approximations of the
free loop space. The isomorphism is compatible with the maps from the finite approximations
(`toHomology_comp_homologyFunctorIsoCellSystem_hom`). -/
def homologyFunctorIsoCellSystem (p : ℤ) :
    S.homologyFunctor.{uM} p ≅ S.toCellSystem.homologyFunctor p :=
  directSystemLimitIso S.toCellSystem.cellChains S.toCellSystem.isSublevelRegion S.directMapDatum
    (-p)

open scoped Classical in
/-- The comparison of the two DG Morse homologies is compatible with the maps from the finite
approximations. -/
@[reassoc (attr := simp)]
theorem toHomology_comp_homologyFunctorIsoCellSystem_hom (n : ℕ) (p : ℤ) :
    S.toHomology n p ≫ (S.homologyFunctorIsoCellSystem.{uM} p).hom =
      S.toCellSystem.toHomology n p := by
  rw [toHomology_eq_toDirectLimitFunctor]
  exact toDirectLimitFunctor_comp_directSystemLimitIso_hom ..

open scoped Classical in
/-- The inverse of the comparison of the two DG Morse homologies is compatible with the maps from
the finite approximations. -/
@[reassoc (attr := simp)]
theorem toHomology_comp_homologyFunctorIsoCellSystem_inv (n : ℕ) (p : ℤ) :
    S.toCellSystem.toHomology n p ≫ (S.homologyFunctorIsoCellSystem.{uM} p).inv =
      S.toHomology n p := by
  rw [toHomology_eq_toDirectLimitFunctor]
  exact toDirectLimitHomology_comp_directSystemLimitIso_inv ..

/-- **The DG Morse homology of a DG Morse system does not depend on the system**, over a ring whose
only unit is `1`: two DG Morse systems at the same base loop, with arbitrary normal radii, cut-offs,
DG Morse data and direct map data, have isomorphic DG Morse homologies, naturally in the DG local
system. -/
theorem nonempty_homologyFunctor_iso {r' : ℝ} {hr' : ∀ q : M, IsNormalDomain I M q (ball 0 r')}
    (S' : FreeLoopDGMorseSystem hr' k γ₀) (p : ℤ) :
    Nonempty (S.homologyFunctor.{uM} p ≅ S'.homologyFunctor p) := by
  obtain ⟨e⟩ := S.toCellSystem.nonempty_homologyFunctor_iso S'.toCellSystem p
  exact ⟨S.homologyFunctorIsoCellSystem p ≪≫ e ≪≫ (S'.homologyFunctorIsoCellSystem p).symm⟩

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
