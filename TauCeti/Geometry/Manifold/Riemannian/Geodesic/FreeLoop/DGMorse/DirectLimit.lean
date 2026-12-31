/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap.Independence
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Basic
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# DG Morse homology of the free loop space

Let `M` be a closed Riemannian manifold, `r` a radius at which every tangent ball is a normal
domain, and `γ₀` a free loop of `M`. For a cut-off `c > 0` with `√(2c) < r`, the closed broken
geodesics with `n + 1` vertices and energy less than `c`, for unit time steps, form an open region
of the closed manifold `Mⁿ⁺¹`. Let `Wₙ` be its part over the path component of `γ₀` in the free loop
space `𝓛M` (`TauCeti.Manifold.freeLoopRegion`). Repeating the base vertex,
`ιⁿ(q₀, …, qₙ) = (q₀, q₀, q₁, …, qₙ)`, maps `Wₙ` into `Wₙ₊₁` and does not change the broken
geodesic. These regions are the finite-dimensional approximations of the component of `γ₀`.

A **DG Morse system** for the free loop space (`TauCeti.Manifold.FreeLoopDGMorseSystem`) consists of
such a cut-off, a DG Morse datum on every `Wₙ` (`TauCeti.DGMorseRegionDatum`), and a direct map
datum along every `ιⁿ` (`TauCeti.DGMorseRegionDatum.DirectMapDatum`). Its **DG Morse homology**
with coefficients in a DG local system `𝓕` on `(𝓛M, γ₀)`
(`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctor`) is the direct limit

`HMₚ(𝓛M; 𝓕) = colimₙ HMₚ(Wₙ; 𝓕)`

of the DG Morse homologies of the regions along the direct maps. This is the definition of Barraud,
Damian, Humilière and Oancea of the Morse homology of `𝓛M` with DG coefficients, for the component
of `γ₀`, with energy sublevels as approximations, with coefficients in a ring whose only unit is
`1`, such as `ZMod 2`. Over a ring with other units, such as `ℤ`, the definition also needs
orientations of the unstable manifolds, which are not recorded here, so DG Morse systems are only
defined for rings whose only unit is `1`.

DG Morse systems exist on every closed Riemannian manifold
(`TauCeti.Manifold.FreeLoopDGMorseSystem.nonempty`). The map `ιⁿ` is smooth, and the cut-off is
a regular value of the Morse functions, so that no critical point lies on the frontier of `Wₙ₊₁`
(`TauCeti.Manifold.FreeLoopDGMorseSystem.mfderiv_ne_zero_of_mem_frontier`); these are the
hypotheses of the existence and independence theorems for direct map data.

As a direct limit, the homology receives maps from the homologies of the approximations
(`TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology`), compatible with the direct maps. Every family
of maps out of the homologies of the approximations, compatible with the direct maps, factors
uniquely through the maps `toHomology` (`TauCeti.Manifold.FreeLoopDGMorseSystem.desc`,
`TauCeti.Manifold.FreeLoopDGMorseSystem.hom_ext`); every class comes from an approximation, and a
class of an approximation vanishes exactly when it vanishes at a later approximation.

The homology does not depend on the direct map data: any other choice, for the same cut-off and the
same DG Morse data, induces the same maps between the homologies of the approximations
(`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyMap_hom_app_eq`), and there is a canonical
isomorphism between the two direct limits
(`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoWithDirectMapDatum`). The independence of
the cut-off, and the comparison with the homology of `𝓛M` with coefficients in `𝓕`, are not proved
here.

The file `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem` defines the DG
Morse homology of `𝓛M` over every commutative ring, with direct maps characterized by a lifting
property in place of direct map data. It is isomorphic to the one of this file when `1` is the only
unit, and it follows there that the homology of a DG Morse system does not depend on the DG Morse
data either.

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseSystem`: DG Morse data on the finite approximations, with direct
  map data along `ιⁿ`.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.directSystem`: its continuation system over `ℕ`.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctor`: the DG Morse homology of the free loop
  space, as a functor of the DG local system.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology`: the map to it from the homology of the DG
  Morse complex of a finite approximation.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.desc`: the map out of it induced by compatible maps out of
  the homologies of the finite approximations.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoWithDirectMapDatum`: the isomorphism
  between the DG Morse homologies for two choices of direct map data.

## Main results

* `TauCeti.Manifold.FreeLoopDGMorseSystem.nonempty`: existence.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.mfderiv_ne_zero_of_mem_frontier`: no critical point lies
  on the frontier of a finite approximation.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.directSystem_homologyFunctor_map_comp_toHomology`,
  `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyMap_hom_comp_toHomology`: compatibility of the
  maps `toHomology` with the transition maps of the direct system, and with the direct maps.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology_desc`,
  `TauCeti.Manifold.FreeLoopDGMorseSystem.hom_ext`: the universal property of the direct limit.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.exists_toHomology_eq`: every class comes from a finite
  approximation.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology_app_eq_zero_iff`: a class of a finite
  approximation vanishes exactly when it vanishes at a later approximation.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyMap_hom_app_eq`: the maps between the homologies
  of consecutive approximations do not depend on the direct map data.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.isIso_homologyFunctor_map`: invariance under
  quasi-isomorphisms of DG local systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13, Definition 13.3.1.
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

/-- **A DG Morse system for the free loop space** of a closed Riemannian manifold `M`, over the path
component of a free loop `γ₀`, with coefficients in `k`: a positive cut-off `c` with `√(2c) < r`;
for every `n`, a DG Morse datum of the region of closed broken geodesics with `n + 1` vertices and
energy less than `c` in this component, whose Morse function has `c` as a regular value and the
energy carrier as strict sublevel at `c`; and direct map data between consecutive ones, along the
maps repeating the base vertex.

The coefficient ring `k` is required to have `1` as its only unit, such as `ZMod 2`, as for direct
map data: over a ring with other units, the fundamental classes of the trajectory spaces would have
to be induced by orientations of the unstable manifolds. -/
structure FreeLoopDGMorseSystem (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) (k : Type)
    [CommRing k] [Subsingleton kˣ] (γ₀ : MooreFreeLoopSpace M) where
  /-- The bound on the energy. -/
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  sqrt_two_mul_cutoff_lt : √(2 * cutoff) < r
  /-- The DG Morse data. -/
  datum : ∀ n : ℕ, DGMorseRegionDatum (Fin (n + 1) → E)
    (freeLoopRegionMap hr sqrt_two_mul_cutoff_lt n (pathComponent γ₀)) γ₀ k
  isRegularValue_cutoff : ∀ n,
    IsRegularValue 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ) (datum n).morseFunction cutoff
  setOf_morseFunction_lt_cutoff : ∀ n, {q | (datum n).morseFunction q < cutoff} =
    (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 cutoff
  /-- The direct map data along the maps repeating the base vertex. -/
  directMapDatum : ∀ n, (datum n).DirectMapDatum (datum (n + 1))
    (repeatFirstVertexHomotopy hr sqrt_two_mul_cutoff_lt n (pathComponent γ₀))

namespace FreeLoopDGMorseSystem

variable {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {k : Type} [CommRing k] [Subsingleton kˣ]
  {γ₀ : MooreFreeLoopSpace M}

variable (hr k γ₀) in
/-- **DG Morse systems for the free loop space exist** on every closed Riemannian manifold, for
every radius `r` at which the tangent balls are normal domains and every free loop `γ₀`, with
coefficients in a ring whose only unit is `1`, such as `ZMod 2`. -/
protected theorem nonempty : Nonempty (FreeLoopDGMorseSystem hr k γ₀) := by
  have hr₀ : 0 < r := by simpa using (hr γ₀.basepoint).zero_mem
  obtain ⟨c, hc, hcr, h⟩ := exists_forall_exists_dgMorseRegionDatum_freeLoopRegion hr k γ₀
    (a := 0) (b := r ^ 2 / 2) (by positivity) (by linarith)
  choose D hreg hlt _ using h
  have hS : ∀ γ ∈ pathComponent γ₀, pathComponent γ ⊆ pathComponent γ₀ :=
    fun γ hγ ↦ (pathComponent_congr hγ).subset
  have hT (n : ℕ) : Nonempty ((D n).DirectMapDatum (D (n + 1))
      (repeatFirstVertexHomotopy hr hcr n (pathComponent γ₀))) :=
    DGMorseRegionDatum.nonempty_directMapDatum (D n) (D (n + 1)) (isOpen_freeLoopRegion hr hcr hS)
      (fun _ hx ↦ (hreg (n + 1)).mfderiv_ne_zero (apply_eq_of_mem_frontier_freeLoopRegion hr hcr hS
        (D (n + 1)).isMorse.contMDiff.continuous (hlt (n + 1)) hx))
      (contMDiff_repeatFirstVertex I M n) _ _
  exact ⟨⟨c, hc.1, hcr, D, hreg, hlt, fun n ↦ (hT n).some⟩⟩

variable (S : FreeLoopDGMorseSystem hr k γ₀)

/-- **No critical point lies on the frontier of a finite approximation**: the Morse function of the
DG Morse datum of the region with `n + 1` vertices has nonzero derivative on its frontier, which
lies on the regular level `cutoff`. This is the frontier hypothesis of
`TauCeti.DGMorseRegionDatum.nonempty_directMapDatum` for direct maps into `S.datum n`. -/
theorem mfderiv_ne_zero_of_mem_frontier (n : ℕ) {q : VertexManifold I M n}
    (hq : q ∈ frontier (freeLoopRegion hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀))) :
    mfderiv 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ) (S.datum n).morseFunction q ≠ 0 :=
  (S.isRegularValue_cutoff n).mfderiv_ne_zero <|
    apply_eq_of_mem_frontier_freeLoopRegion hr S.sqrt_two_mul_cutoff_lt
      (fun _ hγ ↦ (pathComponent_congr hγ).subset) (S.datum n).isMorse.contMDiff.continuous
      (S.setOf_morseFunction_lt_cutoff n) hq

open scoped Classical in
/-- **The direct system of a DG Morse system for the free loop space**: the continuation system over
`ℕ` of the Barraud–Cornea cocycles of its DG Morse data and of the direct cocycles along the maps
repeating the base vertex. -/
abbrev directSystem :
    ContinuationSystem (R := k) (A := loopChainAlgebra (MooreFreeLoopSpace M) γ₀ k)
      (cubicalChainGrading (MooreLoopSpace (MooreFreeLoopSpace M) γ₀) k)
      (cubicalChainDifferential (MooreLoopSpace (MooreFreeLoopSpace M) γ₀) k)
      (loopChain_isDGAlgebra (MooreFreeLoopSpace M) γ₀ k) ℕ :=
  DGMorseRegionDatum.directSystem S.datum S.directMapDatum

/-- **The DG Morse homology of the free loop space** in degree `p`, defined by a DG Morse system
over the component of `γ₀`, as a functor of the DG local system `𝓕` on `(𝓛M, γ₀)`: the direct
limit, over the number of vertices, of the homology of the DG Morse complexes of the finite
approximations. These complexes are graded cohomologically, so that their homology in degree `p` is
their cohomology in degree `-p`. The body is exposed, so that the maps `toHomology` can be
identified with the inclusions into the direct limit. -/
@[expose] def homologyFunctor (p : ℤ) :
    DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k ⥤ ModuleCat.{uM} k :=
  S.directSystem.directLimitFunctor.{0, 0, 0, uM} (-p)

/-- The DG Morse homology of the free loop space is the direct limit of the cohomology of the direct
system. -/
theorem homologyFunctor_def (p : ℤ) :
    S.homologyFunctor.{uM} p = S.directSystem.directLimitFunctor.{0, 0, 0, uM} (-p) :=
  (rfl)

open scoped Classical in
/-- **The map from a finite approximation**: the natural map from the homology of the DG Morse
complex of the region with `n + 1` vertices to the DG Morse homology of the free loop space. -/
def toHomology (n : ℕ) (p : ℤ) :
    (S.datum n).complexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ (-p) ⟶
      S.homologyFunctor p where
  app 𝓕 := colimit.ι (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)) n
  naturality 𝓕 𝓖 f := by
    have h := S.directSystem.ι_directLimitFunctor_map (-p) f n
    rw [ContinuationSystem.homologyFunctorMap_app] at h
    -- `h` is the naturality square, with the DG Morse complexes of `S.datum n` written as the
    -- twisted complexes of the cocycle `S.directSystem.m n` and the DG Morse homology functor
    -- unfolded to `directLimitFunctor`; both agree by definition.
    exact h.symm

open scoped Classical in
/-- The map from a finite approximation at a DG local system is the inclusion of the homology of
the approximation into the direct limit. -/
theorem toHomology_app (n : ℕ) (p : ℤ) (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) :
    (S.toHomology n p).app 𝓕 =
      colimit.ι (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)) n :=
  (rfl)

open scoped Classical in
/-- The maps from the finite approximations are compatible with the transition maps of the direct
system. -/
@[reassoc]
theorem directSystem_homologyFunctor_map_comp_toHomology {n m : ℕ} (h : n ≤ m) (p : ℤ)
    (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) :
    (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)).map (homOfLE h) ≫
        (S.toHomology m p).app 𝓕 = (S.toHomology n p).app 𝓕 := by
  rw [toHomology_app, toHomology_app]
  exact colimit.w (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)) (homOfLE h)

open scoped Classical in
/-- The maps from the finite approximations are compatible with the direct maps along the maps
repeating the base vertex. -/
@[reassoc]
theorem homologyMap_hom_comp_toHomology (n : ℕ) (p : ℤ)
    (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) :
    HomologicalComplex.homologyMap ((S.directMapDatum n).hom.app 𝓕) (-p) ≫
        (S.toHomology (n + 1) p).app 𝓕 = (S.toHomology n p).app 𝓕 := by
  rw [← DGMorseRegionDatum.directSystem_homologyFunctor_map_le_succ]
  exact S.directSystem_homologyFunctor_map_comp_toHomology n.le_succ p 𝓕

/-- **Every class of the DG Morse homology of the free loop space comes from a finite
approximation.** -/
theorem exists_toHomology_eq {p : ℤ} {𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k}
    (x : (S.homologyFunctor p).obj 𝓕) : ∃ n y, (S.toHomology n p).app 𝓕 y = x := by
  simp_rw [toHomology_app]
  -- `homologyFunctor` unfolds to the direct limit, so that `x` is an element of the colimit of
  -- `S.directSystem.homologyFunctor`, and the homologies of the DG Morse complexes of `S.datum n`
  -- are the objects of this diagram by definition.
  exact TauCeti.ModuleCat.colimit_exists_rep x

section DirectLimit

variable {p : ℤ} {𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k}

open scoped Classical in
/-- **The universal property of the DG Morse homology of the free loop space**: maps to a module
`N` from the homologies of the DG Morse complexes of the finite approximations, compatible with the
direct maps, induce a map from the DG Morse homology to `N`. -/
def desc {N : ModuleCat.{uM} k} (f : ∀ n, ((S.datum n).complexFunctor.obj 𝓕).homology (-p) ⟶ N)
    (hf : ∀ n,
      HomologicalComplex.homologyMap ((S.directMapDatum n).hom.app 𝓕) (-p) ≫ f (n + 1) = f n) :
    (S.homologyFunctor p).obj 𝓕 ⟶ N :=
  colimit.desc (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p))
    { pt := N
      ι := NatTrans.ofSequence f fun n ↦ by
        have h := hf n
        rw [← DGMorseRegionDatum.directSystem_homologyFunctor_map_le_succ] at h
        -- `h` is the naturality square at `n`, with the homologies of the DG Morse complexes of
        -- `S.datum n` written as the objects of the direct system, which they are by definition.
        exact h.trans (Category.comp_id _).symm }

open scoped Classical in
/-- The map induced by compatible maps out of the homologies of the finite approximations restricts
to each of them. -/
@[reassoc (attr := simp)]
theorem toHomology_desc {N : ModuleCat.{uM} k}
    (f : ∀ n, ((S.datum n).complexFunctor.obj 𝓕).homology (-p) ⟶ N)
    (hf : ∀ n,
      HomologicalComplex.homologyMap ((S.directMapDatum n).hom.app 𝓕) (-p) ≫ f (n + 1) = f n)
    (n : ℕ) : (S.toHomology n p).app 𝓕 ≫ S.desc f hf = f n := by
  rw [toHomology_app]
  -- `desc` unfolds to `colimit.desc` of the cocone whose maps are the `f n`.
  exact colimit.ι_desc _ n

/-- **Maps out of the DG Morse homology of the free loop space are determined by the finite
approximations**: two maps agree if they agree after every map `toHomology n p`. -/
theorem hom_ext {N : ModuleCat.{uM} k} {g h : (S.homologyFunctor p).obj 𝓕 ⟶ N}
    (H : ∀ n, (S.toHomology n p).app 𝓕 ≫ g = (S.toHomology n p).app 𝓕 ≫ h) : g = h :=
  -- By `toHomology_app`, `H` is the hypothesis of `colimit.hom_ext`, up to unfolding
  -- `homologyFunctor` to the direct limit.
  colimit.hom_ext H

open scoped Classical in
/-- **A class of a finite approximation vanishes in the DG Morse homology of the free loop space**
exactly when it vanishes in a later approximation, under the transition map of the direct system. -/
theorem toHomology_app_eq_zero_iff {n : ℕ} (y : ((S.datum n).complexFunctor.obj 𝓕).homology (-p)) :
    (S.toHomology n p).app 𝓕 y = 0 ↔ ∃ m, ∃ h : n ≤ m,
      (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)).map (homOfLE h) y = 0 := by
  set F := S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)
  -- The forgetful functor preserves the colimits of sequences in every universe, as it does for
  -- abelian groups. The instance is supplied by hand, as instance search gets stuck on universe
  -- constraints.
  have : PreservesColimitsOfShape ℕ (forget (ModuleCat.{uM} k)) :=
    inferInstanceAs (PreservesColimitsOfShape ℕ
      (forget₂ (ModuleCat.{uM} k) AddCommGrpCat ⋙ forget AddCommGrpCat))
  have key (z : F.obj n) :
      colimit.ι F n z = 0 ↔ ∃ m, ∃ h : n ≤ m, F.map (homOfLE h) z = 0 := by
    constructor
    · intro hz
      obtain ⟨m, g, hg⟩ := TauCeti.ModuleCat.colimit_rep_eq_zero z hz
      exact ⟨m, leOfHom g, hg⟩
    · rintro ⟨m, h, hz⟩
      -- By `toHomology_app`, the goal is `(S.toHomology n p).app 𝓕 z = 0`, and `z` is mapped to
      -- `0` by the transition map, through which `(S.toHomology n p).app 𝓕` factors.
      exact (ConcreteCategory.congr_hom
        (S.directSystem_homologyFunctor_map_comp_toHomology h p 𝓕) z).symm.trans
          ((congrArg (fun w ↦ (S.toHomology m p).app 𝓕 w) hz).trans (map_zero _))
  -- By `toHomology_app`, this is `key y`: the homology of the DG Morse complex of `S.datum n` is
  -- the object `F.obj n` of the direct system by definition, but `rw` cannot retype `y`.
  exact key y

end DirectLimit

/-! ### Independence of the direct map data -/

section Independence

open scoped Classical in
/-- **The direct maps between the finite approximations do not depend on the direct map data**: any
direct map datum `T` along the map repeating the base vertex induces the same map in homology as the
one recorded in the DG Morse system. -/
theorem homologyMap_hom_app_eq (n : ℕ) (T : (S.datum n).DirectMapDatum (S.datum (n + 1))
      (repeatFirstVertexHomotopy hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀)))
    (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) (p : ℤ) :
    HomologicalComplex.homologyMap ((S.directMapDatum n).hom.app 𝓕) p =
      HomologicalComplex.homologyMap (T.hom.app 𝓕) p :=
  (S.directMapDatum n).homologyMap_hom_app_eq T
    (isOpen_freeLoopRegion hr S.sqrt_two_mul_cutoff_lt fun _ hγ ↦ (pathComponent_congr hγ).subset)
    (fun _ ↦ S.mfderiv_ne_zero_of_mem_frontier (n + 1)) 𝓕 p

variable (T : ∀ n, (S.datum n).DirectMapDatum (S.datum (n + 1))
  (repeatFirstVertexHomotopy hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀)))

/-- The DG Morse system with the same cut-off and DG Morse data as `S`, and with other direct map
data `T`. -/
abbrev withDirectMapDatum : FreeLoopDGMorseSystem hr k γ₀ := { S with directMapDatum := T }

open scoped Classical in
/-- **The DG Morse homology of the free loop space does not depend on the direct map data**: the
canonical isomorphism, natural in the DG local system, between the DG Morse homologies of two DG
Morse systems with the same cut-off and the same DG Morse data. It is compatible with the maps from
the finite approximations
(`toHomology_app_comp_homologyFunctorIsoWithDirectMapDatum_hom_app`), which determines it. -/
def homologyFunctorIsoWithDirectMapDatum (p : ℤ) :
    S.homologyFunctor.{uM} p ≅ (S.withDirectMapDatum T).homologyFunctor p :=
  NatIso.ofComponents
    (fun 𝓕 ↦
      { hom := S.desc (fun n ↦ ((S.withDirectMapDatum T).toHomology n p).app 𝓕) fun n ↦ by
          rw [S.homologyMap_hom_app_eq n (T n)]
          exact (S.withDirectMapDatum T).homologyMap_hom_comp_toHomology n p 𝓕
        inv := (S.withDirectMapDatum T).desc (fun n ↦ (S.toHomology n p).app 𝓕) fun n ↦ by
          rw [← S.homologyMap_hom_app_eq n (T n)]
          exact S.homologyMap_hom_comp_toHomology n p 𝓕
        hom_inv_id := S.hom_ext fun n ↦ by simp
        inv_hom_id := (S.withDirectMapDatum T).hom_ext fun n ↦ by simp })
    fun {𝓕 𝓖} f ↦ S.hom_ext fun n ↦ by
      rw [← (S.toHomology n p).naturality_assoc, toHomology_desc, toHomology_desc_assoc]
      exact ((S.withDirectMapDatum T).toHomology n p).naturality f

open scoped Classical in
/-- The isomorphism between the DG Morse homologies for two choices of direct map data is compatible
with the maps from the finite approximations. -/
@[reassoc (attr := simp)]
theorem toHomology_app_comp_homologyFunctorIsoWithDirectMapDatum_hom_app (n : ℕ) (p : ℤ)
    (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) :
    (S.toHomology n p).app 𝓕 ≫ (S.homologyFunctorIsoWithDirectMapDatum T p).hom.app 𝓕 =
      ((S.withDirectMapDatum T).toHomology n p).app 𝓕 := by
  simp [homologyFunctorIsoWithDirectMapDatum]

open scoped Classical in
/-- The inverse of the isomorphism between the DG Morse homologies for two choices of direct map
data is compatible with the maps from the finite approximations. -/
@[reassoc (attr := simp)]
theorem toHomology_app_comp_homologyFunctorIsoWithDirectMapDatum_inv_app (n : ℕ) (p : ℤ)
    (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) :
    ((S.withDirectMapDatum T).toHomology n p).app 𝓕 ≫
        (S.homologyFunctorIsoWithDirectMapDatum T p).inv.app 𝓕 = (S.toHomology n p).app 𝓕 := by
  simp [homologyFunctorIsoWithDirectMapDatum]

end Independence

/-- **Invariance under quasi-isomorphisms**: a quasi-isomorphism of DG local systems on the free
loop space induces an isomorphism of the DG Morse homologies. -/
theorem isIso_homologyFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k}
    {f : 𝓕 ⟶ 𝓖} (hf : DGRightModuleCat.IsQuasiIso f) (p : ℤ) :
    IsIso ((S.homologyFunctor p).map f) := by
  rw [homologyFunctor_def]
  exact S.directSystem.isIso_directLimitFunctor_map hf (-p)

end FreeLoopDGMorseSystem

end TauCeti.Manifold
