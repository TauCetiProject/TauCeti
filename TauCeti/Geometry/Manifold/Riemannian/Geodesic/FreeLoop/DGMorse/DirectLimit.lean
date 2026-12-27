/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.Algebra.Category.Grp.FilteredColimits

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
a regular value of the Morse functions, so that no critical point lies on the frontier of `Wₙ₊₁`;
these are the hypotheses of the existence theorem for direct map data.

The independence of the homology of the DG Morse system, and its comparison with the homology of
`𝓛M` with coefficients in `𝓕`, are not proved here.

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseSystem`: DG Morse data on the finite approximations, with direct
  map data along `ιⁿ`.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.directSystem`: its continuation system over `ℕ`.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctor`: the DG Morse homology of the free loop
  space, as a functor of the DG local system.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology`: the map to it from the homology of the DG
  Morse complex of a finite approximation.

## Main results

* `TauCeti.Manifold.FreeLoopDGMorseSystem.nonempty`: existence.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyMap_hom_comp_toHomology`: compatibility of the
  maps `toHomology` with the direct maps.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.exists_toHomology_eq`: every class comes from a finite
  approximation.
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
  [IsRiemannianManifold I M] {r : ℝ}

/-- The constant homotopy from the broken geodesic map of the region with `n + 1` vertices over `S`
to the one with `n + 2` vertices, composed with the map repeating the base vertex. -/
def repeatFirstVertexHomotopy (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {c : ℝ}
    (hc : √(2 * c) < r) (n : ℕ) (S : Set (MooreFreeLoopSpace M)) :
    (freeLoopRegionMap hr hc n S).Homotopy ((freeLoopRegionMap hr hc (n + 1) S).comp
      ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S))) :=
  (ContinuousMap.Homotopy.refl _).cast rfl (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S).symm

/-- The homotopy `repeatFirstVertexHomotopy` is the broken geodesic map at every time. -/
@[simp]
theorem repeatFirstVertexHomotopy_apply (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {c : ℝ}
    (hc : √(2 * c) < r) (n : ℕ) (S : Set (MooreFreeLoopSpace M))
    (x : unitInterval × freeLoopRegion hr hc n S) :
    repeatFirstVertexHomotopy hr hc n S x = freeLoopRegionMap hr hc n S x.2 :=
  (rfl)

variable [CompactSpace M]

open scoped Classical in
/-- **A DG Morse system for the free loop space** of a closed Riemannian manifold `M`, over the path
component of a free loop `γ₀`, with coefficients in `k`: a positive cut-off `c` with `√(2c) < r`;
for every `n`, a DG Morse datum of the region of closed broken geodesics with `n + 1` vertices and
energy less than `c` in this component, whose Morse function has the energy carrier as strict
sublevel at `c`; and direct map data between consecutive ones, along the maps repeating the base
vertex.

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
  setOf_morseFunction_lt_cutoff : ∀ n, {q | (datum n).morseFunction q < cutoff} =
    (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 cutoff
  /-- The direct map data along the maps repeating the base vertex. -/
  directMapDatum : ∀ n, (datum n).DirectMapDatum (datum (n + 1)) _
    (repeatFirstVertexHomotopy hr sqrt_two_mul_cutoff_lt n (pathComponent γ₀))

namespace FreeLoopDGMorseSystem

variable {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {k : Type} [CommRing k] [Subsingleton kˣ]
  {γ₀ : MooreFreeLoopSpace M}

variable (hr k γ₀) in
/-- **DG Morse systems for the free loop space exist** on every closed Riemannian manifold, for
every radius `r` at which the tangent balls are normal domains and every free loop `γ₀`, with
coefficients in a ring whose only unit is `1`, such as `ZMod 2`. -/
protected theorem nonempty : Nonempty (FreeLoopDGMorseSystem hr k γ₀) := by
  classical
  have hr₀ : 0 < r := by simpa using (hr γ₀.basepoint).zero_mem
  obtain ⟨c, hc, hcr, h⟩ := exists_forall_exists_dgMorseRegionDatum_freeLoopRegion hr k γ₀
    (a := 0) (b := r ^ 2 / 2) (by positivity) (by linarith)
  choose D hreg hlt using h
  have hS : ∀ γ ∈ pathComponent γ₀, pathComponent γ ⊆ pathComponent γ₀ :=
    fun γ hγ ↦ (pathComponent_congr hγ).subset
  have hT (n : ℕ) : Nonempty ((D n).DirectMapDatum (D (n + 1)) _
      (repeatFirstVertexHomotopy hr hcr n (pathComponent γ₀))) :=
    DGMorseRegionDatum.nonempty_directMapDatum (D n) (D (n + 1)) (isOpen_freeLoopRegion hr hcr hS)
      (fun _ hx ↦ (hreg (n + 1)).mfderiv_ne_zero (apply_eq_of_mem_frontier_freeLoopRegion hr hcr hS
        (D (n + 1)).isMorse.contMDiff.continuous (hlt (n + 1)) hx))
      (contMDiff_repeatFirstVertex I M n) _ _
  exact ⟨⟨c, hc.1, hcr, D, hlt, fun n ↦ (hT n).some⟩⟩

variable (S : FreeLoopDGMorseSystem hr k γ₀)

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
their cohomology in degree `-p`. -/
def homologyFunctor (p : ℤ) :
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
    exact h.symm

open scoped Classical in
/-- The maps from the finite approximations are compatible with the direct maps along the maps
repeating the base vertex. -/
@[reassoc]
theorem homologyMap_hom_comp_toHomology (n : ℕ) (p : ℤ)
    (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) :
    HomologicalComplex.homologyMap ((S.directMapDatum n).hom.app 𝓕) (-p) ≫
        (S.toHomology (n + 1) p).app 𝓕 = (S.toHomology n p).app 𝓕 := by
  rw [← DGMorseRegionDatum.directSystem_homologyFunctor_map_le_succ]
  exact colimit.w (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)) (homOfLE n.le_succ)

/-- **Every class of the DG Morse homology of the free loop space comes from a finite
approximation.** -/
theorem exists_toHomology_eq {p : ℤ} {𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k}
    (x : (S.homologyFunctor p).obj 𝓕) : ∃ n y, (S.toHomology n p).app 𝓕 y = x :=
  -- The forgetful functor preserves the colimits of sequences in every universe, as it does for
  -- abelian groups. The instance is supplied by hand, as instance search gets stuck on universe
  -- constraints.
  have : PreservesColimitsOfShape ℕ (forget (ModuleCat.{uM} k)) :=
    inferInstanceAs (PreservesColimitsOfShape ℕ
      (forget₂ (ModuleCat.{uM} k) AddCommGrpCat ⋙ forget AddCommGrpCat))
  have : PreservesColimit (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p))
      (forget (ModuleCat.{uM} k)) := PreservesColimitsOfShape.preservesColimit
  Concrete.colimit_exists_rep (S.directSystem.homologyFunctor 𝓕.isDGRightModule (-p)) x

/-- **Invariance under quasi-isomorphisms**: a quasi-isomorphism of DG local systems on the free
loop space induces an isomorphism of the DG Morse homologies. -/
theorem isIso_homologyFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k}
    {f : 𝓕 ⟶ 𝓖} (hf : DGRightModuleCat.IsQuasiIso f) (p : ℤ) :
    IsIso ((S.homologyFunctor p).map f) :=
  S.directSystem.isIso_directLimitFunctor_map hf (-p)

end FreeLoopDGMorseSystem

end TauCeti.Manifold
