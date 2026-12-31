/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ReducedHomology
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit.Fibration
public import TauCeti.Topology.MappingSpace.Sphere.Moore.FreeLoop
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel

/-!
# The constant loops in the DG Morse homology of the free loop space

Let `M` be a closed connected Riemannian manifold, `x₀` a point of `M`, `⋆` the constant loop at
`x₀`, and `𝓕 = C_*(Ω𝓛M)` the DG local system at `⋆` of the inclusion of `⋆` into the free loop space
`𝓛M`. A DG Morse system `S` for the component `𝓛₀M` of `⋆`
(`TauCeti.Manifold.FreeLoopDGMorseSystem`) computes the DG Morse homology `H_*(𝓛₀M; 𝓕)` as the
direct limit of the DG Morse homologies of the finite approximations `W₀ → W₁ → ⋯` by closed broken
geodesics. Such a system exists (`TauCeti.Manifold.FreeLoopDGMorseSystem.nonempty`). This file
identifies the map from the first of them with the map

`i_* : H_*(M; i^* 𝓕) → H_*(𝓛₀M; 𝓕)`

of the constant loops `i : M → 𝓛₀M`, and computes its kernel.

* A closed broken geodesic with one vertex is constant. So `W₀` is all of `M`, and its map to `𝓛M`
  is `i` (`TauCeti.Manifold.freeLoopRegionZeroHomeomorph`,
  `TauCeti.Manifold.constMap_comp_freeLoopRegionZeroHomeomorph`). The datum `S.datum 0` is thus a DG
  Morse datum on `M` which computes `H_*(M; i^* 𝓕)`, and `i_*` is `S.toHomology 0`.
* By the fibration theorem `H_*(M; i^* 𝓕)` is the homology of the homotopy pullback of `i` and `⋆`,
  which is the homology of the double loop space `Ω²M`. Also `H_*(𝓛₀M; 𝓕)` is the homology of a
  point, and `i_*` is the map induced by `Ω²M → pt`.
* So the kernel of `i_*` is the reduced homology of `Ω²M`. In degree zero it is free on the
  nontrivial elements of `π₂(M, x₀)`. Over `ℤ/2` it is nonzero if `π₂(M, x₀)` is nontrivial or
  squaring is not onto some `π_{ℓ+3}(M, x₀)`.

This is the computation in the proof of Proposition 5.11 of Barraud, Damian, Humilière and Oancea,
in the form of their definition of the DG Morse homology of `𝓛₀M` as a direct limit. For a Brown
model of `𝓛₀M` instead of this direct limit, it is
`TauCeti.IsAdaptedPseudoGradient.kernelHomologyMapDGMorseConstContractibleLoopIso`. As for DG Morse
systems, the coefficients are in a ring whose only unit is `1`, such as `ZMod 2`.

## Main definitions

* `TauCeti.Manifold.freeLoopRegionZeroHomeomorph`: the region with one vertex is `M`.

In the namespace `TauCeti.Manifold.FreeLoopDGMorseSystem`:

* `stageZeroHomologyIso`: `H_m(M; i^* 𝓕) ≅ H_m(Ω²M)`.
* `kernelToHomologyZeroIso`: `ker i_* ≅ H~_m(Ω²M)`.
* `kernelToHomologyZeroDegreeZeroLinearEquiv`: in degree zero,
  `ker i_* ≃ₗ[k] ({a : π₂(M, x₀) // a ≠ 1} →₀ k)`.

## Main results

In the namespace `TauCeti.Manifold.FreeLoopDGMorseSystem`:

* `toHomology_zero_app_comp_fibrationHomologyMap`: `i_*` is the map induced by `Ω²M → pt`.
* `isZero_homologyFunctor_obj_const_succ`: `H_*(𝓛₀M; 𝓕)` vanishes in positive degrees.
* `exists_ne_zero_toHomology_zero_app_eq_zero_zmod_two`: over `ℤ/2`, the kernel of `i_*` is nonzero
  if `π₂(M)` is nontrivial or squaring is not onto some `π_{ℓ+3}(M)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 7.2.1 and
  Propositions 13.2.3 and 13.2.5.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Limits HomologicalComplex Metric Set
open scoped ContDiff Manifold Topology Topology.Homotopy

namespace TauCeti.Manifold

/-! ### The region with one vertex -/

section Region

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {c : ℝ} (hc : √(2 * c) < r) {S : Set (MooreFreeLoopSpace M)}

/-- **The closed broken geodesic with one vertex is constant.** -/
theorem freeLoopRegionMap_zero_apply (q : freeLoopRegion hr hc 0 S) :
    freeLoopRegionMap hr hc 0 S q =
      .const ((BoundarylessModel.homeomorph _ _).symm q.val 0) := by
  have hr₀ : 0 < r := (Real.sqrt_nonneg _).trans_lt hc
  have key (p : Fin 1 → M) (h) : brokenGeodesicLoop hr 0 p h = .const (p 0) := by
    obtain ⟨x, rfl⟩ : ∃ x, p = fun _ ↦ x :=
      ⟨p 0, funext fun i ↦ congrArg p (Subsingleton.elim i 0)⟩
    exact brokenGeodesicLoop_const hr 0 x h
  rw [freeLoopRegionMap_apply_eq_brokenGeodesicLoop hr hc q fun i ↦ by
    rwa [Subsingleton.elim (α := Fin 1) (i - 1) i, dist_self], key]

/-- **The region with one vertex is everything**: for a positive cut-off, if `S` contains the
constant loops, then every tuple of one vertex lies in the region over `S`. -/
theorem freeLoopRegion_zero (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) :
    freeLoopRegion hr hc 0 S = univ := by
  refine eq_univ_of_forall fun q ↦ ?_
  have hq : (BoundarylessModel.homeomorph _ _).symm q ∈
      cyclicDiscreteEnergyStrictSublevel 1 c := by
    convert const_mem_cyclicDiscreteEnergyStrictSublevel 1 hc₀
      ((BoundarylessModel.homeomorph _ _).symm q 0) using 1
    exact funext fun i ↦ congrArg _ (Subsingleton.elim (α := Fin 1) i 0)
  have hu : q ∈ freeLoopRegion hr hc 0 univ := by rwa [freeLoopRegion_univ]
  refine (mem_freeLoopRegion hr hc).2 ⟨hq, ?_⟩
  rw [← freeLoopRegionMap_apply hr hc ⟨q, hu⟩ hq, freeLoopRegionMap_zero_apply]
  exact hS _

/-- **The region with one vertex is `M`**, for a positive cut-off and a set `S` of loops which
contains the constant loops. -/
def freeLoopRegionZeroHomeomorph (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) :
    freeLoopRegion hr hc 0 S ≃ₜ M :=
  ((Homeomorph.setCongr (freeLoopRegion_zero hr hc hc₀ hS)).trans (Homeomorph.Set.univ _)).trans
    ((BoundarylessModel.homeomorph _ _).symm.trans (Homeomorph.funUnique (Fin 1) M))

@[simp]
theorem freeLoopRegionZeroHomeomorph_apply (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S)
    (q : freeLoopRegion hr hc 0 S) :
    freeLoopRegionZeroHomeomorph hr hc hc₀ hS q =
      (BoundarylessModel.homeomorph _ _).symm q.val 0 :=
  (rfl)

/-- The point `x` of `M` corresponds to the tuple with the one vertex `x`. -/
@[simp]
theorem coe_freeLoopRegionZeroHomeomorph_symm_apply (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) (x : M) :
    ((freeLoopRegionZeroHomeomorph hr hc hc₀ hS).symm x).val =
      BoundarylessModel.homeomorph _ _ fun _ ↦ x :=
  (rfl)

/-- Under the identification of the region with one vertex with `M`, the closed broken geodesic map
is the inclusion of the constant loops. -/
theorem constMap_comp_freeLoopRegionZeroHomeomorph (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) :
    (MooreFreeLoopSpace.constMap M).comp
        (freeLoopRegionZeroHomeomorph hr hc hc₀ hS).toContinuousMap =
      freeLoopRegionMap hr hc 0 S :=
  ContinuousMap.ext fun q ↦ by simp [freeLoopRegionMap_zero_apply]

end Region

namespace FreeLoopDGMorseSystem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {k : Type} [CommRing k] [Subsingleton kˣ]

/-! ### The coefficients in the chains on the based loops of the free loop space -/

section Point

variable {γ₀ : MooreFreeLoopSpace M} (S : FreeLoopDGMorseSystem hr k γ₀) (m : ℕ)

/-- The DG Morse homology of the free loop space with coefficients in the DG local system of the
inclusion of `γ₀` is the singular homology of a point, by the fibration theorem. -/
private def pointSingularHomologyIso :
    (S.homologyFunctor m).obj (fibrationLocalSystem k (.const Unit γ₀) γ₀) ≅
      ((singularChains k).obj (TopCat.of Unit)).homology m :=
  have := S.isIso_fibrationHomologyMap (p := .const Unit γ₀) m fun _ ↦ mem_pathComponent_self _
  asIso (S.fibrationHomologyMap (.const Unit γ₀) m) ≪≫
    (singularCubicalHomologyIso k (TopCat.of Unit) m).symm

/-- **The DG Morse homology of the free loop space with coefficients in the chains on its based
loops vanishes in positive degrees**: it is the homology of a point. -/
theorem isZero_homologyFunctor_obj_const_succ :
    IsZero ((S.homologyFunctor (m + 1 : ℕ)).obj (fibrationLocalSystem k (.const Unit γ₀) γ₀)) :=
  (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) (TopCat.of Unit)
    m.succ_ne_zero).of_iso (S.pointSingularHomologyIso (m + 1))

end Point

/-! ### The direct map of the constant loops -/

variable [PathConnectedSpace M] {x₀ : M} (S : FreeLoopDGMorseSystem hr k (.const x₀)) (m : ℕ)

/-- **From the homotopy pullback at the stage with one vertex to the double loop space.** The closed
broken geodesics with one vertex are the constant loops, so a point of the homotopy pullback of the
constant loop at `x₀` along them is a Moore path of free loops from this loop to a constant loop.
The map reads it as a path of loops parametrized by the circle
(`TauCeti.MooreFreeLoopSpace.constMapPullbackToBasedPaths`), which it sends to a double loop by
`TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`. -/
def stageZeroPullbackMap :
    C(MooreReplacementPullback (.const Unit (MooreFreeLoopSpace.const x₀))
      (freeLoopRegionMap hr S.sqrt_two_mul_cutoff_lt 0
        (pathComponent (MooreFreeLoopSpace.const x₀))),
      Ω (Ω M x₀) (Path.refl x₀)) :=
  ((basedConstContractibleMoorePathsHomotopyEquiv M x₀).toFun.comp
    (MooreFreeLoopSpace.constMapPullbackToBasedPaths M x₀)).comp
      (MooreReplacementPullback.squareMap (.id Unit) (.id (MooreFreeLoopSpace M))
        (freeLoopRegionZeroHomeomorph hr S.sqrt_two_mul_cutoff_lt S.cutoff_pos
          (MooreFreeLoopSpace.const_mem_pathComponent_const x₀)).toContinuousMap
        (ContinuousMap.id_comp _).symm
        (constMap_comp_freeLoopRegionZeroHomeomorph hr _ S.cutoff_pos
          (MooreFreeLoopSpace.const_mem_pathComponent_const x₀)))

/-- The map `stageZeroPullbackMap` replaces a tuple of one vertex by its vertex, then compares paths
of Moore loops with paths of circle loops, and these with double loops. -/
theorem stageZeroPullbackMap_apply
    (y : MooreReplacementPullback (.const Unit (MooreFreeLoopSpace.const x₀))
      (freeLoopRegionMap hr S.sqrt_two_mul_cutoff_lt 0
        (pathComponent (MooreFreeLoopSpace.const x₀)))) :
    S.stageZeroPullbackMap y = basedConstContractibleMoorePathsHomotopyEquiv M x₀
      (MooreFreeLoopSpace.constMapPullbackToBasedPaths M x₀
        (MooreReplacementPullback.squareMap (.id Unit) (.id (MooreFreeLoopSpace M))
          (freeLoopRegionZeroHomeomorph hr S.sqrt_two_mul_cutoff_lt S.cutoff_pos
            (MooreFreeLoopSpace.const_mem_pathComponent_const x₀)).toContinuousMap
          (ContinuousMap.id_comp _).symm
          (constMap_comp_freeLoopRegionZeroHomeomorph hr _ S.cutoff_pos
            (MooreFreeLoopSpace.const_mem_pathComponent_const x₀)) y)) :=
  (rfl)

/-- The homotopy pullback of the constant loop at `x₀` along the closed broken geodesics with one
vertex is weakly homotopy equivalent to the double loop space of `M`. -/
theorem isWeakHomotopyEquivalence_stageZeroPullbackMap :
    S.stageZeroPullbackMap.IsWeakHomotopyEquivalence :=
  ((basedConstContractibleMoorePathsHomotopyEquiv M x₀).isWeakHomotopyEquivalence.comp
    (MooreFreeLoopSpace.isWeakHomotopyEquivalence_constMapPullbackToBasedPaths M x₀)).comp
      (MooreReplacementPullback.isWeakHomotopyEquivalence_squareMap .id .id
        (Homeomorph.isWeakHomotopyEquivalence _) _ _)

open scoped Classical in
/-- **The DG Morse homology of the constant loops is the homology of the double loop space**,
`H_m(M; i^* 𝓕) ≅ H_m(Ω²M)`. The left-hand side is the DG Morse homology of the finite approximation
with one vertex, which is `M`, mapped to the free loops by the constant loops `i`. The coefficients
`𝓕` are the chains on the based loops of the free loop space at the constant loop at `x₀`, as the DG
local system of the inclusion of this loop. -/
def stageZeroHomologyIso :
    ((S.datum 0).complexFunctor.obj (fibrationLocalSystem k
        (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀))).homology (-m) ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of (Ω (Ω M x₀) (Path.refl x₀)))).homology m :=
  have := S.isIso_homotopyPullbackHomologyMap (.const Unit (MooreFreeLoopSpace.const x₀)) m 0
  have :=
    S.isWeakHomotopyEquivalence_stageZeroPullbackMap.quasiIso_normalizedCubicalChainComplex_map k
  asIso ((S.datum 0).latourCellChains.homotopyPullbackHomologyMap
      (.const Unit (MooreFreeLoopSpace.const x₀)) m ≫
    homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom S.stageZeroPullbackMap)) m)

open scoped Classical in
/-- The isomorphism `stageZeroHomologyIso` is the comparison of the DG Morse datum with the homotopy
pullback along the constant loops, followed by the map to the double loop space. -/
theorem stageZeroHomologyIso_hom :
    (S.stageZeroHomologyIso m).hom =
      (S.datum 0).latourCellChains.homotopyPullbackHomologyMap
          (.const Unit (MooreFreeLoopSpace.const x₀)) m ≫
        homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom S.stageZeroPullbackMap)) m :=
  (rfl)

open scoped Classical in
/-- **The direct map of the constant loops is the map from the double loop space to a point.** Under
the isomorphism `H_m(M; i^* 𝓕) ≅ H_m(Ω²M)` (`stageZeroHomologyIso`) and the fibration comparison
`H_m(𝓛₀M; 𝓕) → H_m(pt)`, an isomorphism by `isIso_fibrationHomologyMap`, the map `i_*` from the
finite approximation with one vertex to the DG Morse homology of the free loop space is the map
induced by `Ω²M → pt`. -/
@[reassoc]
theorem toHomology_zero_app_comp_fibrationHomologyMap :
    (S.toHomology 0 m).app
          (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) ≫
        S.fibrationHomologyMap (.const Unit (MooreFreeLoopSpace.const x₀)) m =
      (S.stageZeroHomologyIso m).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ()))) m := by
  rw [toHomology_app_fibrationHomologyMap, stageZeroHomologyIso_hom, Category.assoc,
    ← homologyMap_comp, ← Functor.map_comp]
  -- The two sides differ only in their map to `Unit`, and any two such maps are equal.
  exact congrArg (fun f ↦ _ ≫ homologyMap ((normalizedCubicalChainComplex k).map f) m)
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))

open scoped Classical in
/-- The direct map of the constant loops is the map from the double loop space to a point, in
singular homology. -/
private theorem toHomology_zero_app_comp_pointSingularHomologyIso_hom :
    (S.toHomology 0 m).app
        (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) ≫
          (S.pointSingularHomologyIso m).hom =
      (S.stageZeroHomologyIso m ≪≫ (singularCubicalHomologyIso k _ m).symm).hom ≫
        homologyMap ((singularChains k).map
          (TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ()))) m := by
  simp only [pointSingularHomologyIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    singularCubicalHomologyIso_inv, toHomology_zero_app_comp_fibrationHomologyMap_assoc,
    Category.assoc, ← homologyMap_comp, NatTrans.naturality]

open scoped Classical in
/-- **The kernel of the direct map of the constant loops is the reduced homology of the double loop
space** (Barraud–Damian–Humilière–Oancea, in the proof of their Proposition 5.11): the kernel of
`i_* : H_m(M; i^* 𝓕) → H_m(𝓛₀M; 𝓕)`, the map from the finite approximation with one vertex to the DG
Morse homology of the free loop space, is `H~_m(Ω²M; k)`. -/
def kernelToHomologyZeroIso :
    kernel ((S.toHomology 0 m).app
        (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀))) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of k k) m).obj
        (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) :=
  -- The map induced on singular homology is, by definition, the map induced on the homology of the
  -- singular chains.
  kernel.mapIso _ (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).map
      (TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ())))
      (S.stageZeroHomologyIso m ≪≫ (singularCubicalHomologyIso k _ m).symm)
      (S.pointSingularHomologyIso m)
      (S.toHomology_zero_app_comp_pointSingularHomologyIso_hom m) ≪≫
    (limit.isLimit _).conePointUniqueUpToIso
      (isLimitReducedSingularHomologyιOfContractibleSpace (ModuleCat.of k k) _ m)

open scoped Classical in
/-- The isomorphism `kernelToHomologyZeroIso` is the restriction of `stageZeroHomologyIso` to the
kernel, read in singular homology. -/
@[reassoc]
theorem kernelToHomologyZeroIso_hom_ι :
    (S.kernelToHomologyZeroIso m).hom ≫
        (reducedSingularHomologyι (ModuleCat.of k k) m).app
          (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) =
      kernel.ι _ ≫ (S.stageZeroHomologyIso m).hom ≫
        (singularCubicalHomologyIso k (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) m).inv := by
  rw [kernelToHomologyZeroIso, Iso.trans_hom, Category.assoc]
  -- The middle object is a kernel for the singular homology functor in one factor and for the
  -- singular chains in the other. They agree by definition only, so the steps are pasted as terms.
  refine (whisker_eq _ ((limit.isLimit _).conePointUniqueUpToIso_hom_comp
    (isLimitReducedSingularHomologyιOfContractibleSpace (ModuleCat.of k k) _ m)
      WalkingParallelPair.zero)).trans ?_
  exact kernel.lift_ι _ _ _

open scoped Classical in
/-- **The kernel of `i_*` in degree zero is free on the nontrivial elements of `π₂(M, x₀)`**: it is
the reduced homology `H~₀(Ω²M; k)`, the kernel of the augmentation `k[π₂(M, x₀)] → k`, with the
basis `[γ] - [1]` (`kernelToHomologyZeroDegreeZeroLinearEquiv_symm_single`). -/
def kernelToHomologyZeroDegreeZeroLinearEquiv :
    ↑(kernel ((S.toHomology 0 0).app
      (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)))) ≃ₗ[k]
        ({a : π_ 2 M x₀ // a ≠ 1} →₀ k) :=
  (S.kernelToHomologyZeroIso 0 ≪≫
    doubleLoopSpaceReducedHomology₀Iso (ModuleCat.of k k) x₀).toLinearEquiv.trans
      (ModuleCat.coprodLinearEquivFinsupp (ModuleCat.of k k) _)

open scoped Classical in
/-- The class of the kernel of `i_*` in degree zero given by the value `a` at the class of a
nontrivial double loop `γ` is, read in `H₀(Ω²M; k)` through `kernelToHomologyZeroIso`, the image of
`a` under the difference `[γ] - [1]` of the classes of the points `γ` and `1`. -/
theorem kernelToHomologyZeroDegreeZeroLinearEquiv_symm_single
    (γ : Ω (Ω M x₀) (Path.refl x₀)) (h : zerothHomotopyDoubleLoopSpaceEquiv x₀ (.mk γ) ≠ 1)
    (a : k) :
    (reducedSingularHomologyι (ModuleCat.of k k) 0).app (TopCat.of (Ω (Ω M x₀) (Path.refl x₀)))
        ((S.kernelToHomologyZeroIso 0).hom
          (S.kernelToHomologyZeroDegreeZeroLinearEquiv.symm (Finsupp.single ⟨_, h⟩ a))) =
      (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) γ -
        singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of (Ω (Ω M x₀) (Path.refl x₀)))
          (Path.refl (Path.refl x₀))).hom a := by
  rw [← ι_doubleLoopSpaceReducedHomology₀Iso_inv_ι (ModuleCat.of k k) x₀ γ h,
    kernelToHomologyZeroDegreeZeroLinearEquiv, LinearEquiv.symm_trans_apply,
    ModuleCat.coprodLinearEquivFinsupp_symm_single]
  simp

open scoped Classical in
/-- **The constant loops kill a nonzero class** of DG Morse homology, over `ℤ/2`: if `π₂(M, x₀)` is
nontrivial or squaring is not onto some `π_{ℓ+3}(M, x₀)`, then the kernel of
`i_* : H_m(M; i^* 𝓕) → H_m(𝓛₀M; 𝓕)` is nonzero in some degree. Here `H_*(𝓛₀M; 𝓕)` is the direct
limit of the DG Morse homologies of the finite approximations of the free loop space. -/
theorem exists_ne_zero_toHomology_zero_app_eq_zero_zmod_two
    (S : FreeLoopDGMorseSystem hr (ZMod 2) (.const x₀))
    (hM : Nontrivial (π_ 2 M x₀) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) M x₀ ↦ a ^ 2) :
    ∃ m : ℕ, ∃ z, (S.toHomology 0 m).app (fibrationLocalSystem (ZMod 2)
      (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) z = 0 ∧ z ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_nontrivial_reducedSingularHomology_zmod_two_doubleLoopSpace x₀ hM
  have := (S.kernelToHomologyZeroIso m).toLinearEquiv.toEquiv.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : ↑(kernel ((S.toHomology 0 m).app (fibrationLocalSystem (ZMod 2)
    (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)))))
  exact ⟨m, (kernel.ι ((S.toHomology 0 m).app _)).hom w,
    ConcreteCategory.congr_hom (kernel.condition _) w,
    (map_ne_zero_iff _ ((ModuleCat.mono_iff_injective (kernel.ι _)).1 inferInstance)).2 hw⟩

end FreeLoopDGMorseSystem

end TauCeti.Manifold
