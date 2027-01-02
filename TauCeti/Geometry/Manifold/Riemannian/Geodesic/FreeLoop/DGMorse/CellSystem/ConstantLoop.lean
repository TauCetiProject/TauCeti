/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem.Fibration
public import TauCeti.Topology.MappingSpace.Sphere.Moore.FreeLoop

/-!
# The constant loops in the DG Morse homology of the free loop space

Let `M` be a closed connected Riemannian manifold, `x₀` a point of `M`, `⋆` the constant loop at
`x₀`, and `𝓕 = C_*(Ω𝓛M)` the DG local system at `⋆` of the inclusion of `⋆` into the free loop space
`𝓛M`, with coefficients in a commutative ring, such as `ℤ`. A DG Morse cell system `S` for the
component `𝓛₀M` of `⋆` (`TauCeti.Manifold.FreeLoopDGMorseCellSystem`) computes the DG Morse homology
`H_*(𝓛₀M; 𝓕)` as the direct limit of the DG Morse homologies of the finite approximations
`W₀ → W₁ → ⋯` by closed broken geodesics. Such a system exists
(`TauCeti.Manifold.exists_nonempty_freeLoopDGMorseCellSystem`). This file identifies the map from
the first of them with the map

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
  nontrivial elements of `π₂(M, x₀)`. Over `ℤ`, if `π₂(M, x₀), …, π_{n+2}(M, x₀)` vanish, it is
  `π_{n+3}(M, x₀)` in degree `n + 1`.
* Over `ℤ`, if the homotopy groups of `M` detect an integer `d`
  (`TauCeti.HomotopyGroupsDetectDegree`), then the kernel of `i_*` has a class which `d` does not
  kill. This is Proposition 5.11 of Barraud, Damian, Humilière and Oancea, for the DG Morse homology
  of `𝓛₀M` which they define as a direct limit. All the maps `i_*` are injective if and only if `M`
  is aspherical.

For a Brown model of `𝓛₀M` instead of this direct limit, the kernel is computed in
`TauCeti.Geometry.Manifold.Morse.DG.Fibration.ConstantLoop`. For a ring whose only unit is `1`, the
statements for the direct limit along counts of continuation trajectories are deduced in
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit.ConstantLoop`.

## Main definitions

In the namespace `TauCeti.Manifold.FreeLoopDGMorseCellSystem`:

* `stageZeroHomologyIso`: `H_m(M; i^* 𝓕) ≅ H_m(Ω²M)`.
* `kernelToHomologyZeroIso`: `ker i_* ≅ H~_m(Ω²M)`.
* `kernelToHomologyZeroDegreeZeroLinearEquiv`: in degree zero,
  `ker i_* ≃ₗ[k] ({a : π₂(M, x₀) // a ≠ 1} →₀ k)`.
* `kernelToHomologyZeroAddEquiv`: over `ℤ`, `π_{n+3}(M, x₀) ≃+ ker i_*` in degree `n + 1` if
  `π_{j+2}(M, x₀)` vanishes for `j ≤ n`.

## Main results

In the namespace `TauCeti.Manifold.FreeLoopDGMorseCellSystem`:

* `toHomology_zero_app_comp_fibrationHomologyMap`: `i_*` is the map induced by `Ω²M → pt`.
* `isZero_homologyFunctor_succ_obj_fibrationLocalSystem_const`: `H_*(𝓛₀M; 𝓕)` vanishes in positive
  degrees.
* `exists_zsmul_ne_zero_toHomology_zero_app_eq_zero`: over `ℤ`, the kernel of `i_*` is not killed by
  an integer which the homotopy groups of `M` detect.
* `isAspherical_iff_forall_injective_toHomology_zero_app`: over `ℤ`, all the maps `i_*` are
  injective if and only if `M` is aspherical.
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
open TauCeti.DGMorseRegionDatum.CellChains
open scoped ContDiff Manifold Topology Topology.Homotopy

namespace TauCeti.Manifold.FreeLoopDGMorseCellSystem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {c : ℝ} {hc : √(2 * c) < r}
  {k : Type} [CommRing k]

/-! ### The coefficients in the chains on the based loops of the free loop space -/

section Point

variable {γ₀ : MooreFreeLoopSpace M} (S : FreeLoopDGMorseCellSystem hr hc γ₀ k) (m : ℕ)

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
theorem isZero_homologyFunctor_succ_obj_fibrationLocalSystem_const :
    IsZero ((S.homologyFunctor (m + 1 : ℕ)).obj (fibrationLocalSystem k (.const Unit γ₀) γ₀)) := by
  refine IsZero.of_iso ?_ (S.pointSingularHomologyIso (m + 1))
  rw [← singularHomologyFunctor_obj_obj]
  exact isZero_singularHomologyFunctor_of_contractibleSpace _ _ m.succ_ne_zero

end Point

/-! ### The direct map of the constant loops -/

section ConstantLoop

variable [PathConnectedSpace M] {x₀ : M} (S : FreeLoopDGMorseCellSystem hr hc (.const x₀) k) (m : ℕ)

/-- **From the homotopy pullback at the stage with one vertex to the double loop space.** The closed
broken geodesics with one vertex are the constant loops, so a point of the homotopy pullback of the
constant loop at `x₀` along them is a Moore path of free loops from this loop to a constant loop.
The map reads it as a path of loops parametrized by the circle
(`TauCeti.MooreFreeLoopSpace.constMapPullbackToBasedPaths`), which it sends to a double loop by
`TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`. -/
def stageZeroPullbackMap :
    C(MooreReplacementPullback (.const Unit (MooreFreeLoopSpace.const x₀))
      (freeLoopRegionMap hr hc 0 (pathComponent (MooreFreeLoopSpace.const x₀))),
      Ω (Ω M x₀) (Path.refl x₀)) :=
  ((basedConstContractibleMoorePathsHomotopyEquiv M x₀).toFun.comp
    (MooreFreeLoopSpace.constMapPullbackToBasedPaths M x₀)).comp
      (MooreReplacementPullback.squareMap (.id Unit) (.id (MooreFreeLoopSpace M))
        (freeLoopRegionZeroHomeomorph hr hc S.cutoff_pos
          (MooreFreeLoopSpace.const_mem_pathComponent_const x₀)).toContinuousMap
        (ContinuousMap.id_comp _).symm
        (constMap_comp_freeLoopRegionZeroHomeomorph hr _ S.cutoff_pos
          (MooreFreeLoopSpace.const_mem_pathComponent_const x₀)))

/-- The map `stageZeroPullbackMap` replaces a tuple of one vertex by its vertex, then compares paths
of Moore loops with paths of circle loops, and these with double loops. -/
theorem stageZeroPullbackMap_apply
    (y : MooreReplacementPullback (.const Unit (MooreFreeLoopSpace.const x₀))
      (freeLoopRegionMap hr hc 0 (pathComponent (MooreFreeLoopSpace.const x₀)))) :
    S.stageZeroPullbackMap y = basedConstContractibleMoorePathsHomotopyEquiv M x₀
      (MooreFreeLoopSpace.constMapPullbackToBasedPaths M x₀
        (MooreReplacementPullback.squareMap (.id Unit) (.id (MooreFreeLoopSpace M))
          (freeLoopRegionZeroHomeomorph hr hc S.cutoff_pos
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
  have := (S.cellChains 0).isIso_homotopyPullbackHomologyMap (S.isSublevelRegion 0)
    (.const Unit (MooreFreeLoopSpace.const x₀)) m
  have :=
    S.isWeakHomotopyEquivalence_stageZeroPullbackMap.quasiIso_normalizedCubicalChainComplex_map k
  asIso ((S.cellChains 0).homotopyPullbackHomologyMap
      (.const Unit (MooreFreeLoopSpace.const x₀)) m ≫
    homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom S.stageZeroPullbackMap)) m)

open scoped Classical in
/-- The isomorphism `stageZeroHomologyIso` is the comparison of the DG Morse datum with the homotopy
pullback along the constant loops, followed by the map to the double loop space. -/
theorem stageZeroHomologyIso_hom :
    (S.stageZeroHomologyIso m).hom =
      (S.cellChains 0).homotopyPullbackHomologyMap (.const Unit (MooreFreeLoopSpace.const x₀)) m ≫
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
  -- The projection of the homotopy pullback to `Unit` factors through the double loop space, as
  -- any map to `Unit` does.
  have hUnit :
      TopCat.ofHom ((MooreReplacement.proj (.const Unit (MooreFreeLoopSpace.const x₀))).comp
        (ContinuousMap.pullbackSnd (freeLoopRegionMap hr hc 0
          (pathComponent (MooreFreeLoopSpace.const x₀)))
          (MooreReplacement.endpoint (.const Unit (MooreFreeLoopSpace.const x₀))))) =
      TopCat.ofHom S.stageZeroPullbackMap ≫
        TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ()) :=
    TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  calc _ = (S.cellChains 0).totalSpaceHomologyMap (.const Unit (MooreFreeLoopSpace.const x₀)) m :=
        toDirectLimitHomology_app_directLimitFibrationHomologyMap ..
    _ = (S.cellChains 0).homotopyPullbackHomologyMap (.const Unit (MooreFreeLoopSpace.const x₀)) m ≫
          homologyMap ((normalizedCubicalChainComplex k).map
            (TopCat.ofHom S.stageZeroPullbackMap ≫
              TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ()))) m := by
        rw [← hUnit, homotopyPullbackHomologyMap_comp_homologyMap_proj_comp_pullbackSnd]
    _ = _ := by rw [Functor.map_comp, homologyMap_comp, stageZeroHomologyIso_hom, Category.assoc]

open scoped Classical in
/-- The direct map of the constant loops is the map from the double loop space to a point, in
singular homology. -/
private theorem toHomology_zero_app_comp_pointSingularHomologyIso_hom :
    (S.toHomology 0 m).app
        (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) ≫
          (S.pointSingularHomologyIso m).hom =
      (S.stageZeroHomologyIso m ≪≫ (singularCubicalHomologyIso k _ m).symm).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).map
          (TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ())) := by
  -- The comparison of cubical with singular homology is natural along the map to a point.
  have h := (singularCubicalHomologyNatIso k m).inv.naturality
    (TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ()))
  rw [Functor.comp_map, Functor.comp_map, homologyFunctor_map, homologyFunctor_map, ← Iso.app_inv,
    ← Iso.app_inv, singularCubicalHomologyNatIso_app, singularCubicalHomologyNatIso_app] at h
  rw [singularHomologyFunctor_obj_map_eq_homologyMap, pointSingularHomologyIso, Iso.trans_hom,
    asIso_hom, Iso.symm_hom, toHomology_zero_app_comp_fibrationHomologyMap_assoc, h, Iso.trans_hom,
    Iso.symm_hom]
  -- `singularChains k` abbreviates the singular chain complex functor with coefficients in `k`, so
  -- what remains is reassociation.
  exact (Category.assoc _ _ _).symm

/-! ### The kernel of the direct map -/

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
  -- The identification of the kernel with the reduced homology commutes with the two inclusions.
  have hι := (limit.isLimit _).conePointUniqueUpToIso_hom_comp
    (isLimitReducedSingularHomologyιOfContractibleSpace (ModuleCat.of k k)
      (TopCat.ofHom (.const (Ω (Ω M x₀) (Path.refl x₀)) ())) m) WalkingParallelPair.zero
  rw [Fork.app_zero_eq_ι, KernelFork.ι_ofι] at hι
  rw [kernelToHomologyZeroIso, Iso.trans_hom, Category.assoc, hι]
  simp only [kernel.mapIso, limit.cone_x, Fork.app_zero_eq_ι, equalizer.fork_ι, equalizer_as_kernel,
    kernel.lift_ι]
  -- The first isomorphism of `kernel.mapIso` lands in singular homology, its second factor in the
  -- homology of the singular chains. These agree by `singularHomologyFunctor_obj_obj`, a `rfl`
  -- lemma, so `Iso.trans_hom` and `Iso.symm_hom` apply as a term rather than by `rw`.
  exact congrArg _ (Iso.trans_hom _ _)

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
/-- **The direct map of the constant loops is injective exactly when the reduced homology of the
double loop space vanishes**, in each degree. -/
theorem injective_toHomology_zero_app_iff :
    Function.Injective ((S.toHomology 0 m).app
        (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀))) ↔
      IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) m).obj
        (TopCat.of (Ω (Ω M x₀) (Path.refl x₀)))) := by
  rw [← (S.kernelToHomologyZeroIso m).isZero_iff, ← Preadditive.mono_iff_isZero_kernel]
  exact (ModuleCat.mono_iff_injective _).symm

open scoped Classical in
/-- **The constant loops of an aspherical manifold are injective in DG Morse homology**, with
coefficients in the chains on the based loops of the free loop space over every commutative ring:
the double loop space of `M` has the homology of a point. This applies to a torus. -/
theorem injective_toHomology_zero_app_of_isAspherical (hM : IsAspherical M x₀) :
    Function.Injective ((S.toHomology 0 m).app
      (fibrationLocalSystem k (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀))) :=
  (S.injective_toHomology_zero_app_iff m).2 (hM.isZero_reducedSingularHomology_doubleLoopSpace k m)

open scoped Classical in
/-- The reduced homology of the double loop space embeds in the kernel of `i_*`. -/
private theorem exists_injective_toHomology_zero_app_eq_zero :
    ∃ f : (reducedSingularHomologyFunctor (ModuleCat.of k k) m).obj
          (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))) →ₗ[k]
        ((S.datum 0).complexFunctor.obj (fibrationLocalSystem k
          (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀))).homology (-m),
      Function.Injective f ∧ ∀ w, (S.toHomology 0 m).app (fibrationLocalSystem k
        (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) (f w) = 0 :=
  ⟨((S.kernelToHomologyZeroIso m).inv ≫ kernel.ι _).hom,
    (ModuleCat.mono_iff_injective _).1 inferInstance, fun w ↦
      ConcreteCategory.congr_hom (kernel.condition ((S.toHomology 0 m).app _))
        ((S.kernelToHomologyZeroIso m).inv w)⟩

end ConstantLoop

/-! ### Integral coefficients -/

section Integral

variable [PathConnectedSpace M] {x₀ : M} (S : FreeLoopDGMorseCellSystem hr hc (.const x₀) ℤ)

open scoped Classical in
/-- **The kernel of `i_*` over `ℤ` below the first nontrivial higher homotopy group**
(Barraud–Damian–Humilière–Oancea, Proposition 5.11, case `k > 2`): if `π_{j+2}(M, x₀)` vanishes for
`j ≤ n`, then the kernel of `i_* : H_{n+1}(M; i^* 𝓕) → H_{n+1}(𝓛₀M; 𝓕)` is isomorphic to
`π_{n+3}(M, x₀)`. -/
def kernelToHomologyZeroAddEquiv (n : ℕ) (hM : ∀ j ≤ n, Subsingleton (π_ (j + 2) M x₀)) :
    Additive (π_ (n + 3) M x₀) ≃+
      ↑(kernel ((S.toHomology 0 (n + 1 : ℕ)).app
        (fibrationLocalSystem ℤ (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)))) :=
  (doubleLoopSpaceReducedHomologyAddEquiv x₀ n hM).trans
    (S.kernelToHomologyZeroIso (n + 1)).symm.toLinearEquiv.toAddEquiv

open scoped Classical in
/-- Under `kernelToHomologyZeroIso`, the isomorphism `kernelToHomologyZeroAddEquiv` is the Hurewicz
isomorphism `TauCeti.doubleLoopSpaceReducedHomologyAddEquiv` of the double loop space. -/
theorem kernelToHomologyZeroIso_hom_kernelToHomologyZeroAddEquiv_apply (n : ℕ)
    (hM : ∀ j ≤ n, Subsingleton (π_ (j + 2) M x₀)) (a : Additive (π_ (n + 3) M x₀)) :
    (S.kernelToHomologyZeroIso (n + 1)).hom (S.kernelToHomologyZeroAddEquiv n hM a) =
      doubleLoopSpaceReducedHomologyAddEquiv x₀ n hM a := by
  simp [kernelToHomologyZeroAddEquiv]

open scoped Classical in
/-- **Proposition 5.11 of Barraud–Damian–Humilière–Oancea for the DG Morse homology of the free loop
space.** If the homotopy groups of `M` at `x₀` detect the integer `d`
(`TauCeti.HomotopyGroupsDetectDegree`), then the kernel of `i_* : H_*(M; i^* 𝓕) → H_*(𝓛₀M; 𝓕)` is
not killed by `d`: in some degree `m` it has an element `z` with `d • z ≠ 0`. Here `H_*(𝓛₀M; 𝓕)` is
the direct limit of the DG Morse homologies of the finite approximations of the free loop space. -/
theorem exists_zsmul_ne_zero_toHomology_zero_app_eq_zero {d : ℤ}
    (hM : HomotopyGroupsDetectDegree M x₀ d) :
    ∃ m : ℕ, ∃ z, (S.toHomology 0 m).app (fibrationLocalSystem ℤ
      (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) z = 0 ∧ d • z ≠ 0 := by
  obtain ⟨m, w, hw⟩ := hM.exists_smul_ne_zero_reducedSingularHomology_doubleLoopSpace
  obtain ⟨f, hf, hf₀⟩ := S.exists_injective_toHomology_zero_app_eq_zero m
  exact ⟨m, f w, hf₀ w, by rwa [← map_zsmul, map_ne_zero_iff f hf]⟩

open scoped Classical in
/-- **A closed connected manifold is aspherical exactly when its constant loops are injective in DG
Morse homology** with coefficients in the integral chains on the based loops of the free loop space,
in every degree. -/
theorem isAspherical_iff_forall_injective_toHomology_zero_app :
    IsAspherical M x₀ ↔ ∀ m : ℕ, Function.Injective ((S.toHomology 0 m).app
      (fibrationLocalSystem ℤ (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀))) := by
  simp only [injective_toHomology_zero_app_iff]
  exact isAspherical_iff_forall_isZero_reducedSingularHomology_doubleLoopSpace x₀

end Integral

/-! ### Mod 2 coefficients -/

open scoped Classical in
/-- **The constant loops kill a nonzero class** of DG Morse homology, over `ℤ/2`: if `π₂(M, x₀)` is
nontrivial or squaring is not onto some `π_{ℓ+3}(M, x₀)`, then the kernel of
`i_* : H_m(M; i^* 𝓕) → H_m(𝓛₀M; 𝓕)` is nonzero in some degree. -/
theorem exists_ne_zero_toHomology_zero_app_eq_zero_zmod_two [PathConnectedSpace M] {x₀ : M}
    (S : FreeLoopDGMorseCellSystem hr hc (.const x₀) (ZMod 2))
    (hM : Nontrivial (π_ 2 M x₀) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) M x₀ ↦ a ^ 2) :
    ∃ m : ℕ, ∃ z, (S.toHomology 0 m).app (fibrationLocalSystem (ZMod 2)
      (.const Unit (MooreFreeLoopSpace.const x₀)) (.const x₀)) z = 0 ∧ z ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_nontrivial_reducedSingularHomology_zmod_two_doubleLoopSpace x₀ hM
  obtain ⟨w, hw⟩ := exists_ne (0 : (reducedSingularHomologyFunctor
    (ModuleCat.of (ZMod 2) (ZMod 2)) m).obj (TopCat.of (Ω (Ω M x₀) (Path.refl x₀))))
  obtain ⟨f, hf, hf₀⟩ := S.exists_injective_toHomology_zero_app_eq_zero m
  exact ⟨m, f w, hf₀ w, (map_ne_zero_iff f hf).2 hw⟩

end TauCeti.Manifold.FreeLoopDGMorseCellSystem
