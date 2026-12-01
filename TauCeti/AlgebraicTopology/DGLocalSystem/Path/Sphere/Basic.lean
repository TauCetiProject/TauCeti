/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Cell
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.CellularComparison
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.HomologyZero
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Multiplication by the attaching class on the homology of the loops of a sphere

Let `Sⁿ`, `n ≥ 2`, be the unit sphere of a Euclidean space, with its CW structure of one `0`-cell,
the pole `b`, and one `n`-cell (`TauCeti.TopCat.sphereRelCWComplex`). Its characteristic map, read
on the cube `Iⁿ` (`TauCeti.sphereCubeMap`), collapses the boundary of the cube to `b`. Following
the image of the straight segment from the corner `0` of the cube to `d` gives a continuous family
of Moore paths `τ d` from `b` to the image of `d` (`TauCeti.sphereCubePaths`), that is a singular
`n`-cube `σ` of the based path space `P_b Sⁿ` (`TauCeti.spherePathCube`). Its faces are paths
ending at `b`, that is Moore loops, and the signed sum of its faces is an `(n - 1)`-cycle `x` of
the Moore loops at `b`, the **attaching cycle** of the top cell (`TauCeti.sphereAttachingCycle`):
its image in `P_b Sⁿ` is the boundary of `σ` (`TauCeti.boundary_ofCube_spherePathCube`).

The main result is that the right Pontryagin product with `x` is an isomorphism

`H_q(Ω_b Sⁿ; k) ≃ₗ[k] H_{q+n-1}(Ω_b Sⁿ; k)`, `[z] ↦ [z · x]`,

in every degree `q`, on the normalized cubical homology of the Moore loops with coefficients in a
commutative ring `k` (`TauCeti.sphereLoopHomologyMulRightEquiv` and
`TauCeti.sphereLoopHomologyMulRightEquiv_homologyπ`). The product is the strict concatenation of
Moore loops, `TauCeti.NormalizedCubicalChain.mul`. This is the inductive step of the theorem of
Bott and Samelson that the Pontryagin ring `H_*(Ω_b Sⁿ; k)` is the polynomial ring on the class of
`x`: starting from the class of the constant loop in `H_0`, the product with `x` reaches every
degree divisible by `n - 1` and kills no class, so for instance the class of `x · x` has the order
of the class of the constant loop.

## The argument

This is Brown's computation of a semi-free model of the chains on `P_b Sⁿ` over the chains on
`Ω_b Sⁿ`, for a CW complex with a single cell of positive dimension. The isomorphism is the
composite of three isomorphisms.

* **The cell.** Pull the based path fibration `P_b Sⁿ → Sⁿ` back along the cube map. Acting on the
  section cube `d ↦ (d, τ d)` identifies `H_q(Ω_b Sⁿ)` with the homology of the pullback relative to
  its part over the boundary of the cube, in degree `q + n`
  (`TauCeti.MoorePathPullback.cubicalHomologyCubeBoundaryEquiv`).
* **Excision.** The projection of the pullback to `P_b Sⁿ` is a map of pairs onto
  `(P_b Sⁿ, Ω_b Sⁿ)`, the pair of the two stages of the skeletal filtration of the based path space,
  and it induces isomorphisms on relative homology
  (`TauCeti.TopCat.isIso_singularHomologyMap_cellPullbackPairMap`).
* **The contraction.** The based path space is contractible, so the connecting morphism of the pair
  `(P_b Sⁿ, Ω_b Sⁿ)` is an isomorphism in positive degrees
  (`TopPair.isIso_cubicalHomologyδ_of_contractibleSpace`).

On a `q`-cycle `z` of the loops the composite is computed on representatives: the relative cycle
`z · σ` has boundary `(-1) ^ q • z · ∂σ` by the Leibniz rule
(`TauCeti.NormalizedCubicalChain.boundary_leftAct_of_boundary_eq_zero`), and `∂σ` is the image of
`x`, so the connecting morphism sends the class of `z · σ` to `(-1) ^ q` times the class of the
product `z · x`. The sign is absorbed in `TauCeti.sphereLoopHomologyMulRightEquiv`.

## The end point criterion

The class of an `(n - 1)`-cycle `c` of the loops is read off at the end points of the paths
(`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff`). Let `C` be an `n`-chain of the
based path space whose boundary is `c`; it exists since `P_b Sⁿ` is contractible. Then `c` is
homologous to `u x` exactly when the push-forward of `C` along the end point `P_b Sⁿ → Sⁿ` is
homologous to `u` times the characteristic map of the top cell. The chain `C - u σ` is a relative
cycle of `(P_b Sⁿ, Ω_b Sⁿ)` whose connecting class is that of `c - u x`. By the cell isomorphism and
excision, every relative class of degree `n` is represented by `z · σ` for a `0`-cycle `z` of the
loops, and the end point sends `z · σ` to `ε(z)` times the characteristic cube, a basis vector of
the cellular chains `H_n(Sⁿ, {b}; k)` (`TauCeti.cellCubeBasis`). So the end point is injective on
relative homology in degree `n`, the loops being path connected. This compares the attaching cycle
with any other cycle given by a family of paths sweeping the sphere, such as the evaluation of the
trajectory space of the height function in DG Morse homology.

## Main definitions

* `TauCeti.sphereBallMap h`: the characteristic map of the top cell of `Sⁿ`, on the closed unit
  ball of the sup norm.
* `TauCeti.sphereCubeMap h`: the characteristic map of the top cell of `Sⁿ`, read on the cube.
* `TauCeti.sphereCubePaths h`: the Moore paths from the pole along the images of straight segments.
* `TauCeti.spherePathCube h`: the singular `n`-cube `d ↦ τ d` of `P_b Sⁿ`.
* `TauCeti.sphereAttachingCycle h k`: the attaching cycle `x`, the signed sum of the faces of the
  path cube, read in the Moore loops.
* `TauCeti.sphereLoopHomologyMulRightEquiv h k q`: the isomorphism
  `H_q(Ω_b Sⁿ; k) ≃ₗ[k] H_{q+n-1}(Ω_b Sⁿ; k)`.

## Main results

* `TauCeti.endpoint_comp_spherePathCube`: the end point of the path cube is the characteristic map
  of the top cell.
* `TauCeti.boundary_ofCube_spherePathCube`: the boundary of the path cube is the image of the
  attaching cycle.
* `TauCeti.sphereLoopHomologyMulRightEquiv_homologyπ`: the isomorphism sends the class of a cycle
  `z` to the class of the product `z · x`.
* `TauCeti.bijective_smul_homologyπ_sphereAttachingCycle`: `H_{n-1}(Ω_b Sⁿ; k)` is free of rank
  one on the class of `x`.
* `TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff`: an `(n - 1)`-cycle of the loops is
  homologous to `u x` exactly when the end point of a chain of paths bounding it is homologous to
  `u` times the characteristic map of the top cell.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* R. Bott and H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3–4 and §7.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Proposition 6.18).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex HomologicalComplex
open scoped unitInterval

namespace TauCeti

/-! ### The top cell of the sphere, read on the cube -/

variable {ι : Type} [Fintype ι] {m : ℕ} (h : Fintype.card ι = m + 3)

local notation "Sph" => sphere (0 : EuclideanSpace ℝ ι) 1

/-- The characteristic map of the top cell of the sphere, on the closed unit ball of the sup
norm. -/
def sphereBallMap : C(closedBall (0 : Fin (m + 2) → ℝ) 1, Sph) :=
  letI := TopCat.sphereRelCWComplex h
  letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  (sigmaCellMap (univ : Set Sph) (m + 2)).comp
    ⟨Sigma.mk (β := fun _ ↦ closedBall (0 : Fin (m + 2) → ℝ) 1) default, continuous_sigmaMk⟩

/-- The map on the ball is the characteristic map of the single top cell. -/
theorem sphereBallMap_apply (v : closedBall (0 : Fin (m + 2) → ℝ) 1) :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    sphereBallMap h v = sigmaCellMap (univ : Set Sph) (m + 2) ⟨default, v⟩ :=
  (rfl)

/-- The characteristic map of the top cell sends the boundary sphere of the ball to the pole. -/
theorem sphereBallMap_of_norm_eq_one {v : closedBall (0 : Fin (m + 2) → ℝ) 1}
    (hv : ‖(v : Fin (m + 2) → ℝ)‖ = 1) : sphereBallMap h v = spherePolePoint h := by
  let _ := TopCat.sphereRelCWComplex h
  let _ := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  have := cellFrontier_subset_skeletonLT (C := (univ : Set Sph)) (m + 2) default
    ⟨_, mem_sphere_zero_iff_norm.2 hv, rfl⟩
  rw [TopCat.skeletonLT_sphereRelCWComplex h (by omega) le_rfl] at this
  simpa [sphereBallMap] using this

/-- The corner `0` of the cube, as a point of the closed unit ball of the sup norm. -/
private def ballCorner : closedBall (0 : Fin (m + 2) → ℝ) 1 :=
  cubeHomeomorphClosedBall (Fin (m + 2)) 0

private theorem norm_ballCorner :
    ‖((ballCorner : closedBall (0 : Fin (m + 2) → ℝ) 1) : Fin (m + 2) → ℝ)‖ = 1 :=
  (norm_cubeHomeomorphClosedBall_eq_one_iff _).2 ⟨0, Or.inl rfl⟩

/-- The **characteristic map of the top cell** of the sphere `Sⁿ`, `n = m + 2`, read on the cube
`Iⁿ` through the affine homeomorphism `TauCeti.cubeHomeomorphClosedBall` of the cube onto the
closed unit ball of the sup norm. It collapses the boundary of the cube to the pole
(`TauCeti.sphereCubeMap_of_mem_boundary`). -/
def sphereCubeMap : C(Fin (m + 2) → I, Sph) :=
  (sphereBallMap h).comp (cubeHomeomorphClosedBall (Fin (m + 2)))

/-- The cube map is the characteristic map of the single top cell, read through
`TauCeti.cubeHomeomorphClosedBall`. -/
theorem sphereCubeMap_apply (d : Fin (m + 2) → I) :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    sphereCubeMap h d = sigmaCellMap (univ : Set Sph) (m + 2)
      ⟨default, cubeHomeomorphClosedBall (Fin (m + 2)) d⟩ :=
  (rfl)

/-- The cube map is the map on the ball, read through `TauCeti.cubeHomeomorphClosedBall`. -/
theorem sphereCubeMap_eq_sphereBallMap (d : Fin (m + 2) → I) :
    sphereCubeMap h d = sphereBallMap h (cubeHomeomorphClosedBall (Fin (m + 2)) d) :=
  (rfl)

/-- The cube map collapses the boundary of the cube to the pole. -/
theorem sphereCubeMap_of_mem_boundary {d : Fin (m + 2) → I}
    (hd : d ∈ Cube.boundary (Fin (m + 2))) : sphereCubeMap h d = spherePolePoint h :=
  sphereBallMap_of_norm_eq_one h ((norm_cubeHomeomorphClosedBall_eq_one_iff d).2 hd)

/-- The **Moore paths from the pole over the top cell**: for `d` in the cube, the image under
`TauCeti.sphereCubeMap` of the straight segment from the corner `0` of the cube to `d`, a path from
the pole to `sphereCubeMap h d`, continuous in `d`. -/
def sphereCubePaths : C(Fin (m + 2) → I, MoorePath Sph) :=
  (MoorePathPullback.radialPaths
    ((convex_closedBall (0 : Fin (m + 2) → ℝ) 1).starConvex ballCorner.property)
    ballCorner.property (sphereBallMap h)
    ⟨MoorePath.refl _, MoorePath.source_refl _,
      (MoorePath.target_refl _).trans (sphereBallMap_of_norm_eq_one h norm_ballCorner).symm⟩).comp
    (cubeHomeomorphClosedBall (Fin (m + 2)))

/-- The Moore paths from the pole are the radial paths of `TauCeti.sphereBallMap` from the image
of the corner `0` of the cube, starting with the constant path at the pole, read on the cube. -/
theorem sphereCubePaths_apply (d : Fin (m + 2) → I) :
    sphereCubePaths h d = MoorePathPullback.radialPaths
      ((convex_closedBall (0 : Fin (m + 2) → ℝ) 1).starConvex
        (cubeHomeomorphClosedBall (Fin (m + 2)) 0).property)
      (cubeHomeomorphClosedBall (Fin (m + 2)) 0).property (sphereBallMap h)
      ⟨MoorePath.refl _, MoorePath.source_refl _, (MoorePath.target_refl _).trans
        (sphereBallMap_of_norm_eq_one h
          ((norm_cubeHomeomorphClosedBall_eq_one_iff 0).2 ⟨0, Or.inl rfl⟩)).symm⟩
      (cubeHomeomorphClosedBall (Fin (m + 2)) d) :=
  (rfl)

@[simp]
theorem source_sphereCubePaths (d : Fin (m + 2) → I) :
    (sphereCubePaths h d).source = spherePolePoint h := by
  simp [sphereCubePaths]

@[simp]
theorem target_sphereCubePaths (d : Fin (m + 2) → I) :
    (sphereCubePaths h d).target = sphereCubeMap h d := by
  simp [sphereCubePaths, sphereCubeMap]

/-! ### The pullback over the top cell and excision -/

/-- The pullback of the based path fibration along the cube map, relative to its part over the
boundary of the cube. -/
private abbrev sphereCubePair : TopPair :=
  TopPair.ofSubset (X := TopCat.of (MoorePathPullback (sphereCubeMap h) (spherePolePoint h)))
    (MoorePathPullback.proj (sphereCubeMap h) (spherePolePoint h) ⁻¹' Cube.boundary (Fin (m + 2)))

/-- The projection `(d, γ) ↦ γ` of the pullback to the based path space, as a map of pairs to the
pair of the based paths and the loops. -/
private def sphereCubePairToLoopPair :
    sphereCubePair h ⟶ MoorePathFrom.loopPair Sph (spherePolePoint h) :=
  TopPair.ofHom (TopCat.ofHom MoorePathPullback.toMoorePathFrom)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.val.path, x.val.source_path,
      x.val.target_path.trans (sphereCubeMap_of_mem_boundary h
        (MoorePathPullback.proj_apply x.val ▸ x.property))⟩,
      MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 (by fun_prop)⟩)
    (by
      ext x
      -- Both composites send `x` to its path, read in the based path space.
      exact MoorePathFrom.ext ((MooreLoopSpace.toMoorePath_toMoorePathFrom _).trans
        (MoorePathPullback.toMoorePathFrom_toMoorePath x.val).symm))

/-- The pullback along the cube map is homeomorphic to the pullback along the characteristic map of
the top cell, the disjoint union over its single cell of the closed unit ball. -/
private def sphereCubePullbackHomeomorph :
    letI := TopCat.sphereRelCWComplex h
    MoorePathPullback (sphereCubeMap h) (spherePolePoint h) ≃ₜ
      TopCat.cellPullback (TopCat.ofHom (MoorePathFrom.endpoint Sph (spherePolePoint h)))
        (univ : Set Sph) (m + 2) :=
  letI := TopCat.sphereRelCWComplex h
  letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  let ιc : C(closedBall (0 : Fin (m + 2) → ℝ) 1,
      Σ _ : cell (univ : Set Sph) (m + 2), closedBall (0 : Fin (m + 2) → ℝ) 1) :=
    ⟨Sigma.mk (β := fun _ ↦ closedBall (0 : Fin (m + 2) → ℝ) 1) default, continuous_sigmaMk⟩
  have hinv (y : TopCat.cellPullback (TopCat.ofHom (MoorePathFrom.endpoint Sph (spherePolePoint h)))
      (univ : Set Sph) (m + 2)) :
      y.val.2.toMoorePath.target =
        sphereCubeMap h ((cubeHomeomorphClosedBall _).symm y.val.1.2) := by
    obtain ⟨⟨⟨i, v⟩, γ⟩, hy⟩ := y
    obtain rfl := Subsingleton.elim i default
    simpa [sphereCubeMap_apply, MoorePathFrom.endpoint_apply] using hy.symm
  have hto (x : MoorePathPullback (sphereCubeMap h) (spherePolePoint h)) :
      sigmaCellMap (univ : Set Sph) (m + 2) (ιc (cubeHomeomorphClosedBall _ x.val.1)) =
        TopCat.ofHom (MoorePathFrom.endpoint Sph (spherePolePoint h)) x.val.2 := by
    simpa [sphereCubeMap_apply, MoorePathFrom.endpoint_apply, ιc] using x.property.symm
  { toFun x := ⟨(ιc (cubeHomeomorphClosedBall _ x.val.1), x.val.2), hto x⟩
    invFun y := ⟨((cubeHomeomorphClosedBall _).symm y.val.1.2, y.val.2), hinv y⟩
    left_inv x := by
      obtain ⟨⟨d, γ⟩, hx⟩ := x
      simp [ιc]
    right_inv y := by
      obtain ⟨⟨⟨i, v⟩, γ⟩, hy⟩ := y
      obtain rfl := Subsingleton.elim i default
      simp [ιc]
    continuous_toFun := ((ιc.continuous.comp ((cubeHomeomorphClosedBall _).continuous.comp
        (continuous_fst.comp continuous_subtypeVal))).prodMk
          (continuous_snd.comp continuous_subtypeVal)).subtype_mk hto
    continuous_invFun := (((cubeHomeomorphClosedBall _).symm.continuous.comp
        ((continuous_sigma fun _ ↦ continuous_id).comp
          (continuous_fst.comp continuous_subtypeVal))).prodMk
            (continuous_snd.comp continuous_subtypeVal)).subtype_mk hinv }

/-- **Excision over the top cell**: the projection of the pullback over the cube, relative to its
part over the boundary, to the pair of the based paths and the loops induces isomorphisms on
relative cubical homology. -/
private theorem isIso_homologyMap_sphereCubePairToLoopPair (k : Type) [CommRing k] (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k (sphereCubePairToLoopPair h)) n) := by
  let _ := TopCat.sphereRelCWComplex h
  let b := spherePolePoint h
  let p : TopCat.of (MoorePathFrom Sph b) ⟶ TopCat.of Sph :=
    TopCat.ofHom (MoorePathFrom.endpoint Sph b)
  -- The pullback along the cube map is the pullback along the characteristic map.
  let φ : sphereCubePair h ≅ TopCat.cellPullbackPair p univ (m + 2) :=
    TopPair.ofSubsetIso (sphereCubePullbackHomeomorph h) fun ⟨⟨d, γ⟩, hx⟩ ↦ by
      simp [sphereCubePullbackHomeomorph, norm_cubeHomeomorphClosedBall_eq_one_iff]
  -- The ambient map of `φ` is the homeomorphism, read on the points of `sphereCubePair h`.
  have hφ (x : (sphereCubePair h).fst) :
      TopPair.Hom.fst φ.hom x = sphereCubePullbackHomeomorph h x :=
    (congrArg (fun f ↦ TopPair.Hom.fst f x) (TopPair.ofSubsetIso_hom _ _)).trans
      (TopPair.ofSubsetMap_fst_apply _ _ x)
  -- The fibre of the end point over the pole is the space of loops.
  let l : TopPair.ofSubset (p ⁻¹' {b}) ⟶ MoorePathFrom.loopPair Sph b :=
    TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x.val.toMoorePath, MoorePathFrom.source x.val,
        (MoorePathFrom.endpoint_apply x.val).symm.trans x.property⟩,
      MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 (by fun_prop)⟩)
      (by
        ext x
        exact MoorePathFrom.ext (MooreLoopSpace.toMoorePath_toMoorePathFrom _))
  have : IsIso (TopPair.Hom.fst l) := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso l := TopPair.isIso_of_isIso_fst_of_surjective_snd l fun ω ↦
    ⟨⟨MooreLoopSpace.toMoorePathFrom ω, MooreLoopSpace.endpoint_toMoorePathFrom ω⟩,
      MooreLoopSpace.ext (MooreLoopSpace.toMoorePath_toMoorePathFrom _)⟩
  have hfac : sphereCubePairToLoopPair h = φ.hom ≫ TopCat.cellPullbackPairMap p univ (m + 2) ≫
      (TopCat.spherePreimageSkeletonPairIso h (by omega)).hom ≫ l :=
    TopPair.hom_ext_of_fst _ (by
      ext x
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app,
        TopCat.comp_app, TopCat.comp_app,
        TopCat.spherePreimageSkeletonPairIso_hom_fst_cellPullbackPairMap_fst_apply, hφ]
      exact MoorePathFrom.ext ((MoorePathPullback.toMoorePathFrom_toMoorePath _).trans
        (MoorePathPullback.path_mk _ _ _)))
  have := TopCat.isIso_singularHomologyMap_cellPullbackPairMap univ
    (IsHurewiczFibration.mem_serreFibrations (p := p)
      (MoorePathFrom.isHurewiczFibration_endpoint.{0} b)) k (m + 2) n
  have := TopPair.isIso_homologyMap_cubicalChainComplexMap_of_isIso (k := k)
    (TopCat.cellPullbackPairMap p univ (m + 2)) n
  rw [hfac, TopPair.cubicalChainComplexMap_comp, TopPair.cubicalChainComplexMap_comp,
    TopPair.cubicalChainComplexMap_comp]
  simp only [homologyMap_comp]
  infer_instance

/-! ### The path cube and the attaching cycle -/

/-- The **path cube** of the top cell: the singular cube `d ↦ τ d` of the based path space of the
sphere, for the Moore paths `τ = TauCeti.sphereCubePaths h` from the pole. -/
def spherePathCube :
    SingularCube (MoorePathFrom.loopPair Sph (spherePolePoint h)).fst (m + 1 + 1) :=
  ⟨fun d ↦ ⟨sphereCubePaths h d, source_sphereCubePaths h d⟩,
    (sphereCubePaths h).continuous.subtype_mk _⟩

@[simp]
theorem toMoorePath_spherePathCube (d : Fin (m + 1 + 1) → I) :
    MoorePathFrom.toMoorePath (spherePathCube h d) = sphereCubePaths h d :=
  MoorePathFrom.toMoorePath_mk _ _

/-- The faces of the path cube are loops: the boundary of the cube is sent to the paths ending at
the pole. -/
theorem mapsTo_spherePathCube :
    MapsTo (spherePathCube h) (Cube.boundary (Fin (m + 1 + 1)))
      (range (MoorePathFrom.loopPair Sph (spherePolePoint h)).map) :=
  fun d hd ↦ ⟨⟨sphereCubePaths h d, source_sphereCubePaths h d,
    (target_sphereCubePaths h d).trans (sphereCubeMap_of_mem_boundary h hd)⟩,
      MoorePathFrom.ext ((MooreLoopSpace.toMoorePath_toMoorePathFrom _).trans
        (toMoorePath_spherePathCube h d).symm)⟩

/-- The end point of the path cube of the top cell is the characteristic map of the top cell. -/
theorem endpoint_comp_spherePathCube :
    (MoorePathFrom.endpoint Sph (spherePolePoint h)).comp (spherePathCube h) = sphereCubeMap h :=
  ContinuousMap.ext fun d ↦ (MoorePathFrom.endpoint_apply _).trans ((congrArg MoorePath.target
    (toMoorePath_spherePathCube h d)).trans (target_sphereCubePaths h d))

variable (k : Type) [CommRing k]

/-- The **attaching cycle** of the top cell of the sphere `Sⁿ`, `n = m + 2`: the signed sum of the
faces of the path cube, an `(n - 1)`-cycle of the Moore loops at the pole. -/
def sphereAttachingCycle :
    ((normalizedCubicalChainComplex k).obj
      (MoorePathFrom.loopPair Sph (spherePolePoint h)).snd).cycles (m + 1) :=
  TopPair.cubicalBoundaryCycleOfCube k (spherePathCube h) (mapsTo_spherePathCube h)

/-- The underlying chain of the attaching cycle is the signed sum of the faces of the path cube,
`TopPair.cubicalBoundaryChainOfCube`. -/
@[simp]
theorem iCycles_sphereAttachingCycle :
    (((normalizedCubicalChainComplex k).obj
      (MoorePathFrom.loopPair Sph (spherePolePoint h)).snd).iCycles (m + 1)).hom
        (sphereAttachingCycle h k) =
      TopPair.cubicalBoundaryChainOfCube k (spherePathCube h) (mapsTo_spherePathCube h) :=
  TopPair.iCycles_cubicalBoundaryCycleOfCube ..

/-- The boundary of the path cube is the image of the attaching cycle in the based path space. -/
theorem boundary_ofCube_spherePathCube :
    NormalizedCubicalChain.boundary (MoorePathFrom Sph (spherePolePoint h)) k (m + 1)
        (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
          (spherePathCube h)) =
      NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h)) (m + 1)
        ((((normalizedCubicalChainComplex k).obj
          (MoorePathFrom.loopPair Sph (spherePolePoint h)).snd).iCycles (m + 1)).hom
            (sphereAttachingCycle h k)) :=
  (TopPair.map_cubicalBoundaryChainOfCube k (spherePathCube h) (mapsTo_spherePathCube h)).symm.trans
    (congrArg _ (iCycles_sphereAttachingCycle h k).symm)

/-- The end point sends the path cube of the top cell to the characteristic map of the top cell, on
chains. -/
theorem map_endpoint_ofCube_spherePathCube :
    NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h)) (m + 1 + 1)
        (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
          (spherePathCube h)) =
      NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) :=
  (NormalizedCubicalChain.map_ofCube _ _ _).trans (congrArg _ (endpoint_comp_spherePathCube h))

/-- **The Leibniz rule for the product with the path cube**: for a `q`-cycle `z` of the Moore
loops, the boundary of `z · σ`, for the path cube `σ`, is `(-1) ^ q` times the image of the product
`z · x` with the attaching cycle `x`. -/
private theorem boundary_leftAct_sphereAttachingCycle {q : ℕ}
    (z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles q) :
    NormalizedCubicalChain.boundary (MoorePathFrom Sph (spherePolePoint h)) k (q + (m + 1))
      (NormalizedCubicalChain.leftAct (MooreLoopSpace Sph (spherePolePoint h))
        (MoorePathFrom Sph (spherePolePoint h)) k q (m + 1 + 1)
        ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles q).hom z)
        (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
          (spherePathCube h))) =
      NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h))
        (q + (m + 1))
        ((-1 : k) ^ q • NormalizedCubicalChain.mul (MooreLoopSpace Sph (spherePolePoint h)) k q
          (m + 1) ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles q).hom z)
          ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles (m + 1)).hom
              (sphereAttachingCycle h k))) := by
  rw [NormalizedCubicalChain.boundary_leftAct_of_boundary_eq_zero _
      (NormalizedCubicalChain.boundary_cast_iCycles_eq_zero z),
    boundary_ofCube_spherePathCube h k, map_smul]
  exact congrArg _ ((NormalizedCubicalChain.map_leftAct
    (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h)) MooreLoopSpace.toMoorePathFrom_mul
      _ _).symm.trans
      (congrArg _ (NormalizedCubicalChain.leftAct_eq_mul _ _)))

/-! ### The isomorphism -/

/-- **Multiplication by the attaching class on the homology of the loops of a sphere.** For the
sphere `Sⁿ`, `n = m + 2`, the isomorphism `H_q(Ω_b Sⁿ; k) ≃ₗ[k] H_{q+n-1}(Ω_b Sⁿ; k)` of the
normalized cubical homology of the Moore loops at the pole which sends the class of a cycle `z` to
the class of its Pontryagin product `z · x` with the attaching cycle `x`
(`TauCeti.sphereLoopHomologyMulRightEquiv_homologyπ`). -/
def sphereLoopHomologyMulRightEquiv (q : ℕ) :
    ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homology q ≃ₗ[k]
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homology (q + (m + 1)) :=
  have := isIso_homologyMap_sphereCubePairToLoopPair h k (q + (m + 1 + 1))
  have : ContractibleSpace (MoorePathFrom.loopPair Sph (spherePolePoint h)).fst :=
    inferInstanceAs (ContractibleSpace (MoorePathFrom Sph (spherePolePoint h)))
  have : IsIso ((MoorePathFrom.loopPair Sph (spherePolePoint h)).cubicalHomologyδ k
      (q + (m + 1) + 1) (q + (m + 1)) rfl) :=
    TopPair.isIso_cubicalHomologyδ_of_contractibleSpace k _ (q + m)
  MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (sphereCubePaths h)
      (source_sphereCubePaths h) (target_sphereCubePaths h) k q ≪≫ₗ
    (asIso (homologyMap (TopPair.cubicalChainComplexMap k (sphereCubePairToLoopPair h))
      (q + (m + 1 + 1)))).toLinearEquiv ≪≫ₗ
    (asIso ((MoorePathFrom.loopPair Sph (spherePolePoint h)).cubicalHomologyδ k
      (q + (m + 1) + 1) (q + (m + 1)) rfl)).toLinearEquiv ≪≫ₗ
    LinearEquiv.smulOfUnit ((-1 : kˣ) ^ q)

/-- The value of `TauCeti.sphereLoopHomologyMulRightEquiv` on a class: the image under the cell
isomorphism, excision and the connecting morphism, times the sign `(-1) ^ q`. -/
private theorem sphereLoopHomologyMulRightEquiv_apply (q : ℕ)
    (μ : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homology q) :
    sphereLoopHomologyMulRightEquiv h k q μ =
      ((-1 : kˣ) ^ q) • ((MoorePathFrom.loopPair Sph (spherePolePoint h)).cubicalHomologyδ k
        (q + (m + 1) + 1) (q + (m + 1)) rfl).hom (homologyMap (TopPair.cubicalChainComplexMap k
          (sphereCubePairToLoopPair h)) (q + (m + 1 + 1))
            (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (sphereCubePaths h)
              (source_sphereCubePaths h) (target_sphereCubePaths h) k q μ)) :=
  (rfl)

/-- The projection of the section cube of the pullback is the path cube. -/
private theorem map_sectionCube :
    MoorePathPullback.toMoorePathFrom.comp
        (MoorePathPullback.sectionCube (sphereCubePaths h) (source_sphereCubePaths h)
          (target_sphereCubePaths h)) =
      spherePathCube h :=
  ContinuousMap.ext fun d ↦ MoorePathFrom.ext <|
    ((MoorePathPullback.toMoorePathFrom_toMoorePath _).trans
      (MoorePathPullback.path_sectionCube _ _ _ d)).trans (toMoorePath_spherePathCube h d).symm

/-- **The class of `z · σ`**: for a `q`-cycle `z` of the Moore loops, the chain `z · σ` of the based
path space, for the path cube `σ`, represents the image under the cell isomorphism and excision of
the class of `z`. -/
private theorem isCubicalRepresentative_leftAct_spherePathCube (q : ℕ)
    (z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles q) :
    (MoorePathFrom.loopPair Sph (spherePolePoint h)).IsCubicalRepresentative k
      (NormalizedCubicalChain.leftAct (MooreLoopSpace Sph (spherePolePoint h))
        (MoorePathFrom Sph (spherePolePoint h)) k q (m + 1 + 1)
        ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles q).hom z)
        (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
          (spherePathCube h)))
      (homologyMap (TopPair.cubicalChainComplexMap k (sphereCubePairToLoopPair h))
        (q + (m + 1 + 1)) (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (sphereCubePaths h)
          (source_sphereCubePaths h) (target_sphereCubePaths h) k q
            ((((normalizedCubicalChainComplex k).obj
              (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ q).hom z))) := by
  -- The cell isomorphism is represented by `z · c₀` for the section cube `c₀`.
  obtain ⟨r, hr, hμ⟩ := (TopPair.isCubicalRepresentative_iff _ _).1
    ((MoorePathPullback.isCubicalRepresentative_cubicalHomologyCubeBoundaryEquiv
      (sphereCubePaths h) (source_sphereCubePaths h) (target_sphereCubePaths h) k q z).map
        (sphereCubePairToLoopPair h))
  -- The projection to the based path space carries `z · c₀` to `z · σ`.
  have key : NormalizedCubicalChain.map k
        (MoorePathPullback.toMoorePathFrom (f := sphereCubeMap h) (b := spherePolePoint h)) _
        (NormalizedCubicalChain.leftAct (MooreLoopSpace Sph (spherePolePoint h))
          (MoorePathPullback (sphereCubeMap h) (spherePolePoint h)) k q (m + 1 + 1)
          ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles q).hom z)
          (NormalizedCubicalChain.ofCube _ k (MoorePathPullback.sectionCube (sphereCubePaths h)
            (source_sphereCubePaths h) (target_sphereCubePaths h)))) =
      NormalizedCubicalChain.leftAct (MooreLoopSpace Sph (spherePolePoint h))
        (MoorePathFrom Sph (spherePolePoint h)) k q (m + 1 + 1)
        ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles q).hom z)
        (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
          (spherePathCube h)) := by
    refine (NormalizedCubicalChain.map_leftAct MoorePathPullback.toMoorePathFrom
      MoorePathPullback.toMoorePathFrom_leftAct _ _).trans ?_
    rw [NormalizedCubicalChain.map_ofCube]
    exact congrArg _ (congrArg _ (map_sectionCube h))
  exact (TopPair.isCubicalRepresentative_iff _ _).2 ⟨r, (congrArg (fun x ↦
    ((cokernel.π ((normalizedCubicalChainComplex k).map
      (MoorePathFrom.loopPair Sph (spherePolePoint h)).map)).f (q + (m + 1 + 1))).hom x)
        key).symm.trans hr, hμ⟩

/-- **The isomorphism `TauCeti.sphereLoopHomologyMulRightEquiv` is the product with the attaching
cycle**: it sends the class of a `q`-cycle `z` of the Moore loops at the pole to the class of the
Pontryagin product `z · x` of `z` with the attaching cycle `x` (`TauCeti.sphereAttachingCycle`),
given as any cycle `w` with the chain `z · x`. -/
theorem sphereLoopHomologyMulRightEquiv_homologyπ (q : ℕ)
    (z : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles q)
    (w : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (q + (m + 1)))
    (hw : (((normalizedCubicalChainComplex k).obj _).iCycles (q + (m + 1))).hom w =
      NormalizedCubicalChain.mul _ k q (m + 1)
        ((((normalizedCubicalChainComplex k).obj _).iCycles q).hom z)
        ((((normalizedCubicalChainComplex k).obj _).iCycles (m + 1)).hom
          (sphereAttachingCycle h k))) :
    sphereLoopHomologyMulRightEquiv h k q
        ((((normalizedCubicalChainComplex k).obj _).homologyπ q).hom z) =
      (((normalizedCubicalChainComplex k).obj _).homologyπ (q + (m + 1))).hom w := by
  -- The boundary of `z · σ` is `(-1) ^ q` times the image of `z · x`, so the connecting morphism
  -- takes the value `(-1) ^ q • [w]`.
  have e1 : (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles (q + (m + 1))).hom
        ((-1 : k) ^ q • w) = (-1 : k) ^ q • (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).iCycles (q + (m + 1))).hom w :=
    map_smul _ _ _
  have h3 := (isCubicalRepresentative_leftAct_spherePathCube h k q z).cubicalHomologyδ_eq
    (n := q + (m + 1)) ((-1 : k) ^ q • w)
      ((congrArg (NormalizedCubicalChain.map k
        (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h))
        (q + (m + 1))) (e1.trans (congrArg _ hw))).trans
          (boundary_leftAct_sphereAttachingCycle h k z).symm)
  have e2 : (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (q + (m + 1))).hom
        ((-1 : k) ^ q • w) = (-1 : k) ^ q • (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (q + (m + 1))).hom w :=
    map_smul _ _ _
  -- The sign `(-1) ^ q` cancels the one in the definition.
  rw [sphereLoopHomologyMulRightEquiv_apply, h3, Units.smul_def]
  refine (congrArg _ e2).trans ?_
  -- The two smul instances agree: both are the `k`-module structure of the homology.
  change ((-1 : k) ^ q) • ((-1 : k) ^ q • (((normalizedCubicalChainComplex k).obj
    (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (q + (m + 1))).hom w) = _
  rw [smul_smul, ← mul_pow]
  simp

/-- **The loops of `Sⁿ` have no homology in the degrees not divisible by `n - 1`.** For the
sphere `Sⁿ`, `n = m + 2`, the normalized cubical homology of the Moore loops at the pole vanishes
in every degree `j` not divisible by `m + 1`, with coefficients in any commutative ring `k`; in
particular in the degrees `1, …, n - 2`. It is the singular homology, which vanishes in these
degrees (`TauCeti.isZero_singularHomology_mooreLoopSpace_sphere`). -/
theorem isZero_homology_sphereLoop {j : ℕ} (hj : ¬ (m + 1) ∣ j) :
    IsZero (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homology j) :=
  (isZero_singularHomology_mooreLoopSpace_sphere (n := m + 2)
    (by simp [finrank_euclideanSpace, h]) (by omega) (spherePolePoint h) k hj).of_iso
    (singularCubicalHomologyIso k _ j).symm

/-- **`H_{n-1}(Ω_b Sⁿ; k)` is free of rank one on the class of the attaching cycle.** For the
sphere `Sⁿ`, `n = m + 2`, `r ↦ r • [x]` is a bijection `k ≃ H_{n-1}(Ω_b Sⁿ; k)`, where `x` is the
attaching cycle. The sphere is simply connected, so `H₀(Ω_b Sⁿ; k)` is free of rank one on the
class of the constant loop (`TauCeti.bijective_smul_one_loopHomologyZero`), and the product with
`x` carries this class to `[x]` (`TauCeti.sphereLoopHomologyMulRightEquiv_homologyπ`). -/
theorem bijective_smul_homologyπ_sphereAttachingCycle :
    Function.Bijective fun r : k ↦ r • (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).homologyπ (m + 1)).hom
        (sphereAttachingCycle h k) := by
  have : SimplyConnectedSpace Sph :=
    simplyConnectedSpace_sphere_of_lt_finrank (by rw [finrank_euclideanSpace, h]; omega) 0
      zero_le_one
  let K := (normalizedCubicalChainComplex k).obj
    (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))
  let one := NormalizedCubicalChain.one (MooreLoopSpace Sph (spherePolePoint h)) k
  let x := (K.iCycles (m + 1)).hom (sphereAttachingCycle h k)
  -- The product with `x` sends the unit of `H₀` to the class of a cycle with the chain `1 · x`,
  -- which lives in degree `0 + (m + 1)`; generalize the degree to reach `m + 1`.
  have key : ∀ n (hn : 0 + (m + 1) = n) (y : K.cycles n), (K.iCycles n).hom y =
      NormalizedCubicalChain.cast k hn (NormalizedCubicalChain.mul _ k 0 (m + 1) one x) →
      ∃ e : loopHomologyZero Sph (spherePolePoint h) k ≃ₗ[k] K.homology n,
        e 1 = (K.homologyπ n).hom y := by
    rintro n rfl y hy
    refine ⟨sphereLoopHomologyMulRightEquiv h k 0, ?_⟩
    rw [← loopHomologyZeroπ_one, loopHomologyZeroπ_apply]
    exact sphereLoopHomologyMulRightEquiv_homologyπ h k 0 _ y (hy.trans
      ((NormalizedCubicalChain.cast_rfl k _).trans
        (congrArg (fun c ↦ NormalizedCubicalChain.mul _ k 0 (m + 1) c x)
          (ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply K one).symm)))
  obtain ⟨e, he⟩ := key (m + 1) (Nat.zero_add _) (sphereAttachingCycle h k)
    (NormalizedCubicalChain.one_mul x).symm
  have hfun : (fun r : k ↦ r • (K.homologyπ (m + 1)).hom (sphereAttachingCycle h k)) =
      e ∘ fun r ↦ r • (1 : loopHomologyZero Sph (spherePolePoint h) k) := by
    ext r
    rw [Function.comp_apply, map_smul, he]
  rw [hfun]
  exact e.bijective.comp bijective_smul_one_loopHomologyZero


/-! ### The end point criterion -/

section Endpoint

/-- Every point of the sphere `Sⁿ` lies in its `n`-skeleton. -/
private theorem mem_skeletonLT_sphere (x : Sph) :
    letI := TopCat.sphereRelCWComplex h
    x ∈ (skeletonLT (univ : Set Sph) ((m + 2 + 1 : ℕ) : ℕ∞) : Set Sph) := by
  let _ := TopCat.sphereRelCWComplex h
  rw [TopCat.skeletonLT_sphereRelCWComplex_of_lt h (k := m + 2 + 1) (by omega)]
  exact mem_univ x

/-- The `n`-skeleton of the CW structure of the sphere `Sⁿ` is the whole sphere: the inclusion of
`Sⁿ` into it. -/
private def sphereToTopSkeleton :
    letI := TopCat.sphereRelCWComplex h
    C(Sph, skeletonLT (univ : Set Sph) ((m + 2 + 1 : ℕ) : ℕ∞)) :=
  letI := TopCat.sphereRelCWComplex h
  ⟨fun x ↦ ⟨x, mem_skeletonLT_sphere h x⟩, continuous_id.subtype_mk _⟩

/-- The pole lies in the `(n - 1)`-skeleton of the CW structure of the sphere `Sⁿ`. -/
private theorem spherePolePoint_mem_skeletonLT :
    letI := TopCat.sphereRelCWComplex h
    spherePolePoint h ∈ (skeletonLT (univ : Set Sph) ((m + 2 : ℕ) : ℕ∞) : Set Sph) := by
  let _ := TopCat.sphereRelCWComplex h
  rw [TopCat.skeletonLT_sphereRelCWComplex h (k := m + 2) (by omega) le_rfl]
  exact mem_singleton _

/-- The end point of a Moore path from the pole, as a map from the pair `(P_b Sⁿ, Ω_b Sⁿ)` of the
based paths and the loops to the pair `(Sⁿ, {b})` of the last two skeleta of the sphere. -/
private def sphereEndpointPairMap :
    letI := TopCat.sphereRelCWComplex h
    MoorePathFrom.loopPair Sph (spherePolePoint h) ⟶ skeletonPair (univ : Set Sph) (m + 2) :=
  letI := TopCat.sphereRelCWComplex h
  TopPair.ofHom (TopCat.ofHom ((sphereToTopSkeleton h).comp
      (MoorePathFrom.endpoint Sph (spherePolePoint h))))
    (TopCat.ofHom (ContinuousMap.const _ ⟨spherePolePoint h, spherePolePoint_mem_skeletonLT h⟩))
    (by
      ext ω
      exact Subtype.ext (MooreLoopSpace.endpoint_toMoorePathFrom ω).symm)

/-- The ambient map of `sphereEndpointPairMap` is the end point followed by the inclusion of the
sphere into its `n`-skeleton. -/
@[simp]
private theorem hom_fst_sphereEndpointPairMap :
    letI := TopCat.sphereRelCWComplex h
    (TopPair.Hom.fst (sphereEndpointPairMap h)).hom =
      (sphereToTopSkeleton h).comp (MoorePathFrom.endpoint Sph (spherePolePoint h)) :=
  rfl

/-- The characteristic map of the top cell, read in the `n`-skeleton, is its characteristic
cube. -/
private theorem sphereToTopSkeleton_comp_sphereCubeMap :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    (sphereToTopSkeleton h).comp (sphereCubeMap h) =
      skeletonCellCube (univ : Set Sph) (m + 2) default := by
  let _ := TopCat.sphereRelCWComplex h
  let _ := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  have key := subtypeVal_comp_skeletonCellCube (univ : Set Sph) (m + 2) default
  refine ContinuousMap.ext fun d ↦ Subtype.ext ?_
  refine (sphereCubeMap_apply h d).trans ?_
  rw [sigmaCellMap_apply]
  refine (cellCube_apply _ _ d).symm.trans ?_
  exact (congrFun (congrArg DFunLike.coe key) d).symm

/-- The end point of the path cube of the top cell is its characteristic cube, read in the
`n`-skeleton. -/
private theorem sphereToTopSkeleton_comp_endpoint_comp_spherePathCube :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    ((sphereToTopSkeleton h).comp (MoorePathFrom.endpoint Sph (spherePolePoint h))).comp
      (spherePathCube h) =
      skeletonCellCube (univ : Set Sph) (m + 2) default := by
  let _ := TopCat.sphereRelCWComplex h
  let _ := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  exact (ContinuousMap.comp_assoc _ _ _).trans ((congrArg _ (endpoint_comp_spherePathCube h)).trans
    (sphereToTopSkeleton_comp_sphereCubeMap h))

/-- The characteristic cube of the top cell, reindexed to degree `0 + n`, represents a class `ν` of
`H_n(Sⁿ, {b}; k)` with `r • ν = 0` only for `r = 0`: before reindexing, its class is the basis
vector of the top cell (`TauCeti.cellCubeBasis`). -/
private theorem exists_isCubicalRepresentative_cast_ofCube_skeletonCellCube :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    ∃ ν, (skeletonPair (univ : Set Sph) (m + 1 + 1)).IsCubicalRepresentative k
        (NormalizedCubicalChain.cast k (Nat.zero_add (m + 1 + 1)).symm
          (NormalizedCubicalChain.ofCube _ k
            (skeletonCellCube (univ : Set Sph) (m + 1 + 1) default)))
        ν ∧ ∀ r : k, r • ν = 0 → r = 0 := by
  let _ := TopCat.sphereRelCWComplex h
  let _ := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  -- Generalize the target degree to reindex along `rfl`.
  suffices H : ∀ n (hn : m + 1 + 1 = n),
      ∃ ν, (skeletonPair (univ : Set Sph) (m + 1 + 1)).IsCubicalRepresentative k
        (NormalizedCubicalChain.cast k hn
          (NormalizedCubicalChain.ofCube _ k
            (skeletonCellCube (univ : Set Sph) (m + 1 + 1) default)))
        ν ∧ ∀ r : k, r • ν = 0 → r = 0 from H _ _
  rintro n rfl
  have hrep := isCubicalRepresentative_ofCube_skeletonCellCube (univ : Set Sph) k (m + 1) default
  rw [NormalizedCubicalChain.cast_rfl]
  refine ⟨_, hrep, fun r hr ↦ ?_⟩
  have h1 := congrArg (fun v ↦ (cellCubeBasis (univ : Set Sph) k (m + 1)).repr v default) hr
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] using h1

/-- The end point does not see the loops: it sends `a · σ`, for a `0`-chain `a` of the loops and
the path cube `σ`, to `ε(a)` times the characteristic cube of the top cell. -/
private theorem map_endpoint_leftAct_spherePathCube
    (a : NormalizedCubicalChain (MooreLoopSpace Sph (spherePolePoint h)) k 0) :
    letI := TopCat.sphereRelCWComplex h
    letI := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
    NormalizedCubicalChain.map k (TopPair.Hom.fst (sphereEndpointPairMap h)).hom
        (0 + (m + 1 + 1))
        (NormalizedCubicalChain.leftAct (MooreLoopSpace Sph (spherePolePoint h))
          (MoorePathFrom Sph (spherePolePoint h)) k 0 (m + 1 + 1) a
          (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
            (spherePathCube h))) =
      NormalizedCubicalChain.augment _ k a • NormalizedCubicalChain.cast k (Nat.zero_add _).symm
        (NormalizedCubicalChain.ofCube _ k
          (skeletonCellCube (univ : Set Sph) (m + 2) default)) := by
  let _ := TopCat.sphereRelCWComplex h
  let _ := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  -- The ambient map is the end point followed by the inclusion into the `n`-skeleton; `change`
  -- reads the spaces of the pairs `MoorePathFrom.loopPair` and `skeletonPair` as such.
  rw [hom_fst_sphereEndpointPairMap]
  change NormalizedCubicalChain.map k
    ((sphereToTopSkeleton h).comp (MoorePathFrom.endpoint Sph (spherePolePoint h))) _ _ = _
  rw [map_leftAct_eq_map_leftAct_map_const_one
      ((sphereToTopSkeleton h).comp (MoorePathFrom.endpoint Sph (spherePolePoint h)))
      (fun ω γ ↦ congrArg (sphereToTopSkeleton h) (MoorePathFrom.endpoint_leftAct ω γ)),
    NormalizedCubicalChain.map_const_zero, ← NormalizedCubicalChain.one_def, map_smul,
    LinearMap.smul_apply, map_smul]
  congr 1
  have h1 := NormalizedCubicalChain.one_leftAct (G := MooreLoopSpace Sph (spherePolePoint h))
    (R := k) (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
      (spherePathCube h))
  have h2 : NormalizedCubicalChain.leftAct (MooreLoopSpace Sph (spherePolePoint h))
        (MoorePathFrom Sph (spherePolePoint h)) k 0 (m + 1 + 1)
        (NormalizedCubicalChain.one (MooreLoopSpace Sph (spherePolePoint h)) k)
        (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
          (spherePathCube h)) =
      NormalizedCubicalChain.cast k (Nat.zero_add _).symm
        (NormalizedCubicalChain.ofCube (MoorePathFrom Sph (spherePolePoint h)) k
          (spherePathCube h)) := by
    conv_rhs => rw [← h1]
    rw [NormalizedCubicalChain.cast_cast, NormalizedCubicalChain.cast_rfl]
  rw [h2, NormalizedCubicalChain.map_cast]
  congr 1
  exact (NormalizedCubicalChain.map_ofCube _ _ _).trans
    (congrArg _ (sphereToTopSkeleton_comp_endpoint_comp_spherePathCube h))

/-- **The end point detects the top relative homology of the based paths of the sphere.** The map
`H_n(P_b Sⁿ, Ω_b Sⁿ; k) → H_n(Sⁿ, {b}; k)` induced by the end point is injective. A relative class
comes from a class `[z]` of `H_0(Ω_b Sⁿ; k)` through the cell isomorphism and excision, represented
by `z · σ` for the path cube `σ`; its end point is `ε(z)` times the characteristic cube of the top
cell, a basis vector of `H_n(Sⁿ, {b}; k)`, and `ε(z) = 0` forces `[z] = 0` since the loops are path
connected. -/
private theorem injective_homologyMap_sphereEndpointPairMap :
    letI := TopCat.sphereRelCWComplex h
    Function.Injective (homologyMap (TopPair.cubicalChainComplexMap k (sphereEndpointPairMap h))
      (m + 1 + 1)).hom := by
  let _ := TopCat.sphereRelCWComplex h
  let _ := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  have := simplyConnectedSpace_sphere_of_lt_finrank (E := EuclideanSpace ℝ ι)
    (by rw [finrank_euclideanSpace, h]; omega) 0 zero_le_one
  let K := (normalizedCubicalChainComplex k).obj
    (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))
  let e := sphereEndpointPairMap h
  -- The cell isomorphism lives in degree `0 + n`; prove injectivity there.
  suffices H : ∀ n, 0 + (m + 1 + 1) = n →
      Function.Injective (homologyMap (TopPair.cubicalChainComplexMap k e) n).hom from
    H _ (Nat.zero_add _)
  rintro n rfl
  refine (injective_iff_map_eq_zero _).2 fun μ hμ ↦ ?_
  -- Write `μ` as the image of the class of a zero chain `a` of the loops.
  have := isIso_homologyMap_sphereCubePairToLoopPair h k (0 + (m + 1 + 1))
  let Φ := MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (sphereCubePaths h)
      (source_sphereCubePaths h) (target_sphereCubePaths h) k 0 ≪≫ₗ
    (asIso (homologyMap (TopPair.cubicalChainComplexMap k (sphereCubePairToLoopPair h))
      (0 + (m + 1 + 1)))).toLinearEquiv
  obtain ⟨a, ha⟩ := loopHomologyZeroπ_surjective (X := Sph) (x := spherePolePoint h) (R := k)
    (Φ.symm μ)
  have hμa : μ = Φ (loopHomologyZeroπ Sph (spherePolePoint h) k a) := by
    rw [ha, LinearEquiv.apply_symm_apply]
  let z : K.cycles 0 := K.cycles₀Iso.inv a
  have hz : (K.iCycles 0).hom z = a := ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply K a
  -- `z · σ` represents `μ`, so its end point represents the image of `μ`.
  have hrep := (isCubicalRepresentative_leftAct_spherePathCube h k 0 z).map e
  rw [hz] at hrep
  have hμz : homologyMap (TopPair.cubicalChainComplexMap k (sphereCubePairToLoopPair h))
      (0 + (m + 1 + 1)) (MoorePathPullback.cubicalHomologyCubeBoundaryEquiv (sphereCubePaths h)
        (source_sphereCubePaths h) (target_sphereCubePaths h) k 0 ((K.homologyπ 0).hom z)) = μ := by
    rw [hμa, loopHomologyZeroπ_apply]
    -- `Φ` is by definition the composite of the two maps, and `z` is `K.cycles₀Iso.inv a`.
    rfl
  rw [hμz, hμ] at hrep
  -- The end point does not see the loops: it sends `a · σ` to `ε(a)` times the characteristic cube.
  replace hrep := map_endpoint_leftAct_spherePathCube h k a ▸ hrep
  -- The characteristic cube represents a basis vector of `H_n(Sⁿ, {b}; k)`, so `ε(a) = 0`.
  obtain ⟨ν, hν, hνr⟩ := exists_isCubicalRepresentative_cast_ofCube_skeletonCellCube h k
  have hε := hνr _ ((hν.smul (NormalizedCubicalChain.augment _ k a)).unique hrep)
  -- So `a` is a boundary, and `μ = 0`.
  rw [hμa, (loopHomologyZeroπ_eq_zero_iff a).2
    (loopZeroChain_mem_range_boundary_of_augment_eq_zero hε), map_zero]

/-- For a chain `C` of paths bounding an `(n - 1)`-cycle `c` of the loops, `C - u σ`, for the path
cube `σ`, is a relative cycle of `(P_b Sⁿ, Ω_b Sⁿ)` whose connecting class is that of `c - u x`. -/
private theorem exists_isCubicalRepresentative_sub_smul_spherePathCube
    (c : ((normalizedCubicalChainComplex k).obj
      (MoorePathFrom.loopPair Sph (spherePolePoint h)).snd).cycles (m + 1))
    (C : NormalizedCubicalChain (MoorePathFrom.loopPair Sph (spherePolePoint h)).fst k (m + 1 + 1))
    (hC : NormalizedCubicalChain.boundary _ k (m + 1) C =
      NormalizedCubicalChain.map k (MoorePathFrom.loopPair Sph (spherePolePoint h)).map.hom
        (m + 1) ((((normalizedCubicalChainComplex k).obj _).iCycles (m + 1)).hom c))
    (u : k) :
    ∃ μ, (MoorePathFrom.loopPair Sph (spherePolePoint h)).IsCubicalRepresentative k
        (C - u • NormalizedCubicalChain.ofCube _ k (spherePathCube h)) μ ∧
      ((MoorePathFrom.loopPair Sph (spherePolePoint h)).cubicalHomologyδ k (m + 1 + 1)
          (m + 1)).hom μ =
        (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom c -
          u • (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom
            (sphereAttachingCycle h k) := by
  let P := MoorePathFrom.loopPair Sph (spherePolePoint h)
  let K := (normalizedCubicalChainComplex k).obj P.snd
  let x : K.cycles (m + 1) := sphereAttachingCycle h k
  let s : NormalizedCubicalChain P.fst k (m + 1 + 1) :=
    NormalizedCubicalChain.ofCube _ k (spherePathCube h)
  let A : NormalizedCubicalChain P.snd k (m + 1) := (K.iCycles (m + 1)).hom c
  let B : NormalizedCubicalChain P.snd k (m + 1) := (K.iCycles (m + 1)).hom x
  -- The chains of `K` are those of `P.snd`; `rfl` identifies the two subtractions.
  have hAB : (K.iCycles (m + 1)).hom (c - u • x) = A - u • B := by
    rw [map_sub, map_smul]
    rfl
  have hs : NormalizedCubicalChain.boundary P.fst k (m + 1) s =
      NormalizedCubicalChain.map k P.map.hom (m + 1) B := boundary_ofCube_spherePathCube h k
  have hD : NormalizedCubicalChain.map k P.map.hom (m + 1) ((K.iCycles (m + 1)).hom (c - u • x)) =
      NormalizedCubicalChain.boundary P.fst k (m + 1) (C - u • s) := by
    rw [hAB, map_sub, map_smul, map_sub, map_smul, hs]
    exact congrArg (· - _) hC.symm
  obtain ⟨μ, hμ⟩ := TopPair.exists_isCubicalRepresentative_of_d_mem (P := P) (C - u • s)
    ⟨(K.iCycles (m + 1)).hom (c - u • x),
      (normalizedCubicalChainComplex_map_f_apply _ _ _).trans
        (hD.trans (normalizedCubicalChainComplex_obj_d_apply _ _ _).symm)⟩
  exact ⟨μ, hμ, (hμ.cubicalHomologyδ_eq (c - u • x) hD).trans (by rw [map_sub, map_smul])⟩

/-- If the end point of a chain `C` of paths is `u` times the characteristic map of the top cell up
to a boundary `∂ E`, then the end point of `C - u σ`, for the path cube `σ`, is the boundary of
the push-forward of `E`, read in the `n`-skeleton. -/
private theorem map_endpoint_sub_smul_spherePathCube
    (C : NormalizedCubicalChain (MoorePathFrom.loopPair Sph (spherePolePoint h)).fst k (m + 1 + 1))
    (u : k) (E : NormalizedCubicalChain Sph k (m + 1 + 1 + 1))
    (hE : NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h))
        (m + 1 + 1) C =
      u • NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) +
        NormalizedCubicalChain.boundary Sph k (m + 1 + 1) E) :
    letI := TopCat.sphereRelCWComplex h
    NormalizedCubicalChain.map k (TopPair.Hom.fst (sphereEndpointPairMap h)).hom (m + 1 + 1)
        (C - u • NormalizedCubicalChain.ofCube _ k (spherePathCube h)) =
      NormalizedCubicalChain.boundary _ k (m + 1 + 1)
        (NormalizedCubicalChain.map k (sphereToTopSkeleton h) _ E) := by
  let _ := TopCat.sphereRelCWComplex h
  let _ := TopCat.uniqueCellSphereRelCWComplex h (n := m + 2) (by omega)
  have hfC : NormalizedCubicalChain.map k (TopPair.Hom.fst (sphereEndpointPairMap h)).hom
      (m + 1 + 1) C =
      NormalizedCubicalChain.map k (sphereToTopSkeleton h) (m + 1 + 1)
        (u • NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) +
          NormalizedCubicalChain.boundary Sph k (m + 1 + 1) E) := by
    rw [← hE, hom_fst_sphereEndpointPairMap]
    exact LinearMap.congr_fun (NormalizedCubicalChain.map_comp k (sphereToTopSkeleton h)
      (MoorePathFrom.endpoint Sph (spherePolePoint h)) (m + 1 + 1)) C
  have hfs : NormalizedCubicalChain.map k (TopPair.Hom.fst (sphereEndpointPairMap h)).hom
        (m + 1 + 1) (NormalizedCubicalChain.ofCube _ k (spherePathCube h)) =
      NormalizedCubicalChain.map k (sphereToTopSkeleton h) (m + 1 + 1)
        (NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h)) := by
    rw [NormalizedCubicalChain.map_ofCube, NormalizedCubicalChain.map_ofCube,
      sphereToTopSkeleton_comp_sphereCubeMap, hom_fst_sphereEndpointPairMap]
    exact congrArg _ (sphereToTopSkeleton_comp_endpoint_comp_spherePathCube h)
  rw [map_sub, map_smul, hfC, hfs, map_add, map_smul]
  exact (add_sub_cancel_left _ _).trans (NormalizedCubicalChain.map_boundary_apply _ _ _)

/-- If the end point of a chain of paths bounding `c` is homologous to `u` times the characteristic
cube, then `c` is homologous to `u` times the attaching cycle: the end point detects the relative
class of `C - u σ`, for the path cube `σ`, which therefore vanishes. -/
private theorem homologyπ_eq_smul_homologyπ_sphereAttachingCycle_of_endpoint
    (c : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (m + 1))
    (C : NormalizedCubicalChain (MoorePathFrom Sph (spherePolePoint h)) k (m + 1 + 1))
    (hC : NormalizedCubicalChain.boundary _ k (m + 1) C =
      NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h))
        (m + 1) ((((normalizedCubicalChainComplex k).obj _).iCycles (m + 1)).hom c))
    (u : k) (E : NormalizedCubicalChain Sph k (m + 1 + 1 + 1))
    (hE : NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h))
        (m + 1 + 1) C =
      u • NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) +
        NormalizedCubicalChain.boundary Sph k (m + 1 + 1) E) :
    (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom c =
      u • (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom
        (sphereAttachingCycle h k) := by
  let _ := TopCat.sphereRelCWComplex h
  let e := sphereEndpointPairMap h
  -- `MoorePathFrom.loopPair` is an `abbrev`: its two spaces are the paths and the loops, and its
  -- map is `MooreLoopSpace.toMoorePathFrom`, so `c`, `C` and `hC` are read in the pair.
  obtain ⟨μ, hμ, hδ⟩ := exists_isCubicalRepresentative_sub_smul_spherePathCube h k c C hC u
  -- The end point of `C - u σ` is a boundary of `Sⁿ`, so the image of `μ` vanishes.
  have he : homologyMap (TopPair.cubicalChainComplexMap k e) (m + 1 + 1) μ = 0 := by
    have hrep : (skeletonPair (univ : Set Sph) (m + 2)).IsCubicalRepresentative k
        (NormalizedCubicalChain.boundary _ k (m + 1 + 1)
          (NormalizedCubicalChain.map k (sphereToTopSkeleton h) _ E))
        (homologyMap (TopPair.cubicalChainComplexMap k e) (m + 1 + 1) μ) :=
      map_endpoint_sub_smul_spherePathCube h k C u E hE ▸ hμ.map e
    refine hrep.eq_zero_iff.2 ⟨NormalizedCubicalChain.map k (sphereToTopSkeleton h) _ E, ?_⟩
    convert Submodule.zero_mem _ using 1
    exact sub_eq_zero.2 (normalizedCubicalChainComplex_obj_d_apply _ _ _).symm
  have hμ0 : μ = 0 :=
    injective_homologyMap_sphereEndpointPairMap h k (he.trans (map_zero _).symm)
  rw [hμ0, map_zero] at hδ
  exact sub_eq_zero.1 hδ.symm

/-- If a chain `F` of paths bounds `C - u σ - y`, for the path cube `σ` and a chain `y` of the
loops, then the end point of `C` is `u` times the characteristic map of the top cell up to the
boundary of the end point of `F`: the end point sends `σ` to the characteristic map and the loops of
positive dimension to degenerate cubes. -/
private theorem map_endpoint_eq_of_boundary_eq
    (C : NormalizedCubicalChain (MoorePathFrom.loopPair Sph (spherePolePoint h)).fst k (m + 1 + 1))
    (u : k)
    (y : NormalizedCubicalChain (MoorePathFrom.loopPair Sph (spherePolePoint h)).snd k (m + 1 + 1))
    (F : NormalizedCubicalChain (MoorePathFrom.loopPair Sph (spherePolePoint h)).fst k
      (m + 1 + 1 + 1))
    (hF : NormalizedCubicalChain.boundary _ k (m + 1 + 1) F =
      C - u • NormalizedCubicalChain.ofCube _ k (spherePathCube h) -
        NormalizedCubicalChain.map k (MoorePathFrom.loopPair Sph (spherePolePoint h)).map.hom
          (m + 1 + 1) y) :
    NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h)) (m + 1 + 1) C =
      u • NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) +
        NormalizedCubicalChain.boundary Sph k (m + 1 + 1)
          (NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h)) _ F) := by
  let P := MoorePathFrom.loopPair Sph (spherePolePoint h)
  let ev : C(P.fst, Sph) := MoorePathFrom.endpoint Sph (spherePolePoint h)
  let s : NormalizedCubicalChain P.fst k (m + 1 + 1) :=
    NormalizedCubicalChain.ofCube _ k (spherePathCube h)
  have hev : ev.comp P.map.hom = ContinuousMap.const _ (spherePolePoint h) :=
    ContinuousMap.ext fun ω ↦ MooreLoopSpace.endpoint_toMoorePathFrom ω
  have hy0 : NormalizedCubicalChain.map k ev (m + 1 + 1)
      (NormalizedCubicalChain.map k P.map.hom (m + 1 + 1) y) = 0 := by
    rw [← LinearMap.comp_apply, ← NormalizedCubicalChain.map_comp, hev,
      NormalizedCubicalChain.map_const_succ, LinearMap.zero_apply]
  have hσ : NormalizedCubicalChain.map k ev (m + 1 + 1) s =
      NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) :=
    map_endpoint_ofCube_spherePathCube h k
  have e1 : NormalizedCubicalChain.map k ev (m + 1 + 1)
      (C - u • s - NormalizedCubicalChain.map k P.map.hom (m + 1 + 1) y) =
        NormalizedCubicalChain.boundary Sph k (m + 1 + 1) (NormalizedCubicalChain.map k ev _ F) :=
    (congrArg _ hF.symm).trans (NormalizedCubicalChain.map_boundary_apply _ _ _)
  have e2 : NormalizedCubicalChain.map k ev (m + 1 + 1) C =
      NormalizedCubicalChain.map k ev (m + 1 + 1)
          (C - u • s - NormalizedCubicalChain.map k P.map.hom (m + 1 + 1) y) +
        u • NormalizedCubicalChain.map k ev (m + 1 + 1) s +
        NormalizedCubicalChain.map k ev (m + 1 + 1)
          (NormalizedCubicalChain.map k P.map.hom (m + 1 + 1) y) := by
    rw [map_sub, map_sub, map_smul]
    abel
  refine e2.trans ?_
  simp only [e1, hσ, hy0, add_zero]
  exact add_comm _ _

/-- If `c` is homologous to `u` times the attaching cycle, then the end point of any chain of paths
bounding `c` is homologous to `u` times the characteristic cube: with `c - u x = ∂ y`, the chain
`C - u σ - y` is a cycle of the contractible based path space, hence a boundary `∂ F`, and the end
point sends `σ` to the characteristic cube and the loops `y` to degenerate cubes. -/
private theorem exists_endpoint_eq_of_homologyπ_eq_smul
    (c : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (m + 1))
    (C : NormalizedCubicalChain (MoorePathFrom Sph (spherePolePoint h)) k (m + 1 + 1))
    (hC : NormalizedCubicalChain.boundary _ k (m + 1) C =
      NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h))
        (m + 1) ((((normalizedCubicalChainComplex k).obj _).iCycles (m + 1)).hom c))
    (u : k)
    (hc : (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom c =
      u • (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom
        (sphereAttachingCycle h k)) :
    ∃ E : NormalizedCubicalChain Sph k (m + 1 + 1 + 1),
      NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h)) (m + 1 + 1) C =
        u • NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) +
          NormalizedCubicalChain.boundary Sph k (m + 1 + 1) E := by
  let P := MoorePathFrom.loopPair Sph (spherePolePoint h)
  let K := (normalizedCubicalChainComplex k).obj
    (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))
  let x : K.cycles (m + 1) := sphereAttachingCycle h k
  -- `MoorePathFrom.loopPair` is an `abbrev`: its two spaces are the paths and the loops, and its
  -- map is `MooreLoopSpace.toMoorePathFrom`; `C'`, `y'` and `hC'` read `C`, `y` and `hC` in the
  -- pair.
  let C' : NormalizedCubicalChain P.fst k (m + 1 + 1) := C
  let s : NormalizedCubicalChain P.fst k (m + 1 + 1) :=
    NormalizedCubicalChain.ofCube _ k (spherePathCube h)
  let A : NormalizedCubicalChain P.snd k (m + 1) := (K.iCycles (m + 1)).hom c
  let B : NormalizedCubicalChain P.snd k (m + 1) := (K.iCycles (m + 1)).hom x
  -- `c - u x` is the boundary of a chain `y` of the loops.
  obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_iff (m := m + 1 + 1) (by simp) c (u • x)).1
    (hc.trans (map_smul _ u x).symm)
  let y' : NormalizedCubicalChain P.snd k (m + 1 + 1) := y
  have hy' : NormalizedCubicalChain.boundary P.snd k (m + 1) y' = A - u • B := by
    refine (normalizedCubicalChainComplex_obj_d_apply _ _ _).symm.trans (hy.trans ?_)
    rw [map_smul]
    -- The chains of `K` are those of `P.snd`; `rfl` identifies the two subtractions.
    rfl
  have hC' : NormalizedCubicalChain.boundary P.fst k (m + 1) C' =
      NormalizedCubicalChain.map k P.map.hom (m + 1) A := hC
  have hs : NormalizedCubicalChain.boundary P.fst k (m + 1) s =
      NormalizedCubicalChain.map k P.map.hom (m + 1) B := boundary_ofCube_spherePathCube h k
  -- `C - u σ - y` is a cycle of the contractible based path space, hence a boundary.
  have : ContractibleSpace P.fst :=
    inferInstanceAs (ContractibleSpace (MoorePathFrom Sph (spherePolePoint h)))
  have hD : NormalizedCubicalChain.boundary P.fst k (m + 1)
      (C' - u • s - NormalizedCubicalChain.map k P.map.hom (m + 1 + 1) y') = 0 := by
    rw [map_sub, map_sub, map_smul, hC', hs, ← NormalizedCubicalChain.map_boundary_apply, hy',
      map_sub, map_smul, sub_self]
  obtain ⟨F, hF⟩ := NormalizedCubicalChain.exists_boundary_eq_of_boundary_eq_zero k hD
  -- Its end point is the boundary of the end point of `F`.
  exact ⟨_, map_endpoint_eq_of_boundary_eq h k C u y' F hF⟩

/-- **The end point criterion for the attaching class of the sphere.** Let `c` be an
`(n - 1)`-cycle of the Moore loops at the pole of the sphere `Sⁿ`, `n = m + 2`, and `C` an `n`-chain
of the Moore paths from the pole whose boundary is `c`, read in the paths; such a chain always
exists, since the based path space is contractible. Then `c` is homologous to `u` times the
attaching cycle (`TauCeti.sphereAttachingCycle`) exactly when the push-forward of `C` along the end
point is homologous in `Sⁿ` to `u` times the characteristic map of the top cell
(`TauCeti.sphereCubeMap`). -/
theorem homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff
    (c : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace Sph (spherePolePoint h)))).cycles (m + 1))
    (C : NormalizedCubicalChain (MoorePathFrom Sph (spherePolePoint h)) k (m + 1 + 1))
    (hC : NormalizedCubicalChain.boundary _ k (m + 1) C =
      NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := spherePolePoint h))
        (m + 1) ((((normalizedCubicalChainComplex k).obj _).iCycles (m + 1)).hom c))
    (u : k) :
    (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom c =
        u • (((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)).hom
          (sphereAttachingCycle h k) ↔
      ∃ E : NormalizedCubicalChain Sph k (m + 1 + 1 + 1),
        NormalizedCubicalChain.map k (MoorePathFrom.endpoint Sph (spherePolePoint h)) (m + 1 + 1)
          C = u • NormalizedCubicalChain.ofCube Sph k (sphereCubeMap h) +
            NormalizedCubicalChain.boundary Sph k (m + 1 + 1) E :=
  ⟨exists_endpoint_eq_of_homologyπ_eq_smul h k c C hC u, fun ⟨E, hE⟩ ↦
    homologyπ_eq_smul_homologyπ_sphereAttachingCycle_of_endpoint h k c C hC u E hE⟩

end Endpoint

end TauCeti
