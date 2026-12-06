/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Suspension
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.PathLoop
public import TauCeti.Geometry.Manifold.Morse.Sphere.Sweep

/-!
# The Barraud–Cornea entry of the sphere is a unit multiple of the attaching cycle

Let `X` be a pseudo-gradient adapted to the height function on the unit sphere `Sⁿ`, `n = m + 2`,
with north pole `p` and south pole `q`, and let `S` be a twisting chain system on its trajectory
spaces. The Barraud–Cornea cocycle of `S`, evaluated into the Moore loops at the pole `b` of the CW
structure through a map `θ : Sⁿ → Sⁿ` sending both critical points to `b`, has a single entry, an
`(n - 1)`-cycle of the loops. It is homologous to `a x` for some scalar `a` and the attaching cycle
`x` of the top cell
(`TauCeti.IsAdaptedPseudoGradient.exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m`).
This file proves that `a` is a unit as soon as `θ` is homotopic to the identity and the chain of `S`
on the trajectory space `L(p, q) ≅ Sⁿ⁻¹` represents a class generating its local homology at some
trajectory, as a fundamental class does
(`TauCeti.IsAdaptedPseudoGradient.isUnit_of_barraudCorneaCocycle_m_eq_smul_add`). So the DG Morse
homology of the sphere with coefficients in the chains on its Moore loops, the DG local system of
the path fibration, is the homology of a point, with no hypothesis on the coefficient
(`isZero_dgMorseComplex_loopChain_homology_sphereHeight_of_homotopic` and
`dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

The coefficient `a` is read off by the homology suspension `H_{n-1}(Ω_b Sⁿ) ⟶ Hₙ(Sⁿ, {b})`: the
class of the entry is `a [x]` exactly when minus the sweep of its loops represents `a [χ]`, for the
characteristic cube `χ` of the top cell
(`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative`). The loops
of the entry are the trajectories, parametrized by the height and mapped by `θ`, so their sweep is
the sweep `(t, w) ↦ w(t)` of the trajectories followed by `θ`, chain by chain
(`TauCeti.IsAdaptedPseudoGradient.map_endpoint_cone_map_eq_cast_map_crossProduct`). The sweep of a
fundamental class generates `Hₙ(Sⁿ, {p, q})`
(`TauCeti.IsAdaptedPseudoGradient.span_homologyMap_sphereHeightCubeSweep_poles_eq_top`), and `θ`,
homotopic to the identity, carries generators of `Hₙ(Sⁿ, {p, q})` to generators of `Hₙ(Sⁿ, {b})`
(`TauCeti.span_homologyMap_ofSubsetMap_eq_top_of_homotopic`). So `a [χ]` generates
`Hₙ(Sⁿ, {b}) ≅ k`, and `a` is a unit.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.map_endpoint_cone_map_eq_cast_map_crossProduct`: the sweep of
  the loops of an evaluated chain of trajectories is the sweep of the trajectories followed by `θ`.
* `TauCeti.IsAdaptedPseudoGradient.isUnit_of_barraudCorneaCocycle_m_eq_smul_add`: the coefficient
  of the Barraud–Cornea entry on the attaching cycle is a unit.
* `isZero_dgMorseComplex_loopChain_homology_sphereHeight_of_homotopic` and
  `dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the DG Morse homology of the sphere with coefficients in the
  chains on its Moore loops is `k` in degree `0` and vanishes in every other degree.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  Chapter IV.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology HomologicalComplex MonoidalCategory
open scoped unitInterval Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Sweep

variable {ι : Type} [Fintype ι] {m : ℕ}
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)] {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} {c : κ → ℝ}
  (hdense : Ioo (sphereHeight v (-v)) (sphereHeight v v) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] (θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, Y))

/-- **The sweep of the loops of an evaluated cube of trajectories.** Let `e` send each trajectory
`w` from the north to the south pole to a Moore path from `y₀` whose path is the trajectory,
parametrized by the height, mapped by `θ`. For a cube `s` of trajectories, the end points of the
cone on `e ∘ s` along the truncation of Moore paths form the cube `(t, d) ↦ θ (s d (t))`: the
sweep of the trajectories followed by `θ`, read on the cross product of the identity path with
`s`. -/
theorem endpoint_comp_cone_comp_eq_cast_comp_crossProduct {y₀ : Y} {r : ℕ}
    (e : C(hX.morseBrokenTrajectorySpace c v (-v), MoorePathFrom Y y₀))
    (he : ∀ w, (e w).toMoorePath = (hX.morseLevelPath (isMorse_sphereHeight v)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
        ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩).map θ)
    (s : SingularCube (hX.morseBrokenTrajectorySpace c v (-v)) r) :
    (MoorePathFrom.endpoint Y y₀).comp (SingularCube.cone MoorePathFrom.truncateHomotopy
      (e.comp s)) =
      SingularCube.cast (by omega) ((θ.comp (hX.sphereHeightCubeSweep hdense)).comp
        (SingularCube.crossProduct (upCube.{0} 1) s)) := by
  ext x
  simp only [ContinuousMap.comp_apply, MoorePathFrom.endpoint_cone_apply, he,
    SingularCube.cast_apply, sphereHeightCubeSweep_apply, SingularCube.crossProduct_apply]
  -- The coordinates of the cross product are the first coordinate and the tail of `x`.
  have h₁ : ((upCube 1) fun i ↦ (x ∘ Fin.cast (by omega)) (Fin.castAdd r i)).down 0 = x 0 := by
    simp only [upCube, ContinuousMap.coe_mk, Function.comp_apply]
    exact congrArg x (Fin.ext rfl)
  have h₂ : (fun j ↦ (x ∘ Fin.cast (by omega)) (Fin.natAdd 1 j)) = Fin.tail x := by
    funext j
    simp only [Function.comp_apply, Fin.tail]
    congr 1
    ext
    simp
  rw [h₁, h₂, sphereHeightSweep_eq_morseLevelPath_apply, MoorePath.length_map]
  exact MoorePath.map_apply θ _ _

/-- **The sweep of the loops of an evaluated chain of trajectories**, the chain form of
`TauCeti.IsAdaptedPseudoGradient.endpoint_comp_cone_comp_eq_cast_comp_crossProduct`: for a chain
`s` of trajectories, the end points of the cone on `e_♯ s` along the truncation of Moore paths are
the push-forward along the sweep followed by `θ` of the cross product of the identity path with
`s`. -/
theorem map_endpoint_cone_map_eq_cast_map_crossProduct {y₀ : Y} {r : ℕ} (k : Type) [CommRing k]
    (e : C(hX.morseBrokenTrajectorySpace c v (-v), MoorePathFrom Y y₀))
    (he : ∀ w, (e w).toMoorePath = (hX.morseLevelPath (isMorse_sphereHeight v)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
        ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩).map θ)
    (s : NormalizedCubicalChain (hX.morseBrokenTrajectorySpace c v (-v)) k r) :
    NormalizedCubicalChain.map k (MoorePathFrom.endpoint Y y₀) (r + 1)
        (NormalizedCubicalChain.cone k MoorePathFrom.truncateHomotopy r
          (NormalizedCubicalChain.map k e r s)) =
      NormalizedCubicalChain.cast k (by omega) (NormalizedCubicalChain.map k
        (θ.comp (hX.sphereHeightCubeSweep hdense)) (1 + r)
          (NormalizedCubicalChain.crossProduct _ _ k 1 r
            (NormalizedCubicalChain.ofCube _ k (upCube.{0} 1)) s)) := by
  induction s using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul t a ha => simp only [map_smul, ha]
  | ofCube s =>
    rw [NormalizedCubicalChain.map_ofCube, NormalizedCubicalChain.cone_ofCube,
      NormalizedCubicalChain.map_ofCube, NormalizedCubicalChain.crossProduct_ofCube,
      NormalizedCubicalChain.map_ofCube, NormalizedCubicalChain.cast_ofCube,
      endpoint_comp_cone_comp_eq_cast_comp_crossProduct hX hdense θ e he]

end Sweep

section Unit

variable {ι : Type} [Fintype ι] {m : ℕ}
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)] {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v)

variable (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k)

include hp hq in
/-- If the entry of the Barraud–Cornea cocycle of the sphere, the push-forward of a chain `s` of
trajectories to the Moore loops, is `a x + d y` for the attaching cycle `x`, then the push-forward
of `s` is a cycle `z` with class `a [x]`. -/
private theorem exists_homologyπ_eq_smul_of_barraudCorneaCocycle_m_eq_smul_add
    {s : NormalizedCubicalChain (hX.morseBrokenTrajectorySpace c p q) k (m + 1)}
    (hs : cubicalChainLof _ k (m + 1) s = S.chain p q) {a : k}
    {y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y) :
    ∃ z : ((normalizedCubicalChainComplex k).obj (TopCat.of
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)))).cycles (m + 1),
      ConcreteCategory.hom (iCycles ((normalizedCubicalChainComplex k).obj (TopCat.of
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)))) (m + 1)) z =
        NormalizedCubicalChain.map k
        ((hX.morseLoopEvaluation (isMorse_sphereHeight v) hdense hθ p q).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))) (m + 1) s ∧
      ((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1) z =
        a • ((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1)
          (sphereAttachingCycle h k) := by
  -- The entry is the push-forward of `s`, a cycle.
  have hentry : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      cubicalChainLof _ k (m + 1) (NormalizedCubicalChain.map k
        ((hX.morseLoopEvaluation (isMorse_sphereHeight v) hdense hθ p q).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))) (m + 1) s) := by
    rw [barraudCorneaCocycle_m, ← hs, cubicalChainSumMap_lof]
  have hd : cubicalChainDifferential _ k (cubicalChainLof _ k (m + 1) (NormalizedCubicalChain.map k
      ((hX.morseLoopEvaluation (isMorse_sphereHeight v) hdense hθ p q).comp
        (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))) (m + 1) s)) = 0 := by
    rw [← hentry]
    exact TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq
      (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S)
      (eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq)
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_cubicalChainDifferential_lof_eq_zero (m + 1) hd
  rw [normalizedCubicalChainComplexXEquiv_apply] at hz
  refine ⟨z, hz, ?_⟩
  -- In dimension `m + 1`, the push-forward of `s` is `a x + ∂ y`.
  have hcomp := congrArg (fun t ↦ t (m + 1)) (hentry.symm.trans hS)
  simp only [DirectSum.add_apply, DirectSum.smul_apply, cubicalChainDifferential_apply,
    cubicalChainLof, DirectSum.lof_apply] at hcomp
  -- The attaching cycle, read as a cycle of the chains on the Moore loops.
  obtain ⟨x, hx⟩ : ∃ x : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)))).cycles
        (m + 1), x = sphereAttachingCycle h k := ⟨_, rfl⟩
  have hcx : sphereAttachingChain h k (m + 1) = ConcreteCategory.hom
      (iCycles ((normalizedCubicalChainComplex k).obj (TopCat.of
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)))) (m + 1)) x := by
    rw [hx, sphereAttachingChain_def]
    exact DirectSum.lof_apply _ _ _
  rw [hcx] at hcomp
  have hza : ((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1) z =
      a • ((normalizedCubicalChainComplex k).obj _).homologyπ (m + 1) x := by
    rw [← map_smul]
    refine (normalizedCubicalChainComplex_homologyπ_eq_iff (m + 1) z _).2 ⟨y (m + 1 + 1), ?_⟩
    rw [map_smul, LinearEquiv.map_smul, normalizedCubicalChainComplexXEquiv_apply, hz, hcomp,
      normalizedCubicalChainComplexXEquiv_apply]
    abel
  subst hx
  exact hza

include hp hq in
/-- **The coefficient of the Barraud–Cornea entry of the sphere on the attaching cycle is a
unit.** Let `p` and `q` be the north and south poles of the height function on `Sⁿ`, `n = m + 2`,
as critical points, and `θ` a map homotopic to the identity and sending them to the pole `b` of the
CW structure. Suppose that the chain of `S` on the trajectory space `L(p, q) ≅ Sⁿ⁻¹` represents a
class `μ` generating the local homology of `L(p, q)` at some trajectory `w`, as a fundamental class
does. If the entry of the Barraud–Cornea cocycle at `(p, q)` is `a x + d y` for the attaching cycle
`x` of the top cell (`TauCeti.sphereAttachingChain`), then `a` is a unit. -/
theorem isUnit_of_barraudCorneaCocycle_m_eq_smul_add
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self w)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    {a : k} {y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y) :
    IsUnit a := by
  obtain ⟨s, hs, hsμ⟩ := (isRepresentingChain_iff _ _).1 hμS
  obtain ⟨z, hz, hza⟩ :=
    exists_homologyπ_eq_smul_of_barraudCorneaCocycle_m_eq_smul_add hp hq h hX hc hdense hθ S hs hS
  obtain ⟨p, hp'⟩ := p
  obtain ⟨q, hq'⟩ := q
  simp only at hp hq
  subst hp hq
  -- By the suspension, minus the sweep of the loops of `z` represents `a [χ]` in `Hₙ(Sⁿ, {b})`;
  -- it is minus the sweep of `s` followed by `θ`.
  have hsusp := (homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative h k
    z a).1 hza
  rw [hz, NormalizedCubicalChain.map_map, map_endpoint_cone_map_eq_cast_map_crossProduct hX
    (hdense ⟨p, hp'⟩ ⟨-p, hq'⟩) θ k _ (fun w ↦ by
      rw [ContinuousMap.comp_apply, MooreLoopSpace.toMoorePath_toMoorePathFrom,
        ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation]
      rfl), ← NormalizedCubicalChain.map_cast] at hsusp
  -- `θ` collapses the poles to `b`.
  have hθAB : MapsTo (TopCat.ofHom θ)
      ({p, -p} : Set (TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1))) {spherePolePoint h} := by
    rintro z (rfl | rfl | _)
    · exact hθ ⟨_, hp'⟩
    · exact hθ ⟨_, hq'⟩
  -- The source of the sweep is named as in `mapsTo_sphereHeightCubeSweep_prodSubspace_poles`, so
  -- that the classes below are syntactically those of the sweep.
  have hΦ : MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset
      (X := TopCat.of (ULift.{0} (I^(Fin 1)))) (range cubeOneInteriorEmbedding)ᶜ).fst ⊗
        (TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p (-p)))
          (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p (-p))ᶜ →
            hX.morseBrokenTrajectorySpace c p (-p)))ᶜ).fst))
      (hX.sphereHeightCubeSweep (hdense ⟨p, hp'⟩ ⟨-p, hq'⟩)) ≫ TopCat.ofHom θ) _ _ := fun _ hz ↦
    hθAB (hX.mapsTo_sphereHeightCubeSweep_prodSubspace_poles (hdense ⟨p, hp'⟩ ⟨-p, hq'⟩) hz)
  -- The sweep of `μ` followed by `θ` generates `Hₙ(Sⁿ, {b})`: the sweep generates `Hₙ(Sⁿ, {p, q})`,
  -- and `θ` is homotopic to the identity.
  have hgen := span_homologyMap_ofSubsetMap_eq_top_of_homotopic (k := k) (θ := TopCat.ofHom θ) hθh
    hθAB (d := m + 2) (by omega) (hX.span_homologyMap_sphereHeightCubeSweep_poles_eq_top
      (hdense ⟨p, hp'⟩ ⟨-p, hq'⟩) k (q := m + 1) (by omega) (by omega) μ w hμ)
  rw [TopPair.homologyMap_cubicalChainComplexMap_ofSubsetMap_apply_of_comp_eq
    (hX.mapsTo_sphereHeightCubeSweep_prodSubspace_poles _) hθAB hΦ rfl] at hgen
  -- The cross product of the identity path with `s` represents the Künneth class of `μ`, so the
  -- sweep of `s` followed by `θ` represents the generator above.
  have hsμ' : (TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p (-p)))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p (-p))ᶜ →
        hX.morseBrokenTrajectorySpace c p (-p)))ᶜ).IsCubicalRepresentative k s μ := hsμ
  have hrep := ((isCubicalRepresentative_ofCube_upCube_cubeOneInteriorClass k).crossProduct
    (by omega : 1 + (m + 1) = m + 2) hsμ').map (TopPair.ofSubsetMap _ hΦ)
  rw [TopPair.ofSubsetMap_fst _ hΦ] at hrep
  -- So `a [χ]` is minus this generator, and `[χ]` is a multiple `t • (-(a • [χ]))`.
  have hcl := hrep.neg.unique hsusp
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = ((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of
      (sphere (0 : EuclideanSpace ℝ ι) 1)))).cubicalChainComplex k).homologyπ (m + 2)
        (sphereCubeCycle h k) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := (Submodule.span_singleton_eq_top_iff k _).1 hgen χ
  have key : t • -(a • χ) = χ := by
    subst hχ
    rw [← hcl, neg_neg]
    -- `ht` carries the module structure through the ring `k` rather than the commutative ring.
    convert ht using 2
  rw [smul_neg, ← neg_smul, smul_smul] at key
  subst hχ
  exact IsUnit.of_mul_eq_one_right (-t)
    ((bijective_smul_homologyπ_sphereCubeCycle h k).1 (key.trans (one_smul k _).symm))

/-! ### The homology of a point -/

/-- The DG local system of the path fibration of `Sⁿ` at the pole `b`: the chains `C_*(Ω_b Sⁿ; k)`
on the Moore loops, a right DG module over themselves by right multiplication. -/
local notation "𝓛" => DGRightModuleCat.of (IsDGAlgebra.isDGRightModule
  (loopChain_isDGAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k))

include hp hq in
/-- **The DG Morse homology of the sphere with coefficients in the chains on its Moore loops
vanishes outside degree `0`**, for every map `θ` homotopic to the identity sending the poles to the
pole `b` and every twisting chain system representing a fundamental class of the trajectory space
`L(p, q)` in the sense of
`TauCeti.IsAdaptedPseudoGradient.isUnit_of_barraudCorneaCocycle_m_eq_smul_add`. With
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic`,
it is the homology of the contractible total space of the path fibration. -/
theorem isZero_dgMorseComplex_loopChain_homology_sphereHeight_of_homotopic
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self w)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    {j : ℤ} (hj : j ≠ 0) :
    IsZero ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).homology j) := by
  obtain ⟨a, y, hy⟩ :=
    exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m hp hq h hX hc hdense hθ S
  exact isZero_dgMorseComplex_loopChain_homology_sphereHeight hp hq h hX hc hdense hθ S
    (isUnit_of_barraudCorneaCocycle_m_eq_smul_add hp hq h hX hc hdense hθ S hθh hμS w hμ hy.symm)
    hy.symm hj

include hp hq in
/-- **The DG Morse homology of the sphere with coefficients in the chains on its Moore loops is `k`
in degree `0`**, under the hypotheses of
`isZero_dgMorseComplex_loopChain_homology_sphereHeight_of_homotopic`: the equivalence
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeight` for the
coefficient of the Barraud–Cornea entry on the attaching cycle, which is a unit. It sends the class
of a cycle to the augmentation of its coefficient of the south pole
(`dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic_homologyπ`). -/
def dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self w)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤) :
    (hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).homology 0 ≃ₗ[k] k :=
  dgMorseComplexLoopChainHomologyZeroEquivSphereHeight hp hq h hX hc hdense hθ S
    (isUnit_of_barraudCorneaCocycle_m_eq_smul_add hp hq h hX hc hdense hθ S hθh hμS w hμ
      (exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m hp hq h hX hc hdense hθ
        S).choose_spec.choose_spec.symm)
    (exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m hp hq h hX hc hdense hθ
      S).choose_spec.choose_spec.symm

include hp hq in
/-- The equivalence
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic`
sends the class of a cycle `z` to the augmentation of the coefficient of the south pole of its
vector, read through `TauCeti.twistedCochainComplexXEquiv`. -/
@[simp]
theorem dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic_homologyπ
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self w)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    (z : (hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).cycles 0) :
    dgMorseComplexLoopChainHomologyZeroEquivSphereHeightOfHomotopic hp hq h hX hc hdense hθ S hθh
        hμS w hμ ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).homologyπ 0 z) =
      loopChainAugmentation _ (spherePolePoint h) k
        ((twistedCochainComplexXEquiv
          (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).twisting
          (IsDGAlgebra.isDGRightModule (loopChain_isDGAlgebra _ (spherePolePoint h) k)) 0
          ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).iCycles 0 z) :
            criticalPoints (𝓡 (m + 2)) (sphereHeight v) →
              loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k) q) :=
  dgMorseComplexLoopChainHomologyZeroEquivSphereHeight_homologyπ hp hq h hX hc hdense hθ S _ _ z

end Unit

end IsAdaptedPseudoGradient

end TauCeti
