/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sphere
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.PontryaginThom.Point

/-!
# Shriek maps of collapses onto a sphere

For a map `f : M → N` of closed oriented manifolds of the same dimension, the projection formula
gives `f_* ∘ f_! = deg f • id` (`TauCeti.HomologicalOrientation.map_shriek_eq_degree_smul`). The
other composite `f_! ∘ f_*` is not `deg f • id` in general. It factors through the homology of
`N`, so it vanishes in every degree in which `N` has no homology
(`TauCeti.HomologicalOrientation.shriek_singularHomologyMap_eq_zero_of_isZero`).

The extreme case is a map `c : M → Sᵏ` of degree `±1` from a closed oriented `k`-manifold `M`,
such as the Pontryagin–Thom collapse of the complement of a coordinate ball
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`). Since `Sᵏ` has
no homology in degrees strictly between `0` and `k`, the composite `c_! ∘ c_*` vanishes there
(`TauCeti.HomologicalOrientation.exists_shriek_singularHomologyMap_eq_zero_sphere`), while
`deg c • id = ± id`.

For the torus `T² = S¹ × S¹` and a map `c : T² → S²` of degree `±1`, built as the collapse of the
complement of a disc, this kills `H₁(T²; L)`, which contains `H₀(S¹; L)` and so is nonzero for
nonzero coefficients (`TauCeti.not_isZero_singularHomology_sphere_prod`,
`TauCeti.not_isZero_singularHomology_zero`). So `c_! ∘ c_*` differs from `deg c • id` on
`H₁(T²; L)`
(`TauCeti.HomologicalOrientation.exists_shriek_singularHomologyMap_ne_degree_smul_torus`), although
`c_* ∘ c_! = deg c • id`.

## Main results

* `TauCeti.HomologicalOrientation.exists_shriek_singularHomologyMap_eq_zero_sphere`: a closed
  oriented `k`-manifold has a map `c` of degree `±1` onto `Sᵏ` with `c_! ∘ c_* = 0` in the degrees
  strictly between `0` and `k`.
* `TauCeti.HomologicalOrientation.exists_shriek_singularHomologyMap_ne_degree_smul_torus`: there
  is a map `c : T² → S²` of degree `±1` such that `c_! ∘ c_*` vanishes on `H₁(T²; L)`, so it is
  not `deg c • id`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (Poincaré
  duality) and Section 2.2 (the collapse of the complement of an open ball).
-/

public section

open CategoryTheory Limits AlgebraicTopology Metric Module Set

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt
attribute [local instance low] chartedSpaceProd

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {p q : ℕ}

/-- **A degree-`±1` map onto the sphere kills homology below the top degree.** A nonempty closed
oriented `k`-manifold `M` has a map `c : M → Sᵏ` of degree `±1` (built as the collapse of the
complement of a coordinate ball) such that `c_! ∘ c_*` vanishes on `H_q(M; L)` for `0 < q < k`,
since `Sᵏ` has no homology in these degrees. -/
theorem exists_shriek_singularHomologyMap_eq_zero_sphere [Nonempty M] {k : ℕ}
    (oM : HomologicalOrientation M E k) (hm : finrank ℝ E = k)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (EuclideanSpace ℝ (Fin k)) k)
    (L : ModuleCat.{0} ℤ) (hq : p + q = k) (hq₀ : q ≠ 0) (hqk : q ≠ k) :
    ∃ c : C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
      (oM.degree oS hm c = 1 ∨ oM.degree oS hm c = -1) ∧
        ∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of M),
          oM.shriek hm oS finrank_euclideanSpace_fin L c hq hq
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom c)).hom y) =
            0 := by
  obtain ⟨c, hc⟩ := exists_degree_eq_one_or_eq_neg_one_sphere oM oS hm (by omega)
  exact ⟨c, hc, oM.shriek_singularHomologyMap_eq_zero_of_isZero hm oS finrank_euclideanSpace_fin L c
    hq hq ((ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne L
      finrank_euclideanSpace_fin hq₀ hqk)⟩

/-- **A degree-`±1` map of the torus onto the sphere: `c_! ∘ c_*` is not `deg c • id`.** For any
orientations of the torus `T² = S¹ × S¹` and of `S²`, and nonzero coefficients `L`, there is a map
`c : T² → S²` of degree `±1` (built as the collapse of the complement of a disc; degree one after
reversing the orientation of `S²` if needed) such that `c_! ∘ c_*` vanishes on `H₁(T²; L)`, which
is nonzero; so `c_! ∘ c_*` differs from `deg c • id` there, although
`c_* ∘ c_! = deg c • id` (`TauCeti.HomologicalOrientation.map_shriek_eq_degree_smul`). -/
theorem exists_shriek_singularHomologyMap_ne_degree_smul_torus (L : ModuleCat.{0} ℤ)
    [Nontrivial L]
    (hT : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by simp)
    (oT : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) 2)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
      (EuclideanSpace ℝ (Fin 2)) 2) :
    ∃ c : C(sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1, sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1),
      (oT.degree oS hT c = 1 ∨ oT.degree oS hT c = -1) ∧
      (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)),
        oT.shriek hT oS finrank_euclideanSpace_fin L c (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).map (TopCat.ofHom c)).hom y) =
          0) ∧
      ∃ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)),
        oT.shriek hT oS finrank_euclideanSpace_fin L c (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).map (TopCat.ofHom c)).hom y) ≠
          oT.degree oS hT c • y := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨c, hc, h⟩ := exists_shriek_singularHomologyMap_eq_zero_sphere oT hT oS L
    (rfl : 1 + 1 = 2) one_ne_zero (by norm_num)
  have : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1))) := by
    rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
    exact not_isZero_singularHomology_sphere_prod L finrank_euclideanSpace_fin (zero_add 1)
      (not_isZero_singularHomology_zero L
        fun h ↦ not_subsingleton L (ModuleCat.isZero_iff_subsingleton.1 h))
  obtain ⟨y, hy⟩ := exists_ne (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)))
  refine ⟨c, hc, h, y, ?_⟩
  rw [h y]
  rcases hc with hc | hc <;> simp [hc, hy.symm, hy]

end HomologicalOrientation

end TauCeti
