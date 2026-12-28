/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
import TauCeti.AlgebraicTopology.Sphere.PointedMap
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Self-maps of a sphere of degree zero

A self-map `u` of the sphere `Sⁿ⁺²`, of dimension at least two, has degree zero exactly when it is
null-homotopic (`TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic`). This is Hopf's
theorem in degree zero. By the Hurewicz theorem `u` is null-homotopic exactly when it induces zero
on `Hₙ₊₂(Sⁿ⁺²; ℤ)` (`ContinuousMap.nullhomotopic_iff_singularHomologyMap_eq_zero`), and `u` acts on
this infinite cyclic group by multiplication by its degree. The same holds for maps between oriented
manifolds homeomorphic to `Sⁿ⁺²`, such as the Riemann sphere
(`TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic_of_homeomorph`).

## Main results

* `TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic`: a self-map of `Sⁿ⁺²` has degree
  zero exactly when it is null-homotopic.
* `TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic_of_homeomorph`: the same for a
  map between oriented manifolds homeomorphic to `Sⁿ⁺²`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §7 (Hopf's theorem that maps to a sphere are classified by degree).
* H. Hopf, *Abbildungsklassen `n`-dimensionaler Mannigfaltigkeiten*, Math. Ann. 96 (1927),
  209–224.
-/

public section

open Metric Module

namespace TauCeti

namespace HomologicalOrientation

variable {n : ℕ}

/-- **Hopf's theorem in degree zero.** A self-map of the sphere `Sⁿ⁺²` has degree zero exactly when
it is null-homotopic. -/
theorem degree_eq_zero_iff_nullhomotopic
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (n + 2))) (n + 2))
    (u : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)) :
    o.degree o finrank_euclideanSpace_fin u = 0 ↔ u.Nullhomotopic := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  -- By the Hurewicz theorem `u` is null-homotopic exactly when it is zero on homology.
  have hnull : u.Nullhomotopic ↔ ContinuousMap.singularHomologyMap ℤ (n + 2) u = 0 :=
    ContinuousMap.nullhomotopic_iff_singularHomologyMap_eq_zero fun k hk ↦
      subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp) (by simpa using hk) _
  rw [hnull, ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map]
  -- `u` acts on the homology of the sphere with coefficients `ULift ℤ` by multiplication by its
  -- degree. The singular homology functor is by definition the homology of the singular
  -- simplicial set, so its map on `u` is the homology map of `TopCat.toSSet.map (TopCat.ofHom u)`.
  have hu (γ) : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom u))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 2)).hom γ =
        o.degree o finrank_euclideanSpace_fin u • γ :=
    o.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin u γ
  constructor
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := (uliftIntHomologyIso (TopCat.of _) (n + 2)).toLinearEquiv.surjective x
    refine (homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom (TopCat.ofHom u) (n + 2) y).1 ?_
    rw [hu, h, zero_smul]
  · intro h
    have h₀ := (homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom (TopCat.ofHom u) (n + 2)
      (o.fundamentalClass finrank_euclideanSpace_fin)).2 (LinearMap.congr_fun h _)
    refine (o.fundamentalClassEquiv finrank_euclideanSpace_fin).injective ?_
    rw [fundamentalClassEquiv_apply, map_zero, ← hu, h₀]

/-- **Hopf's theorem in degree zero, for manifolds homeomorphic to a sphere.** A map between two
oriented manifolds homeomorphic to `Sⁿ⁺²`, such as the Riemann sphere, has degree zero exactly when
it is null-homotopic. -/
theorem degree_eq_zero_iff_nullhomotopic_of_homeomorph {M N E F : Type}
    [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : HomologicalOrientation M E (n + 2)) (o' : HomologicalOrientation N F (n + 2))
    (hE : finrank ℝ E = n + 2) (hF : finrank ℝ F = n + 2)
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)
    (e' : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) (u : C(M, N)) :
    o.degree o' hE u = 0 ↔ u.Nullhomotopic := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  have := e.symm.surjective.compactSpace e.symm.continuous
  have := e'.symm.surjective.compactSpace e'.symm.continuous
  have := e.symm.surjective.connectedSpace e.symm.continuous
  have := e'.symm.surjective.connectedSpace e'.symm.continuous
  obtain ⟨oS⟩ := nonempty_of_simplyConnectedSpace
    (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 2))
  let i : C(M, sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) := ⟨e, e.continuous⟩
  let i' : C(N, sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) := ⟨e', e'.continuous⟩
  let j : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1, M) := ⟨e.symm, e.symm.continuous⟩
  let j' : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1, N) :=
    ⟨e'.symm, e'.symm.continuous⟩
  have hij : j.comp i = ContinuousMap.id M := ContinuousMap.ext e.symm_apply_apply
  have hij' : j'.comp i' = ContinuousMap.id N := ContinuousMap.ext e'.symm_apply_apply
  have hu : u = j'.comp ((i'.comp (u.comp j)).comp i) := by
    ext x
    simp [i, i', j, j']
  -- Read on the sphere, `u` is the self-map `e' ∘ u ∘ e⁻¹`, whose degree is a unit times that of
  -- `u`.
  have hdeg : o.degree o' hE u =
      oS.degree o' finrank_euclideanSpace_fin j' *
        (oS.degree oS finrank_euclideanSpace_fin (i'.comp (u.comp j)) *
          o.degree oS hE i) := by
    conv_lhs => rw [hu]
    rw [o.degree_comp oS o' hE finrank_euclideanSpace_fin hF j'.continuous.isProperMap
        (ContinuousMap.continuous _).isProperMap,
      o.degree_comp oS oS hE finrank_euclideanSpace_fin finrank_euclideanSpace_fin
        (ContinuousMap.continuous _).isProperMap i.continuous.isProperMap]
  have hi : o.degree oS hE i ≠ 0 := right_ne_zero_of_mul_eq_one <| by
    rw [← o.degree_comp oS o hE finrank_euclideanSpace_fin hE j.continuous.isProperMap
      i.continuous.isProperMap, hij, o.degree_id]
  have hj' : oS.degree o' finrank_euclideanSpace_fin j' ≠ 0 := left_ne_zero_of_mul_eq_one <| by
    rw [← o'.degree_comp oS o' hF finrank_euclideanSpace_fin hF j'.continuous.isProperMap
      i'.continuous.isProperMap, hij', o'.degree_id]
  rw [hdeg, mul_eq_zero, mul_eq_zero, or_iff_right hj', or_iff_left hi,
    oS.degree_eq_zero_iff_nullhomotopic]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_left j).comp_right i'⟩
  rw [hu]
  exact (h.comp_left i).comp_right j'

end HomologicalOrientation

end TauCeti
