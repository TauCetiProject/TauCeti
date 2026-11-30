/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Geometry.Sphere.Connected

/-!
# The degree of the homeomorphism of a sphere induced by a linear automorphism

A linear automorphism `A` of `ℝᵏ` extends to the one-point compactification `OnePoint ℝᵏ ≅ Sᵏ`,
giving the homeomorphism `ContinuousLinearEquiv.onePointSphereHomeomorph A s₀` of `Sᵏ`. It has
degree `sign (det A)` (`ContinuousLinearEquiv.degree_onePointSphereHomeomorph`), for any
orientation of the sphere used on both sides. Its only preimage of the image of the origin is that
point, and around it the homeomorphism reads in the chart `ℝᵏ ⊆ OnePoint ℝᵏ` as `A` itself, whose
local index is the sign of its determinant
(`TauCeti.HomologicalOrientation.localIndex_eq_sign_det`). Since the degree is multiplicative,
composing any map into `Sᵏ` with this homeomorphism multiplies its degree by `sign (det A)`
(`ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp`).

## Main results

* `ContinuousLinearEquiv.degree_onePointSphereHomeomorph`: the homeomorphism of `Sᵏ` induced by
  `A` has degree `sign (det A)`.
* `ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp`: composing with it multiplies
  degrees by `sign (det A)`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §5.
-/

public section

noncomputable section

open Metric OnePoint Set Topology

namespace ContinuousLinearEquiv

variable {k : ℕ}
  (o : TauCeti.HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)

/-- **The homeomorphism of the sphere induced by a linear automorphism `A` of `ℝᵏ` has degree
`sign (det A)`**, for any orientation of `Sᵏ` used on both sides. -/
theorem degree_onePointSphereHomeomorph (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    o.degree o finrank_euclideanSpace_fin (A.onePointSphereHomeomorph s₀ : C(_, _)) =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := ⟨s₀⟩
    rw [onePointSphereHomeomorph_of_fin_zero, Homeomorph.coe_refl, o.degree_id,
      ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton, _root_.sign_one,
      SignType.coe_one]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  -- The chart `j : ℝᵏ → Sᵏ` of the complement of `s₀`, through `OnePoint ℝᵏ ≃ₜ Sᵏ`, in which the
  -- homeomorphism of `A` reads as `B`, the automorphism `A` of the Euclidean space `ℝᵏ`.
  set e := EuclideanSpace.equiv (Fin k) ℝ
  set j : EuclideanSpace ℝ (Fin k) → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun z ↦ TauCeti.onePointHomeomorphSphere k s₀ (e z : OnePoint (Fin k → ℝ))
  have hj : IsOpenEmbedding j :=
    ((TauCeti.onePointHomeomorphSphere k s₀).isOpenEmbedding.comp isOpenEmbedding_coe).comp
      e.toHomeomorph.isOpenEmbedding
  set B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) := (e.trans A).trans e.symm
  have hBj (z : EuclideanSpace ℝ (Fin k)) : A.onePointSphereHomeomorph s₀ (j z) = j (B z) := by
    simp [j, B]
  -- The only point sent to `j 0` is `j 0` itself.
  have hj0 : A.onePointSphereHomeomorph s₀ (j 0) = j 0 := by rw [hBj, map_zero]
  have hfib : (A.onePointSphereHomeomorph s₀ : C(_, _)) ⁻¹' {j 0} = {j 0} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_ofClass]
    rw [← hj0, (A.onePointSphereHomeomorph s₀).injective.eq_iff, hj0]
  -- The degree is the local index at `j 0`, which is computed in the chart `j`.
  rw [← o.localDegree_eq_degree o _ finrank_euclideanSpace_fin
      (A.onePointSphereHomeomorph s₀).isProperMap (j 0),
    o.localDegree_eq_localIndex o _ finrank_euclideanSpace_fin _ hfib,
    ← o.localIndex_comap o finrank_euclideanSpace_fin hj hj
      (f := (B : C(EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k)))) (x := 0)
      (Filter.Eventually.of_forall hBj)]
  -- In the chart, the map is the linear automorphism `B`, conjugate to `A`.
  have hdet : (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det =
      (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det :=
    LinearMap.det_conj (A : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) e.symm.toLinearEquiv
  rw [← hdet]
  exact (o.comap hj).localIndex_eq_sign_det finrank_euclideanSpace_fin
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).hasFDerivAt
    (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero

/-- **Composing with the homeomorphism of the sphere induced by `A` multiplies degrees by
`sign (det A)`.** For a proper map `g : M → Sᵏ` from an oriented `k`-manifold, the degree of
`g` followed by the homeomorphism of `Sᵏ` induced by a linear automorphism `A` of `ℝᵏ` is
`sign (det A)` times the degree of `g`. -/
theorem degree_onePointSphereHomeomorph_comp {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (o₀ : TauCeti.HomologicalOrientation M E k) (hE : Module.finrank ℝ E = k)
    (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    {g : C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)} (hg : IsProperMap g) :
    o₀.degree o hE ((A.onePointSphereHomeomorph s₀ : C(_, _)).comp g) =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det * o₀.degree o hE g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [onePointSphereHomeomorph_of_fin_zero, Homeomorph.coe_refl, ContinuousMap.id_comp,
      ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton, _root_.sign_one,
      SignType.coe_one, one_mul]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  rw [o₀.degree_comp o o hE finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (A.onePointSphereHomeomorph s₀).isProperMap hg, degree_onePointSphereHomeomorph o A s₀]

end ContinuousLinearEquiv
