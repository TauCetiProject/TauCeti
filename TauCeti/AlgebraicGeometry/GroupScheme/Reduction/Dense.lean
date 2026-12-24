/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.GroupScheme.Reduction
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints

/-!
# Density of the generic points over a valuation ring

Let `O` be a valuation ring with separably closed fraction field `K` (for instance `ℂ`) and `A` a
smooth, universally closed monoid scheme over `Spec O`. Every `O`-point of `A` gives a `K`-point,
and the points of `A` at which these `K`-points lie are dense
(`TauCeti.GroupScheme.dense_range_specMap_comp_left`).

The `K`-points of `A` over `O` are dense, as `A` is smooth over `O`
(`AlgebraicGeometry.Scheme.Hom.denseRange_points`), and each of them extends to an `O`-point by
the valuative criterion (`TauCeti.GroupScheme.restrictIntegralPointsHom_surjective`).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

/-- **Density of the generic points over a valuation ring.** Let `O` be a valuation ring with
separably closed fraction field `K` and `A` a smooth, universally closed monoid scheme over `O`.
Then the points of `A` at which the `K`-points of its `O`-points lie are dense. -/
theorem dense_range_specMap_comp_left {O K : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [IsSepClosed K] [Algebra O K] [IsFractionRing O K] (A : Over (Spec (.of O)))
    [MonObj A] [Smooth A.hom] [UniversallyClosed A.hom] :
    Dense (Set.range fun P : 𝟙_ (Over (Spec (.of O))) ⟶ A ↦
      (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ P.left) (IsLocalRing.closedPoint K)) := by
  have : FaithfulSMul O K :=
    (faithfulSMul_iff_algebraMap_injective O K).2 (IsFractionRing.injective O K)
  refine (Scheme.Hom.denseRange_points (K := K) A.hom).mono ?_
  rintro _ ⟨x, rfl⟩
  -- the `K`-point `x` extends to an `O`-point
  obtain ⟨P, hP⟩ := restrictIntegralPointsHom_surjective A K (Over.homMk x.val x.property)
  refine ⟨P, ?_⟩
  have h := congrArg Over.Hom.left hP
  simp only [restrictIntegralPointsHom_apply_left, Over.homMk_left] at h
  beta_reduce
  rw [h]
  exact congrArg x.val (Subsingleton.elim _ _)

end TauCeti.GroupScheme
