/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Global generators of cyclic subgroups over algebraically closed fields

Over an algebraically closed field the fppf-local generator of a cyclic subgroup can be chosen
globally: there is a rational point `P` of exact order `N` in the divisor sense
(`EllipticCurveGeom.IsOfExactOrder`) whose divisor of multiples is the subgroup. No hypothesis on
the characteristic is needed. The order of `P` in the group of rational points is `N` when `N` is
invertible in the field (`EllipticCurveGeom.IsOfExactOrder.orderOf_eq`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] [IsAlgClosed K] {E : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- Over an algebraically closed field a cyclic subgroup has a global generator: a rational point
of exact order `N` in the divisor sense whose divisor of multiples is the subgroup. -/
theorem IsCyclicSubgroup.exists_generator_of_isAlgClosed (h : E.IsCyclicSubgroup I N) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      E.IsOfExactOrder P N ∧ I = E.multiplesDivisor P N := by
  obtain ⟨𝒰, h𝒰⟩ := h.exists_cover
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage.{u} := by
    rw [Scheme.fppfPrecoverage]
    infer_instance
  let i := 𝒰.idx default
  obtain ⟨y, _⟩ := 𝒰.covers default
  obtain ⟨_, hl⟩ : Flat (𝒰.f i) ∧ LocallyOfFinitePresentation (𝒰.f i) := 𝒰.map_prop i
  have : JacobsonSpace (𝒰.X i) := LocallyOfFiniteType.jacobsonSpace (𝒰.f i)
  have huniv : (Set.univ : Set (𝒰.X i)).Nonempty := ⟨y, Set.mem_univ _⟩
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints huniv isOpen_univ.isLocallyClosed
  let t := pointOfClosedPoint (𝒰.f i) z hz
  have ht : t ≫ 𝒰.f i = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  obtain ⟨E', g, hg, h₀, P, hP, hI⟩ := h𝒰 i
  have hid : IsPullback (𝟙 E.carrier) E.structureMap E.structureMap (𝟙 _) := .of_id_fst
  have hk := isPullback_baseChangeLift hg hid ht
  have h0k := zero_baseChangeLift hg hid.toCommSq ht h₀ (by simp)
  refine ⟨pointsPullback hk h0k P, hP.pointsPullback hk h0k, ?_⟩
  rw [multiplesDivisor_pointsPullback hk h0k, ← hI, ← Scheme.IdealSheafData.comap_comp,
    baseChangeLift_fst, Scheme.IdealSheafData.comap_id]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
