/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Abelian.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Geometric generators of cyclic quotient kernels

Over an algebraically closed field the fppf-local generator of a cyclic subgroup can be
chosen globally. Its powers are exactly the rational points killed by the quotient map.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] [IsAlgClosed K] {E : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- Over an algebraically closed field a cyclic subgroup has a global generator of exact order.
The full subgroup ideal is the divisor of its multiples. -/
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
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set (𝒰.X i)).Nonempty from ⟨y, Set.mem_univ _⟩) isOpen_univ.isLocallyClosed
  let t := pointOfClosedPoint (𝒰.f i) z hz
  have ht : t ≫ 𝒰.f i = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  obtain ⟨E', g, hg, h₀, P, hP, hI⟩ := h𝒰 i
  have hid : IsPullback (𝟙 E.carrier) E.structureMap E.structureMap (𝟙 _) := .of_id_fst
  have hk := isPullback_baseChangeLift hg hid ht
  have h0k := zero_baseChangeLift hg hid.toCommSq ht h₀ (by simp)
  refine ⟨pointsPullback hk h0k P, hP.pointsPullback hk h0k, ?_⟩
  rw [multiplesDivisor_pointsPullback hk h0k, ← hI, ← Scheme.IdealSheafData.comap_comp,
    baseChangeLift_fst, Scheme.IdealSheafData.comap_id]

/-- At an algebraically closed field where the order is invertible the kernel of the quotient on
points consists of the powers of one point of group-theoretic order exactly `N`. -/
theorem CyclicQuotient.exists_generator_kernel (Q : E.CyclicQuotient I N)
    (h : E.IsCyclicSubgroup I N) (hN : (N : K) ≠ 0) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      orderOf P = N ∧ ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
        x.left ≫ Q.π = Q.zero ↔ ∃ a < N, x = P ^ (a + 1) := by
  obtain ⟨P, hP, hI⟩ := h.exists_generator_of_isAlgClosed
  subst I
  refine ⟨P, hP.orderOf_eq hN, fun x ↦ ?_⟩
  have H : IsPullback (E.multiplesDivisor P N).subschemeι
      ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) Q.π Q.zero :=
    Q.isPullback_subschemeι_π
  constructor
  · intro hx
    let y := H.lift x.left (𝟙 _) (by simpa using hx)
    have hy : y ≫ (E.multiplesDivisor P N).subschemeι = x.left := H.lift_fst _ _ _
    apply exists_eq_pow_of_mem_support x (default : Spec (.of K))
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y (default : Spec (.of K)), by rw [← Scheme.Hom.comp_apply, hy]⟩
  · rintro ⟨a, ha, rfl⟩
    let y := E.multiplesDivisorSection P N ⟨a, ha⟩
    have hf : y ≫ (E.multiplesDivisor P N).subschemeι = (P ^ (a + 1)).left := by
      simp [y]
    rw [← hf, Category.assoc, H.w, ← Category.assoc, ← Category.assoc, hf]
    simp

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
