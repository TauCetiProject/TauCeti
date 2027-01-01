/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.DoubleCoset
import TauCeti.GroupTheory.DoubleCoset.Identity

/-!
# Polynomial loops in presented matrix groups

Let `I` be an integral Hopf ideal of the coordinate algebra of `GLₙ`, let `𝒢` be the closed subgroup
of `GLₙ` over `ℤ` that it defines, and let `R` be a commutative ring. The loop groups of `𝒢` over `R`
are then matrix groups, given by presentations
(`TauCeti.GeneralLinear.IntegralPointsPresentation`) over `R[t]`, `R⟦t⟧`, `R[t, t⁻¹]` and `R⸨t⸩`.
This file states the comparison of polynomial and formal loops for these matrix groups, in the form
in which it applies to split groups given by matrices, such as Chevalley groups.

## Main results

In the namespace `TauCeti.GeneralLinear.IntegralPointsPresentation`:

* `comap_range_map_toLaurentSeries`: `𝒢(R[t, t⁻¹]) ∩ 𝒢(R⟦t⟧) = 𝒢(R[t])` inside `𝒢(R⸨t⸩)`.
* `map_toLaurentSeries_mem_doubleCoset_loopPoint_iff`: if `𝒢` is smooth, the formal and the
  polynomial double coset of `t^λ` contain the same polynomial loops.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), Section 2.1.
-/

public section

open CategoryTheory WithConv DoubleCoset
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe v

-- The coefficientwise `ℤ`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.GeneralLinear.IntegralPointsPresentation

variable {n : ℕ} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)} {R : Type v} [CommRing R]
  (P : IntegralPointsPresentation n I (Polynomial R)) (Q : IntegralPointsPresentation n I R[T;T⁻¹])
  (P' : IntegralPointsPresentation n I R⟦X⟧) (Q' : IntegralPointsPresentation n I R⸨X⸩)

/-- The coordinate Hopf algebra of the closed subgroup of `GLₙ` defined by `I`. -/
local notation "𝒪" => CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I

/-- The range of `𝒢(R[t]) → 𝒢(R[t, t⁻¹])`, read through the representing isomorphism. -/
private theorem coe_range_map_toLaurent :
    ((P.map Q Polynomial.toLaurent).range : Set Q.val) =
      Q.mulEquiv (A := CommAlgCat.of ℤ R[T;T⁻¹]) ''
        (Cocharacter.ofPolyPoint R : WithConv (𝒪 →ₐ[ℤ] Polynomial R) →* _).range := by
  have h : (Polynomial.toLaurentAlg.restrictScalars ℤ : Polynomial R →ₐ[ℤ] _).toRingHom =
      Polynomial.toLaurent := RingHom.ext Polynomial.toLaurentAlg_apply
  rw [Cocharacter.ofPolyPoint_def, ← h, range_map, Subgroup.coe_map, MulEquiv.coe_toMonoidHom]

/-- The inclusion `𝒢(R[t, t⁻¹]) → 𝒢(R⸨t⸩)`, read through the representing isomorphisms. -/
private theorem map_toLaurentSeries_mulEquiv (q : WithConv (𝒪 →ₐ[ℤ] R[T;T⁻¹])) :
    Q.map Q' LaurentPolynomial.toLaurentSeries
        (Q.mulEquiv (A := CommAlgCat.of ℤ R[T;T⁻¹]) q) =
      Q'.mulEquiv (A := CommAlgCat.of ℤ R⸨X⸩)
        (AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom ℤ) q) := by
  have h : (LaurentPolynomial.toLaurentSeriesAlgHom ℤ : R[T;T⁻¹] →ₐ[ℤ] R⸨X⸩).toRingHom =
      LaurentPolynomial.toLaurentSeries :=
    RingHom.ext (congrFun (LaurentPolynomial.coe_toLaurentSeriesAlgHom ℤ))
  rw [AlgHom.mapValue_apply, ← h]
  exact (Q.mulEquiv_toConv_comp (A := CommAlgCat.of ℤ _) (B := CommAlgCat.of ℤ _) Q' _
    q.ofConv).symm

/-- The range of `𝒢(R⟦t⟧) → 𝒢(R⸨t⸩)`, read through the representing isomorphism. -/
private theorem coe_range_map_laurentSeries :
    ((P'.map Q' (algebraMap R⟦X⟧ R⸨X⸩)).range : Set Q'.val) =
      Q'.mulEquiv (A := CommAlgCat.of ℤ R⸨X⸩) ''
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ ℤ) :
          WithConv (𝒪 →ₐ[ℤ] R⟦X⟧) →* _).range := by
  have h : (HahnSeries.ofPowerSeriesAlg ℤ ℤ : R⟦X⟧ →ₐ[ℤ] R⸨X⸩).toRingHom =
      algebraMap R⟦X⟧ R⸨X⸩ :=
    RingHom.ext (congrFun (HahnSeries.coe_ofPowerSeriesAlg (A := R) ℤ ℤ))
  rw [← h, range_map, Subgroup.coe_map, MulEquiv.coe_toMonoidHom]

/-- **Polynomial loops meet positive formal loops in positive polynomial loops**, for presented
matrix groups: `𝒢(R[t, t⁻¹]) ∩ 𝒢(R⟦t⟧) = 𝒢(R[t])` inside `𝒢(R⸨t⸩)`. -/
theorem comap_range_map_toLaurentSeries :
    (P'.map Q' (algebraMap R⟦X⟧ R⸨X⸩)).range.comap (Q.map Q' LaurentPolynomial.toLaurentSeries) =
      (P.map Q Polynomial.toLaurent).range := by
  refine SetLike.coe_injective (Set.ext fun g ↦ ?_)
  obtain ⟨q, rfl⟩ := (Q.mulEquiv (A := CommAlgCat.of ℤ R[T;T⁻¹])).surjective g
  -- Both sides are membership of `q` in a range of points of the coordinate algebra.
  rw [Subgroup.coe_comap, Set.mem_preimage, map_toLaurentSeries_mulEquiv,
    coe_range_map_laurentSeries, coe_range_map_toLaurent,
    ← HopfAlgebra.comap_range_mapValue_ofPowerSeriesAlg]
  refine (MulEquiv.injective _).mem_set_image.trans
    (Iff.trans ?_ (MulEquiv.injective _).mem_set_image.symm)
  rw [Subgroup.coe_comap, Set.mem_preimage]

/-- **Polynomial and formal double cosets of `t^λ` agree on polynomial loops**, for presented matrix
groups. If `𝒢` is smooth and `l` is a cocharacter of `𝒢`, a polynomial loop `g ∈ 𝒢(R[t, t⁻¹])` lies
in `𝒢(R⟦t⟧) t^l 𝒢(R⟦t⟧)` exactly when it lies in `𝒢(R[t]) t^l 𝒢(R[t])`. -/
theorem map_toLaurentSeries_mem_doubleCoset_loopPoint_iff [Algebra.Smooth ℤ 𝒪]
    (l : 𝒪 →ₐc[ℤ] ℤ[T;T⁻¹]) {g : Q.val} :
    Q.map Q' LaurentPolynomial.toLaurentSeries g ∈
        doubleCoset (Q'.mulEquiv (A := CommAlgCat.of ℤ R⸨X⸩) (Cocharacter.loopPoint R l))
          (P'.map Q' (algebraMap R⟦X⟧ R⸨X⸩)).range (P'.map Q' (algebraMap R⟦X⟧ R⸨X⸩)).range ↔
      g ∈ doubleCoset (Q.mulEquiv (A := CommAlgCat.of ℤ R[T;T⁻¹]) (Cocharacter.genericPoint R l))
        (P.map Q Polynomial.toLaurent).range (P.map Q Polynomial.toLaurent).range := by
  obtain ⟨q, rfl⟩ := (Q.mulEquiv (A := CommAlgCat.of ℤ R[T;T⁻¹])).surjective g
  -- Read both double cosets through the representing isomorphisms, which are injective.
  rw [map_toLaurentSeries_mulEquiv, coe_range_map_laurentSeries, coe_range_map_toLaurent]
  exact (mem_doubleCoset_image_iff (MulEquiv.injective _) _ _ _ _).trans
    ((Cocharacter.mapValue_toLaurentSeriesAlgHom_mem_doubleCoset_loopPoint_iff l).trans
      (mem_doubleCoset_image_iff (MulEquiv.injective _) _ _ _ _).symm)

end TauCeti.GeneralLinear.IntegralPointsPresentation
