/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.ClosedImmersion
import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.SpecialLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny

/-!
# The map of loop Grassmannians induced by `SLₙ → PGLₙ`

The conjugation homomorphism `SLₙ → PGLₙ` is finite with kernel `μₙ`, the scalar matrices of
determinant one. Over a commutative ring `k` and for `n ≥ 1`, the induced map of loop Grassmannians
`Gr_{SLₙ} ⟶ Gr_{PGLₙ}` is a monomorphism of fpqc sheaves on all commutative `k`-algebras if and only
if `n` is invertible in `k`. If `k` is a field, this says that `n ≠ 0` in `k`.

If `n` is invertible, the kernel is unramified, and the general statement for finite homomorphisms
with unramified kernel applies
(`CommHopfAlgCat.Hom.mono_loopGrassmannianMap_of_formallyUnramified_kernel`). In general consider
the dual numbers over `k / n`. The scalar matrix `1 + ε t⁻¹` has determinant `1 + n ε t⁻¹ = 1`, so
it is a loop of `SLₙ`, and it is central, so its image in `PGLₙ` is trivial
(`TauCeti.SpecialLinear.exists_loopGroupFunctor_map_app_eq_one_and_pointsMulEquiv_eq_scalar`). It is
positive only if `k / n = 0`. No failure of this shape is visible over a reduced algebra, which has
no such `ε`.

## Main results

* `TauCeti.SpecialLinear.mono_loopGrassmannianMap_conjugationMap_iff`: the criterion.
* `TauCeti.SpecialLinear.isClosedImmersion_comp_loopGrassmannianMap_conjugationMap`,
  `TauCeti.SpecialLinear.isClosedSubfunctor_image_loopGrassmannianMap_conjugationMap`: if `n` is
  invertible, the composite of a monomorphism `X ⟶ Gr_{SLₙ}` from a proper scheme with this map is a
  closed immersion, and the image of a subfunctor of `Gr_{SLₙ}` represented by a proper scheme is
  closed.

## References

* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
  (2008), 118–198, §6.a.
-/

public section

open CategoryTheory AlgebraicGeometry HahnSeries WithConv TauCeti.HopfAlgebra
open scoped LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.SpecialLinear

universe u

variable (n : ℕ)

/-- **The map `Gr_{SLₙ} ⟶ Gr_{PGLₙ}`.** Over a commutative ring `k` and for `n ≥ 1`, the map of loop
Grassmannians induced by `SLₙ → PGLₙ` is a monomorphism exactly when `n` is invertible in `k`. -/
theorem mono_loopGrassmannianMap_conjugationMap_iff [NeZero n] {k : Type u} [CommRing k] :
    Mono (conjugationMap n k).loopGrassmannianMap ↔ IsUnit (n : k) := by
  refine ⟨fun h ↦ ?_, fun hn ↦
    (conjugationMap n k).mono_loopGrassmannianMap_of_formallyUnramified_kernel
      (finite_conjugationMap n k)
      (algebraFormallyUnramified_quotient_kernelHopfIdeal_conjugationMap hn)⟩
  -- Over the dual numbers of `S = k / n`, the scalar matrix `1 + ε t⁻¹` is a loop of `SLₙ` with
  -- trivial image, so it is a positive loop.
  let S := k ⧸ Ideal.span {(n : k)}
  have hn : (n : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(n : k)})), Ideal.Quotient.mk_singleton_self]
  obtain ⟨g, hg, hgs⟩ := exists_loopGroupFunctor_map_app_eq_one_and_pointsMulEquiv_eq_scalar
    n k (DualNumber.eps_mul_eps (R := S)) (by rw [← Nat.cast_smul_eq_nsmul S, hn, zero_smul])
  have hpos := mem_range_positiveLoopToLoop_app_iff.1
    ((conjugationMap n k).mono_loopGrassmannianMap_iff.1 h _ g (hg ▸ one_mem _))
  -- Its upper left entry is `1 + ε t⁻¹`, so the coefficient `ε` of `t⁻¹` vanishes, and `S = 0`.
  have h0 : (1 + single (-1) DualNumber.eps : (DualNumber S)⸨X⸩).coeff (-1) = 0 := by
    have hentry : (pointsMulEquiv (R := k) (A := (DualNumber S)⸨X⸩) n g).val 0 0 =
        1 + single (-1) DualNumber.eps := by
      rw [hgs, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    -- `rw` cannot rewrite the entry in terms of `g`, because the group of loops containing `g` is
    -- the group of points in Laurent series only after unfolding.
    rw [← hentry]
    exact (congrArg (HahnSeries.coeff · (-1)) (coe_pointsMulEquiv_apply k n g 0 0)).trans
      (hpos _ (-1) (by decide))
  have h1 : (1 : S) = 0 := by simpa using congrArg TrivSqZeroExt.snd h0
  exact Ideal.span_singleton_eq_top.1
    (Ideal.Quotient.subsingleton_iff.1 (subsingleton_of_zero_eq_one h1.symm))

/-- If `n` is invertible in the commutative ring `k`, the map `Gr_{SLₙ} ⟶ Gr_{PGLₙ}` is a
monomorphism. This includes `n = 0`, where `k` is the zero ring. -/
theorem mono_loopGrassmannianMap_conjugationMap {k : Type u} [CommRing k] (hn : IsUnit (n : k)) :
    Mono (conjugationMap n k).loopGrassmannianMap := by
  obtain rfl | h := eq_or_ne n 0
  · have : Subsingleton k := subsingleton_of_zero_eq_one (by simpa using hn)
    have := Module.subsingleton k (coordinateHopfAlgebra k 0)
    have h := Function.surjective_to_subsingleton (conjugationMap 0 k).hom
    exact (conjugationMap 0 k).mono_loopGrassmannianMap_of_formallyUnramified
      (.of_surjective _ h) (.of_surjective h)
  · have : NeZero n := ⟨h⟩
    exact (mono_loopGrassmannianMap_conjugationMap_iff n).2 hn

/-- The embedding of `PGLₙ` into a general linear group induces a monomorphism of loop
Grassmannians. -/
private theorem mono_loopGrassmannianMap_mkQuotient (k : Type u) [CommRing k] :
    Mono (CommHopfAlgCat.mkQuotient _
      (ProjectiveGeneralLinear.definingHopfIdeal n k)).loopGrassmannianMap :=
  CommHopfAlgCat.Hom.mono_loopGrassmannianMap_of_formallyUnramified _
    (.of_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _))
    (.of_surjective (CommHopfAlgCat.mkQuotient_surjective _ _))

section Comparison

variable {k : Type u} [CommRing k] (hn : IsUnit (n : k)) {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom]
include hn

/-- **Closed comparison for `Gr_{SLₙ} ⟶ Gr_{PGLₙ}`.** Let `n` be invertible in the commutative ring
`k`, and let `X` be a proper scheme over `k` with a monomorphism to `Gr_{SLₙ}`. The composite
`X ⟶ Gr_{SLₙ} ⟶ Gr_{PGLₙ}` is a closed immersion. -/
theorem isClosedImmersion_comp_loopGrassmannianMap_conjugationMap
    (p : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k (coordinateHopfAlgebra k n)).obj) [Mono p] :
    FunctorOfPoints.IsClosedImmersion (p ≫ (conjugationMap n k).loopGrassmannianMap.hom) :=
  have := mono_loopGrassmannianMap_conjugationMap n hn
  have := mono_loopGrassmannianMap_mkQuotient n k
  (conjugationMap n k).isClosedImmersion_comp_loopGrassmannianMap_of_mono
    (CommHopfAlgCat.mkQuotient _ (ProjectiveGeneralLinear.definingHopfIdeal n k)) p

/-- Let `n` be invertible in the commutative ring `k`, and let `Z` be a subfunctor of `Gr_{SLₙ}`
represented by a proper scheme. Its image in `Gr_{PGLₙ}` is a closed subfunctor. -/
theorem isClosedSubfunctor_image_loopGrassmannianMap_conjugationMap
    {Z : Subfunctor (loopGrassmannian k (coordinateHopfAlgebra k n)).obj}
    (e : (CommAlgCat.pointsFunctor k).obj X ⋙ uliftFunctor.{u + 1} ≅ Z.toFunctor) :
    FunctorOfPoints.IsClosedSubfunctor
      (Z.image (conjugationMap n k).loopGrassmannianMap.hom) :=
  have := mono_loopGrassmannianMap_conjugationMap n hn
  have := mono_loopGrassmannianMap_mkQuotient n k
  (conjugationMap n k).isClosedSubfunctor_image_loopGrassmannianMap_of_mono
    (CommHopfAlgCat.mkQuotient _ (ProjectiveGeneralLinear.definingHopfIdeal n k)) e

end Comparison

end TauCeti.SpecialLinear
