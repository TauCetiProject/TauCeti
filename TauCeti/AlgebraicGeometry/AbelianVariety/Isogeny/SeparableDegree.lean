/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.GeometricKernel
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel
import TauCeti.AlgebraicGeometry.Morphisms.Dominant.GeometricFiber
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The kernel of a surjective homomorphism on geometric points and the separable degree

Let `f : A ⟶ B` be an isogeny of abelian varieties over a field `K` and `Ω` an algebraically closed
extension of `K`. The kernel of `A(Ω) → B(Ω)` has as many elements as the separable degree
`[K(A) : f^* K(B)]_s` of the extension of function fields. Indeed, over a geometric point supported
at the generic point of `B` the fibre of `f` is the set of extensions of an embedding of `K(B)` to
`K(A)`, and all nonempty fibres of a homomorphism are translates of its kernel.

The degree of `f` is the full degree `[K(A) : f^* K(B)]`, so it is the number of elements of the
kernel times the inseparable degree, a power of the characteristic exponent `q` of `K`
(`AlgebraicGeometry.Scheme.Hom.exists_finInsepDegree_fieldRange_functionFieldMap_eq_pow`). In
particular the kernel determines the part of the degree prime to `q`. No separability of `f` is
assumed; for an étale isogeny the kernel has exactly `deg f` elements
(`AbelianVariety.natCard_ker_eq_deg`), and then `Ω` may be separably closed.

The two formulas hold for every surjective `f`. If `f` is not an isogeny, then its kernel is
infinite and `K(A)` is transcendental over `f^* K(B)`, so the number of elements of the kernel, the
separable degree and `deg f` are all `0` by convention.

## Main results

* `AbelianVariety.natCard_ker_mapHom_eq_finSepDegree`: the kernel of a surjective homomorphism on
  points with values in an algebraically closed field has as many elements as the separable degree.
* `AbelianVariety.deg_eq_natCard_ker_mapHom_mul_finInsepDegree`: the degree is the number of
  elements of the kernel times the inseparable degree.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §7.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **The kernel of a surjective homomorphism on geometric points has as many elements as the
separable degree.** For a surjective homomorphism `f : A ⟶ B`, for instance an isogeny, and an
algebraically closed extension `Ω` of `K`, the kernel of `A(Ω) → B(Ω)` has `[K(A) : f^* K(B)]_s`
elements. If `f` is not an isogeny, both sides are `0`: the kernel is infinite and `K(A)` is
transcendental over `f^* K(B)`. -/
theorem natCard_ker_mapHom_eq_finSepDegree (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] :
    Nat.card (Points.mapHom Ω f).ker =
      Field.finSepDegree (Hom.toSchemeHom f).functionFieldMap.hom.fieldRange
        A.toScheme.functionField := by
  by_cases hf : (Hom.toSchemeHom f).functionFieldMap.hom.IsIntegral
  · -- a dominant geometric point `x` of `A`, with values in an extension `L` of `Ω` and of `K(A)`
    let ξ := A.toScheme.fromSpecStalk (genericPoint A.toScheme)
    obtain ⟨L, _, _, _, φ, hφ⟩ :=
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))).exists_comp_eq_specMap_comp_of_surjective
        (Ω := A.toScheme.functionField) (ξ ≫ A.toOver.hom)
    let x := Spec.map (CommRingCat.ofHom (algebraMap A.toScheme.functionField L)) ≫ ξ
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective φ
    let := (ψ.hom.comp (algebraMap K Ω)).toAlgebra
    let ψ' : Ω →ₐ[K] L := { ψ.hom with commutes' _ := rfl }
    let P : A.Points L := .ofMul (Over.homMk x
      ((Category.assoc _ _ _).trans (hφ.symm.trans (Spec.map_comp _ _).symm)))
    have hP : (Points.mapHom L f P).toMul.left = x ≫ Hom.toSchemeHom f := by
      rw [Points.toMul_mapHom, Over.comp_left]
      -- `P` is by definition the morphism `x` over `Spec K`
      rfl
    rw [Points.natCard_ker_mapHom_congr f ψ', Points.natCard_ker_mapHom_eq_natCard_comp_eq f P, hP]
    exact (Hom.toSchemeHom f).natCard_comp_eq_finSepDegree_of_isDominant hf (x ≫ Hom.toSchemeHom f)
  · have : Algebra.Transcendental (Hom.toSchemeHom f).functionFieldMap.hom.fieldRange
        A.toScheme.functionField := Algebra.transcendental_iff_not_isAlgebraic.mpr fun h ↦
      hf <| RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
        (Hom.toSchemeHom f).functionFieldMap.hom.rangeRestrictField_bijective.surjective)
        (algebraMap_isIntegral_iff.mpr h.isIntegral)
    have hfin : ¬ IsFinite (Hom.toSchemeHom f) := fun _ ↦
      hf (Hom.toSchemeHom f).finite_functionFieldMap_of_locallyQuasiFinite.to_isIntegral
    have : Infinite (Points.mapHom Ω f).ker :=
      not_finite_iff_infinite.mp (mt (isFinite_toSchemeHom_iff_finite_ker_mapHom f Ω).mpr hfin)
    rw [Field.finSepDegree_eq_zero_of_transcendental, Nat.card_eq_zero_of_infinite]

/-- **The degree of a surjective homomorphism is the number of elements of its geometric kernel
times the inseparable degree** `[K(A) : f^* K(B)]_i`. If `f` is not an isogeny, the degree is `0`
and the kernel is infinite. -/
theorem deg_eq_natCard_ker_mapHom_mul_finInsepDegree (f : A ⟶ B)
    [Surjective (Hom.toSchemeHom f)] (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] :
    deg f = Nat.card (Points.mapHom Ω f).ker *
      Field.finInsepDegree (Hom.toSchemeHom f).functionFieldMap.hom.fieldRange
        A.toScheme.functionField := by
  by_cases hf : IsIsogeny f
  · rw [natCard_ker_mapHom_eq_finSepDegree f Ω, Field.finSepDegree_mul_finInsepDegree,
      deg_eq_finrank_fieldRange_functionFieldMap hf]
  · have : Infinite (Points.mapHom Ω f).ker := not_finite_iff_infinite.mp fun h ↦ hf <|
      (isIsogeny_iff f).mpr
        ⟨(isFinite_toSchemeHom_iff_finite_ker_mapHom f Ω).mpr h, inferInstance⟩
    rw [(deg_eq_zero_iff f).mpr hf, Nat.card_eq_zero_of_infinite, zero_mul]

end TauCeti.AlgebraicGeometry.AbelianVariety
