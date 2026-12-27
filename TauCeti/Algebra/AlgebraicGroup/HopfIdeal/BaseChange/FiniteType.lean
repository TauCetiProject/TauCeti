/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv

/-!
# Base change of Hopf ideals of finite-type Hopf algebras

A closed subgroup of an affine group of finite type over `k` is cut out by a Hopf ideal `I` of
its coordinate Hopf algebra `H`, and its coordinate Hopf algebra `H ⧸ I` is again of finite type.
This file restates, in the full subcategory `FiniteTypeCommHopfAlgCat` of finite-type commutative
Hopf algebras, the base-change comparisons of
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange` that are used for closed subgroups defined
by a universal property, such as the radicals: there the Hopf ideal over the extension field is
known only up to an equality with the base change of the Hopf ideal over the ground field.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.quotientBaseChangeIsoOfEq`: if the base change of a Hopf
  ideal `I` of `H` equals a Hopf ideal `J` of `K ⊗[k] H`, then `K ⊗[k] (H ⧸ I) ≅ (K ⊗[k] H) ⧸ J`,
  compatibly with the quotient morphisms.
* `TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal`,
  `TauCeti.FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv` and
  `TauCeti.FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso`:
  base change of Hopf ideals in stages, and transport along an equivalence of extension rings, as
  pullbacks along the finite-type tower comparison
  `TauCeti.FiniteTypeCommHopfAlgCat.baseChangeTowerIso`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d, 2.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u v w

noncomputable section

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]

section Quotient

variable {H : FiniteTypeCommHopfAlgCat.{u, v} k}

/-- **Base change of a closed subgroup with a prescribed Hopf ideal.** If the base change of the
Hopf ideal `I` of `H` is the Hopf ideal `J` of `K ⊗[k] H`, then the scalar extension of the
quotient `H ⧸ I` is canonically isomorphic to `(K ⊗[k] H) ⧸ J`.

Geometrically, the base change of the closed subgroup cut out by `I` is the closed subgroup cut
out by `J`. This is `CommHopfAlgCat.quotientBaseChangeIsoOfMapEq` for the identity of `K ⊗[k] H`,
in the finite-type full subcategory. -/
def quotientBaseChangeIsoOfEq (I : HopfIdeal k H) (J : HopfIdeal K (baseChange (K := K) H))
    (h : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I = J) :
    baseChange (K := K) (quotient H I) ≅ quotient (baseChange (K := K) H) J :=
  ObjectProperty.isoMk _ <|
    CommHopfAlgCat.quotientBaseChangeIsoOfMapEq I J
      (Iso.refl (CommHopfAlgCat.baseChange (K := K) H.obj))
      (by rw [Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, HopfIdeal.map_id, h])

/-- The comparison `quotientBaseChangeIsoOfEq` commutes with the quotient morphisms. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfEq_hom (I : HopfIdeal k H)
    (J : HopfIdeal K (baseChange (K := K) H))
    (h : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I = J) :
    baseChangeMap (K := K) (mkQuotient H I) ≫ (quotientBaseChangeIsoOfEq I J h).hom =
      mkQuotient (baseChange (K := K) H) J := by
  apply ObjectProperty.hom_ext
  simp only [quotientBaseChangeIsoOfEq, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom,
    Iso.refl_hom, Category.id_comp]

/-- The inverse of the comparison `quotientBaseChangeIsoOfEq` commutes with the quotient
morphisms. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientBaseChangeIsoOfEq_inv (I : HopfIdeal k H)
    (J : HopfIdeal K (baseChange (K := K) H))
    (h : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I = J) :
    mkQuotient (baseChange (K := K) H) J ≫ (quotientBaseChangeIsoOfEq I J h).inv =
      baseChangeMap (K := K) (mkQuotient H I) := by
  rw [← baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfEq_hom I J h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Quotient

section Tower

variable (k K) {E : Type v} [CommRing E] [Algebra k E] [Algebra E K] [IsScalarTower k E K]

/-- **Base change of Hopf ideals composes in stages.** This is
`CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal` with the pullback taken along the
finite-type tower comparison `baseChangeTowerIso`, the form that applies to statements about
isomorphisms in `FiniteTypeCommHopfAlgCat`. -/
theorem baseChangeHopfIdeal_baseChangeHopfIdeal (H : FiniteTypeCommHopfAlgCat.{u, v} k)
    (J : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (CommHopfAlgCat.baseChangeHopfIdeal (K := E) J) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).comapOfSurjective
        (toBialgHom (baseChangeTowerIso (E := E) k K H).hom)
        (ConcreteCategory.bijective_of_isIso (baseChangeTowerIso (E := E) k K H).hom).2 := by
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal k K (E := E)]
  simp only [toBialgHom, baseChangeTowerIso_hom_hom]

/-- The two-step base change of a Hopf ideal, pulled back along the inverse of the finite-type
tower comparison, is its one-step base change. -/
theorem comapOfSurjective_baseChangeTowerIso_inv (H : FiniteTypeCommHopfAlgCat.{u, v} k)
    (J : HopfIdeal k H) :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := E) J)).comapOfSurjective
        (toBialgHom (baseChangeTowerIso (E := E) k K H).inv)
        (ConcreteCategory.bijective_of_isIso (baseChangeTowerIso (E := E) k K H).inv).2 =
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) J := by
  simp only [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal k K (E := E), toBialgHom,
    baseChangeTowerIso_inv_hom]
  exact CommHopfAlgCat.comapOfSurjective_inv_hom
    (CommHopfAlgCat.baseChangeTowerIso (E := E) k K H.obj).symm _

end Tower

/-- When `K₂` carries a `K₁`-algebra structure agreeing with `e : K₁ ≃ₐ[k] K₂`, transport of a
Hopf ideal along `e` is the pullback of its base change along the inverse finite-type tower
comparison. This is `CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso`
with the pullback taken along `baseChangeTowerIso` in `FiniteTypeCommHopfAlgCat`. -/
theorem mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso
    {K₁ : Type v} {K₂ : Type w} [CommRing K₁] [CommRing K₂]
    [Algebra k K₁] [Algebra k K₂] [Algebra K₁ K₂] [IsScalarTower k K₁ K₂]
    {H : FiniteTypeCommHopfAlgCat.{u, v} k}
    (e : K₁ ≃ₐ[k] K₂) (he : ∀ s : K₁, algebraMap K₁ K₂ s = e s)
    (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e I =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K₂) I).comapOfSurjective
        (toBialgHom (baseChangeTowerIso (E := K₁) k K₂ H).inv)
        (ConcreteCategory.bijective_of_isIso (baseChangeTowerIso (E := K₁) k K₂ H).inv).2 := by
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e he]
  simp only [toBialgHom, baseChangeTowerIso_inv_hom]

end

end TauCeti.FiniteTypeCommHopfAlgCat
