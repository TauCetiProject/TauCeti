/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals

/-!
# Dynamic subgroups in a tower of base rings

Let `k → L → K` be homomorphisms of commutative rings and let `G = Spec H` be an affine group over
`k`. A cocharacter `l` of `G_L` has a base change to `K`, which is a cocharacter of `(G_L)_K`, and
becomes a cocharacter `l_K` of `G_K` by the isomorphism
`Bialgebra.TensorProduct.baseChangeTowerBialgEquiv`. This file proves that for `K` faithfully flat
over `L`, a closed subgroup `M` of `G` satisfies `M_K = P(l_K)` if and only if `M_L = P(l)`. The same
holds for `Z(l)` and `U(l)`.

So the question whether a dynamic subgroup of a cocharacter is defined over `k` does not change if
the field over which the cocharacter lives is enlarged or, as long as the cocharacter remains
defined, made smaller.

## Main results

* `BialgHom.baseChangeHopfIdeal_eq_parabolicDefiningHopfIdeal_iff`,
  `BialgHom.baseChangeHopfIdeal_eq_leviDefiningHopfIdeal_iff` and
  `BialgHom.baseChangeHopfIdeal_eq_unipotentDefiningHopfIdeal_iff`: the comparison of the subgroups.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TensorProduct

namespace BialgHom

universe u v w

variable {k : Type u} {L H : Type v} {K : Type w} [CommRing k] [CommRing L] [CommRing K]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K] [Module.FaithfullyFlat L K]
  [CommRing H] [HopfAlgebra k H]

/-- The comparison for arbitrary Hopf ideals: if `J'` corresponds to the base change of `J` under the
tower isomorphism, then a Hopf ideal over `k` becomes `J'` over `K` if and only if it becomes `J`
over `L`. -/
private theorem baseChangeHopfIdeal_eq_iff {J : HopfIdeal L (L ⊗[k] H)}
    {J' : HopfIdeal K (K ⊗[k] H)}
    (h : J'.comapOfSurjective
        (CommHopfAlgCat.baseChangeTowerIso (E := L) k K (.of k H)).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (CommHopfAlgCat.baseChangeTowerIso (E := L) k K (.of k H)).hom).2 =
      CommHopfAlgCat.baseChangeHopfIdeal (H := .of L (L ⊗[k] H)) (K := K) J) (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := K) I = J' ↔
      CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := L) I = J := by
  rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _
      (ConcreteCategory.bijective_of_isIso
        (CommHopfAlgCat.baseChangeTowerIso (E := L) k K (.of k H)).hom).2,
    ← CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal, h]
  exact CommHopfAlgCat.baseChangeHopfIdeal_injective.eq_iff

omit [Module.FaithfullyFlat L K] in
private theorem comp_symm_comp_baseChangeTowerIso
    (m : K ⊗[L] (L ⊗[k] H) →ₐc[K] LaurentPolynomial K) :
    (m.comp (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H K).symm.toBialgHom).comp
      (CommHopfAlgCat.baseChangeTowerIso (E := L) k K (.of k H)).hom.hom = m := by
  rw [CommHopfAlgCat.hom_baseChangeTowerIso_hom]
  ext x
  simp

/-- A closed subgroup of `G` over `k` becomes the dynamic parabolic subgroup of the cocharacter `l`
over `L` if and only if it becomes that of the base change of `l` over `K`. -/
theorem baseChangeHopfIdeal_eq_parabolicDefiningHopfIdeal_iff
    (l : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := K) I =
        parabolicDefiningHopfIdeal ((l.baseChangeCocharacter K).comp
          (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H K).symm.toBialgHom) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := L) I =
        parabolicDefiningHopfIdeal l :=
  baseChangeHopfIdeal_eq_iff (by
    rw [comapOfSurjective_parabolicDefiningHopfIdeal_of_injective _ _
        (ConcreteCategory.bijective_of_isIso _).1,
      comp_symm_comp_baseChangeTowerIso, baseChangeHopfIdeal_parabolicDefiningHopfIdeal]) I

/-- A closed subgroup of `G` over `k` becomes the dynamic Levi subgroup of the cocharacter `l`
over `L` if and only if it becomes that of the base change of `l` over `K`. -/
theorem baseChangeHopfIdeal_eq_leviDefiningHopfIdeal_iff
    (l : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := K) I =
        leviDefiningHopfIdeal ((l.baseChangeCocharacter K).comp
          (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H K).symm.toBialgHom) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := L) I =
        leviDefiningHopfIdeal l :=
  baseChangeHopfIdeal_eq_iff (by
    rw [comapOfSurjective_leviDefiningHopfIdeal_of_injective _ _
        (ConcreteCategory.bijective_of_isIso _).1,
      comp_symm_comp_baseChangeTowerIso, baseChangeHopfIdeal_leviDefiningHopfIdeal]) I

/-- A closed subgroup of `G` over `k` becomes the dynamic unipotent subgroup of the cocharacter `l`
over `L` if and only if it becomes that of the base change of `l` over `K`. -/
theorem baseChangeHopfIdeal_eq_unipotentDefiningHopfIdeal_iff
    (l : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := K) I =
        unipotentDefiningHopfIdeal ((l.baseChangeCocharacter K).comp
          (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H K).symm.toBialgHom) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (H := .of k H) (K := L) I =
        unipotentDefiningHopfIdeal l :=
  baseChangeHopfIdeal_eq_iff (by
    rw [comapOfSurjective_unipotentDefiningHopfIdeal_of_injective _ _
        (ConcreteCategory.bijective_of_isIso _).1,
      comp_symm_comp_baseChangeTowerIso, baseChangeHopfIdeal_unipotentDefiningHopfIdeal]) I

end BialgHom
