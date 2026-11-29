/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange

/-!
# Weight spaces of a base-changed cocharacter

Let `l : H →ₐc[R] R[T;T⁻¹]` be a cocharacter of the affine group `G = Spec H` and `M` a
representation of `G`. Restricting `M` along `l` grades it by the weight spaces `M_m` on which
`𝔾ₘ` acts by `t ↦ t ^ m`. This file shows that extending scalars along `R → S` commutes with
taking these weight spaces: the `m`-weight space of `S ⊗[R] M` for the base-changed cocharacter
`l.baseChangeCocharacter S` is the base change of `M_m`.

This is the specialization of `TauCeti.DiagonalizableGroup.weightSpace_baseChange` to the
multiplicative group, read through the identification of `R[T;T⁻¹]` with the group algebra of
`Multiplicative ℤ` (`AddMonoidAlgebra.toMultiplicativeBialgEquiv`). No flatness of `S` is
needed.

## Main results

* `BialgHom.weightSpace_baseChangeCocharacter`: the weight spaces of the base-changed cocharacter
  are the base changes of the weight spaces.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open scoped TensorProduct

namespace BialgHom

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [Bialgebra R H]

/-- Mapping the coefficients of a Laurent polynomial along `R → S` commutes with the
identification of Laurent polynomials with the group algebra of `Multiplicative ℤ`. -/
private theorem toMultiplicativeBialgEquiv_mapAlgHom (p : LaurentPolynomial R) :
    AddMonoidAlgebra.toMultiplicativeBialgEquiv S S ℤ
        (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S) p) =
      MonoidAlgebra.mapAlgHom (Multiplicative ℤ) (Algebra.ofId R S)
        (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single m r =>
    simp only [AddMonoidAlgebra.mapAlgHom_single,
      AddMonoidAlgebra.toMultiplicativeBialgEquiv_single, MonoidAlgebra.mapAlgHom_single]

variable (S) (M : Type*) [AddCommGroup M] [Module R M] [TauCeti.Comodule R H M]

/-- **Weight spaces commute with base change of a cocharacter.** For a cocharacter
`l : H →ₐc[R] R[T;T⁻¹]` and a comodule `M` over `H`, the `m`-weight space of `S ⊗[R] M` for
the base-changed cocharacter `l.baseChangeCocharacter S` is the base change of the `m`-weight
space of `M` for `l`. -/
theorem weightSpace_baseChangeCocharacter (l : H →ₐc[R] LaurentPolynomial R) (m : ℤ) :
    letI := TauCeti.Comodule.baseChange (R := R) (H := H) (M := M) S
    TauCeti.DiagonalizableGroup.weightSpace (S ⊗[R] M)
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv S S ℤ).toBialgHom.comp
          (l.baseChangeCocharacter S)).toCoalgHom) (Multiplicative.ofAdd m) =
      (TauCeti.DiagonalizableGroup.weightSpace M
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom)
        (Multiplicative.ofAdd m)).baseChange S := by
  refine TauCeti.DiagonalizableGroup.weightSpace_baseChange M _ _ (fun c ↦ ?_) _
  simp only [BialgHom.toCoalgHom_apply, BialgHom.comp_apply, baseChangeCocharacter_tmul, one_smul]
  exact toMultiplicativeBialgEquiv_mapAlgHom (l c)

end BialgHom
