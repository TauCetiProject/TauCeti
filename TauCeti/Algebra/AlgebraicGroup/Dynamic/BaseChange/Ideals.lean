/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Base change of the defining ideals of dynamic subgroups

The defining Hopf ideals of the dynamic parabolic, Levi, and unipotent subgroup commute
with arbitrary extension of the base ring. Thus formation of these closed subgroup
schemes commutes with base change, including passage to geometric fibres.

The proof compares points over every commutative value algebra using
`Dynamic.BaseChange.Points`, then recovers the defining ideals by their universal quotient
points. No reducedness or flatness assumption is needed; in particular the result retains
infinitesimal subgroup structure. The existing `CommHopfAlgCat.quotientBaseChangeIso`
turns these ideal identities into the corresponding coordinate-algebra isomorphisms.

The dynamic Levi subgroup `Z(l)` is commutative when its coordinate Hopf algebra is cocommutative.
This property passes to every base change, and it descends along an injective map of rings when
`Z(l)` is flat. For a cocharacter defined over an intermediate ring of a tower `R → S → T`, the
compatibility of all three subgroups with base change and the descent of commutativity are also
stated with `T ⊗[R] H` in place of `T ⊗[S] (S ⊗[R] H)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.Cocharacter

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [CommRing H] [HopfAlgebra R H]

/-- Formation of the dynamic parabolic defining Hopf ideal commutes with arbitrary base change. -/
@[simp]
theorem baseChangeHopfIdeal_parabolicDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := _root_.CommHopfAlgCat.of R H)
        (K := S) (parabolicDefiningHopfIdeal l) =
      parabolicDefiningHopfIdeal (l.baseChangeCocharacter S) := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
  rintro ⟨A, _, _⟩
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  ext g
  let g₀ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := A)).symm g
  have hp := CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
    (H := _root_.CommHopfAlgCat.of R H) (K := S) (parabolicDefiningHopfIdeal l) g₀
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hp ⊢
  simpa only [g₀, MulEquiv.apply_symm_apply] using
    hp.symm.trans (baseChangePointsMulEquiv_mem_parabolic_iff (S := S) l g₀).symm

/-- Formation of the dynamic Levi defining Hopf ideal commutes with arbitrary base change. -/
@[simp]
theorem baseChangeHopfIdeal_leviDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := _root_.CommHopfAlgCat.of R H)
        (K := S) (leviDefiningHopfIdeal l) =
      leviDefiningHopfIdeal (l.baseChangeCocharacter S) := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
  rintro ⟨A, _, _⟩
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  ext g
  let g₀ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := A)).symm g
  have hp := CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
    (H := _root_.CommHopfAlgCat.of R H) (K := S) (leviDefiningHopfIdeal l) g₀
  rw [quotientPointsSubgroup_leviDefiningHopfIdeal] at hp ⊢
  simpa only [g₀, MulEquiv.apply_symm_apply] using
    hp.symm.trans (baseChangePointsMulEquiv_mem_levi_iff (S := S) l g₀).symm

/-- Formation of the dynamic unipotent defining Hopf ideal commutes with arbitrary base change. -/
@[simp]
theorem baseChangeHopfIdeal_unipotentDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.baseChangeHopfIdeal (H := _root_.CommHopfAlgCat.of R H)
        (K := S) l.unipotentDefiningHopfIdeal =
      (l.baseChangeCocharacter S).unipotentDefiningHopfIdeal := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
  rintro ⟨A, _, _⟩
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  ext g
  let g₀ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := A)).symm g
  have hp := CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
    (H := _root_.CommHopfAlgCat.of R H) (K := S) l.unipotentDefiningHopfIdeal g₀
  rw [BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal] at hp ⊢
  simpa only [g₀, MulEquiv.apply_symm_apply] using
    hp.symm.trans (baseChangePointsMulEquiv_mem_unipotent_iff (S := S) l g₀).symm

section Tower

variable {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

private theorem kerOfSurjective_baseChangeTowerBialgEquiv_symm (h : Function.Surjective
    (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom) :
    HopfIdeal.kerOfSurjective _ h = ⊥ := by
  rw [HopfIdeal.kerOfSurjective_eq_bot_iff]
  simpa only [BialgEquiv.coe_toBialgHom] using EquivLike.injective
    (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm

/-- **Dynamic parabolic subgroups and base change in stages.** Let `l` be a cocharacter of
`Spec (S ⊗[R] H)` and let `T` be an `S`-algebra. Under the identification of `T ⊗[S] (S ⊗[R] H)`
with `T ⊗[R] H`, the base change of `P(l)` to `T` is the dynamic parabolic subgroup of the
cocharacter of `Spec (T ⊗[R] H)` given by `l`. -/
theorem comapOfSurjective_baseChangeHopfIdeal_parabolicDefiningHopfIdeal
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    (CommHopfAlgCat.baseChangeHopfIdeal (H := _root_.CommHopfAlgCat.of S (S ⊗[R] H)) (K := T)
        (parabolicDefiningHopfIdeal l)).comapOfSurjective
          (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom
          (by
            simpa only [BialgEquiv.coe_toBialgHom] using EquivLike.surjective
              (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm) =
      parabolicDefiningHopfIdeal ((l.baseChangeCocharacter T).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom) := by
  rw [baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
    BialgHom.comapOfSurjective_parabolicDefiningHopfIdeal,
    kerOfSurjective_baseChangeTowerBialgEquiv_symm, sup_bot_eq]

/-- **Dynamic Levi subgroups and base change in stages.** Let `l` be a cocharacter of
`Spec (S ⊗[R] H)` and let `T` be an `S`-algebra. Under the identification of `T ⊗[S] (S ⊗[R] H)`
with `T ⊗[R] H`, the base change of `Z(l)` to `T` is the dynamic Levi subgroup of the
cocharacter of `Spec (T ⊗[R] H)` given by `l`. -/
theorem comapOfSurjective_baseChangeHopfIdeal_leviDefiningHopfIdeal
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    (CommHopfAlgCat.baseChangeHopfIdeal (H := _root_.CommHopfAlgCat.of S (S ⊗[R] H)) (K := T)
        (leviDefiningHopfIdeal l)).comapOfSurjective
          (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom
          (by
            simpa only [BialgEquiv.coe_toBialgHom] using EquivLike.surjective
              (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm) =
      leviDefiningHopfIdeal ((l.baseChangeCocharacter T).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom) := by
  rw [baseChangeHopfIdeal_leviDefiningHopfIdeal,
    BialgHom.comapOfSurjective_leviDefiningHopfIdeal,
    kerOfSurjective_baseChangeTowerBialgEquiv_symm, sup_bot_eq]

/-- **Dynamic unipotent subgroups and base change in stages.** Let `l` be a cocharacter of
`Spec (S ⊗[R] H)` and let `T` be an `S`-algebra. Under the identification of `T ⊗[S] (S ⊗[R] H)`
with `T ⊗[R] H`, the base change of `U(l)` to `T` is the dynamic unipotent subgroup of the
cocharacter of `Spec (T ⊗[R] H)` given by `l`. -/
theorem comapOfSurjective_baseChangeHopfIdeal_unipotentDefiningHopfIdeal
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    (CommHopfAlgCat.baseChangeHopfIdeal (H := _root_.CommHopfAlgCat.of S (S ⊗[R] H)) (K := T)
        l.unipotentDefiningHopfIdeal).comapOfSurjective
          (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom
          (by
            simpa only [BialgEquiv.coe_toBialgHom] using EquivLike.surjective
              (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm) =
      BialgHom.unipotentDefiningHopfIdeal ((l.baseChangeCocharacter T).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom) := by
  rw [baseChangeHopfIdeal_unipotentDefiningHopfIdeal,
    BialgHom.comapOfSurjective_unipotentDefiningHopfIdeal,
    kerOfSurjective_baseChangeTowerBialgEquiv_symm, sup_bot_eq]

end Tower

section Commutative

universe u v w

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{v} R} (l : H →ₐc[R] LaurentPolynomial R)
  (S : Type w) [CommRing S] [Algebra R S]

/-- If the dynamic Levi subgroup `Z(l)` is commutative, then so is the dynamic Levi subgroup of
every base change of the cocharacter `l`. -/
theorem isCocomm_quotient_leviDefiningHopfIdeal_baseChangeCocharacter
    [Coalgebra.IsCocomm R (CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))] :
    Coalgebra.IsCocomm S (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := S) H)
      (leviDefiningHopfIdeal (l.baseChangeCocharacter S))) := by
  rw [← baseChangeHopfIdeal_leviDefiningHopfIdeal]
  let e := CommHopfAlgCat.quotientBaseChangeIso (K := S) (leviDefiningHopfIdeal l)
  have : Coalgebra.IsCocomm S (CommHopfAlgCat.baseChange (K := S)
      (CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))) :=
    inferInstanceAs (Coalgebra.IsCocomm S
      (S ⊗[R] CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)))
  exact Coalgebra.IsCocomm.of_surjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2

/-- **Commutativity of the dynamic Levi subgroup descends** along an injective map `R → S` if
`Z(l)` is flat over `R`. -/
theorem isCocomm_quotient_leviDefiningHopfIdeal_of_baseChangeCocharacter [FaithfulSMul R S]
    [Module.Flat R (CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))]
    [h : Coalgebra.IsCocomm S (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := S) H)
      (leviDefiningHopfIdeal (l.baseChangeCocharacter S)))] :
    Coalgebra.IsCocomm R (CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) := by
  rw [← baseChangeHopfIdeal_leviDefiningHopfIdeal] at h
  let e := CommHopfAlgCat.quotientBaseChangeIso (K := S) (leviDefiningHopfIdeal l)
  have : Coalgebra.IsCocomm S (S ⊗[R] CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) :=
    Coalgebra.IsCocomm.of_surjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2
  exact Coalgebra.IsCocomm.of_baseChange_of_flat (K := S)

/-- **Descent of commutativity in a tower.** Let `l` be a cocharacter of `Spec (S ⊗[R] H)` and let
`S → T` be injective. If the dynamic Levi subgroup of the cocharacter of `Spec (T ⊗[R] H)` given by
`l` is commutative and `Z(l)` is flat over `S`, then `Z(l)` is commutative. -/
theorem isCocomm_quotient_leviDefiningHopfIdeal_of_baseChangeTower {S : Type w} [CommRing S]
    [Algebra R S] (l : CommHopfAlgCat.baseChange (K := S) H →ₐc[S] LaurentPolynomial S)
    (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [FaithfulSMul S T]
    [Module.Flat S (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := S) H)
      (leviDefiningHopfIdeal l))]
    [Coalgebra.IsCocomm T (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := T) H)
      (leviDefiningHopfIdeal ((l.baseChangeCocharacter T).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).symm.toBialgHom)))] :
    Coalgebra.IsCocomm S (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := S) H)
      (leviDefiningHopfIdeal l)) := by
  let e := TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T
  have he : Function.Surjective e.symm.toBialgHom := by
    simpa only [BialgEquiv.coe_toBialgHom] using EquivLike.surjective e.symm
  have := BialgHom.isCocomm_quotient_leviDefiningHopfIdeal_of_comp e.symm.toBialgHom he
    (l.baseChangeCocharacter T)
  exact isCocomm_quotient_leviDefiningHopfIdeal_of_baseChangeCocharacter l T

end Commutative

end TauCeti.Cocharacter
