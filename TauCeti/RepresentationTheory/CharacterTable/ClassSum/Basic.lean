/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ConjFinite
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Class sums in a finite group algebra

This file defines the element of a group algebra obtained by summing the members of a conjugacy
class.  It proves that every class sum is central, the first input to the class-algebra side of
finite-group character theory.  The augmentation of a class sum is the size of the class.  Dually,
`TauCeti.classCoeff k C` is the `k`-linear functional on `k[G]` summing the coefficients over the
members of `C`.
-/

public section

namespace TauCeti

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

section

/-- The sum in `k[G]` of the elements in the conjugacy class `C`. -/
noncomputable def classSum (k : Type*) [Semiring k] (C : ConjClasses G) : MonoidAlgebra k G :=
  ∑ x : C.carrier, MonoidAlgebra.of k G x

/-- A class sum is the sum of the basis elements in its conjugacy class. -/
theorem classSum_eq_sum {k : Type*} [Semiring k] (C : ConjClasses G) :
    classSum k C = ∑ x : C.carrier, MonoidAlgebra.of k G x := by
  rfl

/-- The augmentation of the class sum of `C` is `|C|`. -/
@[simp]
theorem augmentation_classSum {k : Type*} [Semiring k] (C : ConjClasses G) :
    MonoidAlgebra.augmentation k G (classSum k C) = (Nat.card C.carrier : k) := by
  simp [classSum_eq_sum]

/-- The coefficient of `g` in the class sum of `C` is `1` if `g` lies in `C`, and `0` otherwise. -/
@[simp]
theorem classSum_coeff {k : Type*} [Semiring k] (C : ConjClasses G) (g : G) :
    (classSum k C).coeff g = if ConjClasses.mk g = C then 1 else 0 := by
  rw [classSum_eq_sum, MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : ConjClasses.mk g = C
  · rw [ite_eq_left hg,
      Finset.sum_eq_single (⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr hg⟩ : C.carrier)]
    · simp
    · exact fun b _ hb => ite_eq_right fun h => hb (Subtype.ext h.symm)
    · simp
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hg ?_
    rw [h]
    exact ConjClasses.mem_carrier_iff_mk_eq.mp c.property

omit [Fintype G] [DecidableEq G] in
/-- Conjugation by `g` permutes every conjugacy class. -/
def conjugateCarrierEquiv (g : G) (C : ConjClasses G) : C.carrier ≃ C.carrier where
  toFun x := ⟨g * x * g⁻¹, by
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    have hx := ConjClasses.mem_carrier_iff_mk_eq.mp x.property
    apply Eq.trans _ hx
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    exact isConj_iff.mpr ⟨g⁻¹, by simp [mul_assoc]⟩⟩
  invFun x := ⟨g⁻¹ * x * g, by
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    have hx := ConjClasses.mem_carrier_iff_mk_eq.mp x.property
    apply Eq.trans _ hx
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    exact isConj_iff.mpr ⟨g, by simp [mul_assoc]⟩⟩
  left_inv x := by
    ext
    simp [mul_assoc]
  right_inv x := by
    ext
    simp [mul_assoc]

omit [Fintype G] [DecidableEq G] in
/-- `conjugateCarrierEquiv g C` sends `x` to its conjugate `g * x * g⁻¹`. -/
@[simp]
theorem conjugateCarrierEquiv_apply (g : G) (C : ConjClasses G) (x : C.carrier) :
    (conjugateCarrierEquiv g C x : G) = g * x * g⁻¹ := by
  simp [conjugateCarrierEquiv]

/-- A class sum commutes with each group element in the group algebra. -/
theorem classSum_commutes {k : Type*} [Semiring k] (C : ConjClasses G) (g : G) :
    classSum k C * MonoidAlgebra.of k G g = MonoidAlgebra.of k G g * classSum k C := by
  rw [classSum_eq_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [← (MonoidAlgebra.of k G).map_mul]
  rw [← (conjugateCarrierEquiv g C).sum_comp fun x => MonoidAlgebra.of k G (x * g)]
  congr 1
  ext x
  simp [mul_assoc]

end

/-- The conjugacy class of a central element `g` is `{g}`, so its class sum is `g`. -/
theorem classSum_mk_of_mem_center (k : Type*) [Semiring k] {g : G} (hg : g ∈ Subgroup.center G) :
    classSum k (ConjClasses.mk g) = MonoidAlgebra.of k G g := by
  ext x
  simp only [classSum_coeff, ConjClasses.mk_eq_mk_iff_isConj, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr ⟨fun h => h.eq_of_right_mem_center hg, fun h => h ▸ IsConj.refl x⟩
    rfl rfl

/-- The class sum of the conjugacy class of `1` is the unit of the group algebra: that class is the
singleton `{1}` (`ConjClasses.carrier_mk_one`). -/
@[simp]
theorem classSum_mk_one (k : Type*) [Semiring k] :
    classSum k (ConjClasses.mk (1 : G)) = 1 := by
  ext g
  simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ConjClasses.mk_eq_mk_iff_isConj]

/-- Every class sum lies in the center of the group algebra. -/
theorem classSum_mem_center (k : Type*) [CommSemiring k] (C : ConjClasses G) :
    classSum k C ∈ Subalgebra.center k (MonoidAlgebra k G) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of g => exact (classSum_commutes C g).symm
  | add x y hx hy =>
    rw [mul_add, add_mul, hx, hy]
  | smul r x hx =>
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

end TauCeti

/-! ### Coefficient sums over a conjugacy class -/

namespace TauCeti

variable {G : Type*} [Group G] [Fintype G]

open Classical in
/-- The sum of the coefficients of an element of `k[G]` over a conjugacy class. -/
noncomputable def classCoeff (k : Type*) [CommSemiring k] (C : ConjClasses G) :
    MonoidAlgebra k G →ₗ[k] k where
  toFun x := ∑ g ∈ Finset.univ.filter (fun g ↦ ConjClasses.mk g = C), x.coeff g
  map_add' x y := by simp [MonoidAlgebra.coeff_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [MonoidAlgebra.coeff_smul, Finset.mul_sum]

open Classical in
/-- `classCoeff k C x` is the sum of the coefficients of `x` at the members of `C`. -/
theorem classCoeff_apply {k : Type*} [CommSemiring k] (C : ConjClasses G)
    (x : MonoidAlgebra k G) :
    classCoeff k C x = ∑ g ∈ Finset.univ.filter (fun g ↦ ConjClasses.mk g = C), x.coeff g :=
  (rfl)

open Classical in
/-- The coefficient sum over `C` of `single h r` is `r` if `h ∈ C`, and `0` otherwise. -/
@[simp]
theorem classCoeff_single {k : Type*} [CommSemiring k] (C : ConjClasses G) (h : G) (r : k) :
    classCoeff k C (MonoidAlgebra.single h r) = if ConjClasses.mk h = C then r else 0 := by
  rw [classCoeff_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- `classCoeff k C x` is the value at `C` of the pushforward of the coefficients of `x` along
`ConjClasses.mk`. -/
theorem classCoeff_eq_mapDomain_apply {k : Type*} [CommSemiring k] (C : ConjClasses G)
    (x : MonoidAlgebra k G) :
    classCoeff k C x = Finsupp.mapDomain ConjClasses.mk x.coeff C := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Finsupp.mapDomain_add]
  | single g r => simp [Finsupp.mapDomain_single, Finsupp.single_apply, eq_comm]

end TauCeti
