/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.RamificationInertia.InfiniteGalois
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Subfield
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Local degrees below open subgroups of Galois groups

Let `L/K` be a possibly infinite Galois extension of a number field and `H` an open subgroup of
`Gal(L/K)`. For a prime `Q` of `𝓞 L`, the local degree below `Q` in `L ^ H` is the index of
`H ∩ D(Q)` in the decomposition group `D(Q)`. The ramification index alone is the index of
`H ∩ I(Q)` in the inertia group `I(Q)`.

Restriction to the normal closure of `L ^ H` reduces both formulas to the finite case.

## Main results

* `Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex_of_isOpen` gives the
  decomposition-group index formula.
* `Ideal.ramificationIdx_under_fixedField_eq_relIndex_of_isOpen` gives the inertia-group index
  formula.
* `Ideal.ramificationIdx_under_fixedField_eq_one_iff_of_isOpen` characterizes ramification index
  one by containment of inertia.
* `Ideal.inertiaDeg_under_fixedField_eq_one_of_stabilizer_le_of_isOpen` gives residue degree one
  when the open subgroup contains the decomposition group.

See J. Neukirch, *Algebraic Number Theory*, Chapter I, §9.
-/

public section

open IntermediateField MulAction NumberField
open scoped NumberField Pointwise

namespace Ideal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]

private theorem index_formulas_under_fixedField_of_isOpen (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (H : Subgroup (L ≃ₐ[K] L)) (hH : IsOpen (H : Set (L ≃ₐ[K] L))) :
    ((Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) *
        (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) =
      H.relIndex (stabilizer (L ≃ₐ[K] L) Q)) ∧
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) =
      H.relIndex (Q.inertia (L ≃ₐ[K] L)) := by
  let E := fixedField H
  have : FiniteDimensional K E := finiteDimensional_fixedField_of_isOpen hH
  let F := FiniteGaloisIntermediateField.normalClosure K E
  have : NumberField F := NumberField.of_module_finite K F
  have hEF : E ≤ F.toIntermediateField := FiniteGaloisIntermediateField.le_normalClosure K E
  let E' := restrict hEF
  let Q' := Q.under (𝓞 F)
  have hH' : E'.fixingSubgroup.comap (AlgEquiv.restrictNormalHom F.toIntermediateField) = H := by
    have hlift : lift E' = E := lift_restrict hEF
    rw [← fixingSubgroup_lift, hlift]
    exact fixingSubgroup_fixedField_of_isOpen hH
  have hf : H.relIndex (stabilizer (L ≃ₐ[K] L) Q) =
      E'.fixingSubgroup.relIndex (stabilizer (F ≃ₐ[K] F) Q') := by
    rw [← hH', Subgroup.relIndex_comap, map_stabilizer_restrictNormalHom Q]
  have he : H.relIndex (Q.inertia (L ≃ₐ[K] L)) =
      E'.fixingSubgroup.relIndex (Q'.inertia (F ≃ₐ[K] F)) := by
    rw [← hH', Subgroup.relIndex_comap, map_inertia_restrictNormalHom Q]
  have hd := Q'.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex E'.fixingSubgroup
  have hi := Q'.ramificationIdx_under_fixedField_eq_relIndex E'.fixingSubgroup
  let e := RingOfIntegers.mapAlgEquiv (restrictAlgEquiv hEF)
  rw [InfiniteGalois.fixedField_fixingSubgroup, under_restrict_eq_map Q hEF,
    ramificationIdx_map_algEquiv e, inertiaDeg_map_algEquiv e] at hd
  rw [InfiniteGalois.fixedField_fixingSubgroup, under_restrict_eq_map Q hEF,
    ramificationIdx_map_algEquiv e] at hi
  exact ⟨hd.trans hf.symm, hi.trans he.symm⟩

/-- The local degree below `Q` in the fixed field of an open subgroup `H` is the relative index
of `H` in the decomposition group at `Q`. The Galois extension `L/K` may be infinite. -/
theorem ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex_of_isOpen
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsOpen (H : Set (L ≃ₐ[K] L))) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) *
        (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) =
      H.relIndex (stabilizer (L ≃ₐ[K] L) Q) :=
  (Q.index_formulas_under_fixedField_of_isOpen H hH).1

/-- The ramification index below `Q` in the fixed field of an open subgroup `H` is the relative
index of `H` in the inertia group at `Q`. The Galois extension `L/K` may be infinite. -/
theorem ramificationIdx_under_fixedField_eq_relIndex_of_isOpen
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsOpen (H : Set (L ≃ₐ[K] L))) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) =
      H.relIndex (Q.inertia (L ≃ₐ[K] L)) :=
  (Q.index_formulas_under_fixedField_of_isOpen H hH).2

/-- The prime below `Q` in the fixed field of an open subgroup has ramification index one exactly
when the subgroup contains the inertia group at `Q`. -/
theorem ramificationIdx_under_fixedField_eq_one_iff_of_isOpen
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L))
    (hH : IsOpen (H : Set (L ≃ₐ[K] L))) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) = 1 ↔
      Q.inertia (L ≃ₐ[K] L) ≤ H := by
  rw [Q.ramificationIdx_under_fixedField_eq_relIndex_of_isOpen H hH, Subgroup.relIndex_eq_one]

/-- If an open subgroup contains the decomposition group at `Q`, the residue degree below `Q`
in its fixed field is one. -/
theorem inertiaDeg_under_fixedField_eq_one_of_stabilizer_le_of_isOpen
    (Q : Ideal (𝓞 L)) [Q.IsPrime] {H : Subgroup (L ≃ₐ[K] L)}
    (hH : IsOpen (H : Set (L ≃ₐ[K] L))) (hD : stabilizer (L ≃ₐ[K] L) Q ≤ H) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = 1 := by
  have h := Q.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex_of_isOpen H hH
  exact (mul_eq_one.1 (h.trans (Subgroup.relIndex_eq_one.2 hD))).2

end Ideal
