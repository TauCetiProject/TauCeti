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
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Local degrees below open subgroups of Galois groups

Let `L/K` be a possibly infinite Galois extension of a number field and `H` an open subgroup of
`Gal(L/K)`. For a prime `Q` of `𝓞 L`, the local degree below `Q` in `L ^ H` is the index of
`H ∩ D(Q)` in the decomposition group `D(Q)`. The ramification index alone is the index of
`H ∩ I(Q)` in the inertia group `I(Q)`.

Restriction to the normal closure of `L ^ H` reduces both formulas to the finite case.

If `H` contains `D(Q)`, the residue degree below `Q` in `L ^ H` is one. This holds for every such
subgroup, open or not, and in particular for the decomposition field `L ^ D(Q)`: each element of
`L ^ H` lies in the fixed field of an open subgroup containing `H`.

## Main results

* `Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex_of_isOpen` gives the
  decomposition-group index formula.
* `Ideal.ramificationIdx_under_fixedField_eq_relIndex_of_isOpen` gives the inertia-group index
  formula.
* `Ideal.ramificationIdx_under_fixedField_eq_one_iff_of_isOpen` characterizes ramification index
  one by containment of inertia.
* `Ideal.inertiaDeg_under_fixedField_eq_one_of_stabilizer_le` gives residue degree one below the
  fixed field of any subgroup containing the decomposition group.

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

/-- **Above the decomposition group the residue degree is one.** If a subgroup `H` contains the
decomposition group at `Q`, then the prime below `Q` in `L ^ H` has residue degree one over `𝓞 K`.
The Galois extension `L/K` may be infinite and `H` need not be open, so `H` may be the
decomposition group itself. -/
theorem inertiaDeg_under_fixedField_eq_one_of_stabilizer_le (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {H : Subgroup (L ≃ₐ[K] L)} (hD : stabilizer (L ≃ₐ[K] L) Q ≤ H) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = 1 := by
  have hopen (U : Subgroup (L ≃ₐ[K] L)) (hU : IsOpen (U : Set (L ≃ₐ[K] L)))
      (hDU : stabilizer (L ≃ₐ[K] L) Q ≤ U) :
      (Q.under (𝓞 ↥(fixedField U))).inertiaDeg (𝓞 K) = 1 :=
    (mul_eq_one.1 <| (Q.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex_of_isOpen
      U hU).trans (Subgroup.relIndex_eq_one.2 hDU)).2
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · -- The zero ideal is fixed by every automorphism, so `H` is the whole group.
    have hH : H = ⊤ := top_le_iff.1 fun σ _ ↦ hD (mem_stabilizer_iff.2 (smul_bot σ))
    exact hopen H (hH ▸ isOpen_univ) hD
  -- Every residue class below `Q` in `L ^ H` is represented in `𝓞 K`: apply the open case to the
  -- subgroup fixing one representative.
  have hsurj : Function.Surjective ((Quotient.mk (Q.under (𝓞 ↥(fixedField H)))).comp
      (algebraMap (𝓞 K) (𝓞 ↥(fixedField H)))) := by
    refine Quotient.mk_surjective.forall.2 fun x ↦ ?_
    let M := K⟮(x : L)⟯
    have : FiniteDimensional K M := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have : NumberField M := NumberField.of_module_finite K M
    have hHM : H ≤ M.fixingSubgroup :=
      (le_fixedField_iff_le_fixingSubgroup H M).1
        (adjoin_simple_le_iff.2 (x : fixedField H).property)
    have hf := hopen M.fixingSubgroup M.fixingSubgroup_isOpen (hD.trans hHM)
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hf
    have : (Q.under (𝓞 M)).IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime (under_ne_bot _ hQ) inferInstance
    rw [inertiaDeg_eq_of_isMaximal ((Q.under (𝓞 M)).under (𝓞 K)) (Q.under (𝓞 M))] at hf
    let : Field (𝓞 K ⧸ (Q.under (𝓞 M)).under (𝓞 K)) := Quotient.field _
    let y : 𝓞 M := ⟨⟨x, mem_adjoin_simple_self K _⟩,
      (isIntegral_algHom_iff (M.val.restrictScalars ℤ) M.val.injective).1
        (RingOfIntegers.isIntegral_coe (algebraMap (𝓞 ↥(fixedField H)) (𝓞 L) x))⟩
    obtain ⟨a, ha⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hf).2
      (Quotient.mk _ y)
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    -- `x` and its copy `y` in `𝓞 M` have the same image in `𝓞 L`, so `a - x` lies in `Q`.
    have hyx : algebraMap (𝓞 M) (𝓞 L) y = algebraMap (𝓞 ↥(fixedField H)) (𝓞 L) x :=
      RingOfIntegers.coe_injective rfl
    rw [Quotient.algebraMap_mk_of_liesOver, Quotient.eq, mem_under, map_sub, hyx,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) (𝓞 L)] at ha
    refine ⟨a, ?_⟩
    rwa [RingHom.comp_apply, Quotient.eq, mem_under, map_sub,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 ↥(fixedField H)) (𝓞 L)]
  simpa only [mk_ker] using inertiaDeg_ker_eq_one_of_surjective_comp hsurj

end Ideal
