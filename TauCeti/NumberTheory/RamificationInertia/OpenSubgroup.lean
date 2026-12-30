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
import TauCeti.RingTheory.Invariant.Profinite.Basic
import TauCeti.RingTheory.RamificationInertia.Bijective
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Local degrees below open subgroups of Galois groups

Let `L/K` be a possibly infinite Galois extension of a number field and `H` an open subgroup of
`Gal(L/K)`. For a prime `Q` of `𝓞 L`, the local degree below `Q` in `L ^ H` is the index of
`H ∩ D(Q)` in the decomposition group `D(Q)`. The ramification index alone is the index of
`H ∩ I(Q)` in the inertia group `I(Q)`.

Restriction to the normal closure of `L ^ H` reduces both formulas to the finite case.

If `H` contains `D(Q)`, the residue degree below `Q` in `L ^ H` is one. This holds over any base
field `K` and for every such subgroup, open or not, and in particular for the decomposition field
`L ^ D(Q)`: an integer of `L ^ H` is fixed by `D(Q)`, which maps onto the Galois group of the
residue extension, so its residue class comes from `𝓞 K`.

## Main results

* `Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex_of_isOpen` gives the
  decomposition-group index formula.
* `Ideal.ramificationIdx_under_fixedField_eq_relIndex_of_isOpen` gives the inertia-group index
  formula.
* `Ideal.ramificationIdx_under_fixedField_eq_one_iff_of_isOpen` characterizes ramification index
  one by containment of inertia.
* `Ideal.inertiaDeg_under_fixedField_eq_one_of_stabilizer_le` gives residue degree one below the
  fixed field of any subgroup containing the decomposition group, over any base field.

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

omit [NumberField K] in
/-- An integer of `L` fixed by the decomposition group at `Q` is congruent modulo `Q` to an integer
of `K`. -/
private theorem exists_algebraMap_sub_mem_of_stabilizer_smul_eq (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {y : 𝓞 L} (hy : ∀ σ ∈ stabilizer (L ≃ₐ[K] L) Q, σ • y = y) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) a - y ∈ Q := by
  -- The Galois group acts continuously on the discrete ring `𝓞 L`, with invariant ring `𝓞 K`.
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[K] L) (𝓞 L) :=
    TauCeti.NumberField.RingOfIntegers.continuousSMul K L
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) :=
    TauCeti.NumberField.RingOfIntegers.isInvariant
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · -- Every automorphism fixes the zero ideal, so `y` comes from `𝓞 K`.
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 K) (G := L ≃ₐ[K] L) y
      fun σ ↦ hy σ (mem_stabilizer_iff.2 (smul_bot σ))
    exact ⟨a, by rw [ha, sub_self]; exact zero_mem _⟩
  -- The residue field of `𝓞 K` is algebraic over a finite field, hence perfect, so the residue
  -- extension is Galois, and the decomposition group acts through its full Galois group.
  let P := Q.under (𝓞 K)
  let p := Q.under ℤ
  have hp : p ≠ ⊥ := under_ne_bot _ hQ
  have hpm : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp inferInstance
  have hPp : P.under ℤ = p := under_under Q
  have : P.LiesOver p := ⟨hPp.symm⟩
  have : Q.IsMaximal := isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) Q hpm
  have : P.IsMaximal := isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) P (hPp ▸ hpm)
  let _ : Field (ℤ ⧸ p) := Quotient.field p
  let _ : Field (𝓞 K ⧸ P) := Quotient.field P
  let _ : Field (𝓞 L ⧸ Q) := Quotient.field Q
  have : Finite (ℤ ⧸ p) := finiteQuotientOfFreeOfNeBot p hp
  have : Algebra.IsAlgebraic (ℤ ⧸ p) (𝓞 K ⧸ P) := Algebra.IsIntegral.isAlgebraic
  have : PerfectField (𝓞 K ⧸ P) := Algebra.IsAlgebraic.perfectField (ℤ ⧸ p)
  have : IsGalois (𝓞 K ⧸ P) (𝓞 L ⧸ Q) := Quotient.isGalois_of_profinite (L ≃ₐ[K] L) P Q
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := 𝓞 K ⧸ P)
    (Quotient.mk Q y)).2 fun τ ↦ by
      obtain ⟨σ, rfl⟩ := Quotient.stabilizerHom_surjective_of_profinite (G := L ≃ₐ[K] L) P Q τ
      rw [Quotient.stabilizerHom_apply, Subgroup.smul_def, hy σ σ.property]
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
  exact ⟨a, by rwa [Quotient.algebraMap_mk_of_liesOver, Quotient.eq] at ha⟩

omit [NumberField K] in
/-- **Above the decomposition group the residue degree is one.** If a subgroup `H` contains the
decomposition group at `Q`, then the prime below `Q` in `L ^ H` has residue degree one over `𝓞 K`.
Here `K` is any field, the Galois extension `L/K` may be infinite and `H` need not be open, so `H`
may be the decomposition group itself. -/
theorem inertiaDeg_under_fixedField_eq_one_of_stabilizer_le (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {H : Subgroup (L ≃ₐ[K] L)} (hD : stabilizer (L ≃ₐ[K] L) Q ≤ H) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = 1 := by
  -- Every residue class below `Q` in `L ^ H` is represented in `𝓞 K`, because the decomposition
  -- group fixes the integers of `L ^ H`.
  have hsurj : Function.Surjective ((Quotient.mk (Q.under (𝓞 ↥(fixedField H)))).comp
      (algebraMap (𝓞 K) (𝓞 ↥(fixedField H)))) := by
    refine Quotient.mk_surjective.forall.2 fun x ↦ ?_
    have hfix : ∀ σ ∈ stabilizer (L ≃ₐ[K] L) Q,
        σ • algebraMap (𝓞 ↥(fixedField H)) (𝓞 L) x = algebraMap _ (𝓞 L) x := fun σ hσ ↦
      RingOfIntegers.ext <| (RingOfIntegers.coe_smul' _ _).trans <|
        (mem_fixedField_iff H _).1 (x : fixedField H).property σ (hD hσ)
    obtain ⟨a, ha⟩ := Q.exists_algebraMap_sub_mem_of_stabilizer_smul_eq hfix
    refine ⟨a, ?_⟩
    rwa [RingHom.comp_apply, Quotient.eq, mem_under, map_sub,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 ↥(fixedField H)) (𝓞 L)]
  simpa only [mk_ker] using inertiaDeg_ker_eq_one_of_surjective_comp hsurj

end Ideal
