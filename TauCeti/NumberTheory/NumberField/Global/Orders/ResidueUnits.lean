/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.Algebra.CharP.Quotient
import Mathlib.Data.ZMod.Units
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.Global.Orders.Overorder
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Residue units and the kernel of extension to an overorder

For orders `O ⊆ A` of a number field, the classes of `O` that become principal in `A`
are represented by contractions of principal ideals with generator in `A`. We use
`NumberFieldOrder.residueUnitsToPic` to describe these classes by residue units of `A`.
A representative gives the trivial class precisely when multiplication by a unit of
`A` puts it in `O`.

For `O = ℤ + cm 𝓞 K` and `A = ℤ + c 𝓞 K`, the relevant residues are modulo `m A`.
Even for prime `m`, the ideal `m A` can differ from the conductor of `O`. We lift units
modulo the intersection of these ideals before taking the Picard class.
This retains the global unit image in the description of the relative ring class group.

The main result is `residueUnitsQuotientEquivKerMapPic`. Its construction follows the
first-isomorphism-theorem argument of `narrowSignQuotientEquivKerNarrowToPic`, here
using `relativeResidueUnitsToPic` in place of the sign boundary.

## References

* C. Cornut and V. Vatsal, *Nontriviality of Rankin–Selberg L-functions and CM points*,
  §2.3 and Appendix §6.1.
* D. A. Cox, *Primes of the Form x² + ny²*, §7.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O A : NumberFieldOrder K}

/-- A residue unit represented in the overorder gives the trivial Picard class exactly
when a unit of the overorder carries its representative into the smaller order. -/
theorem residueUnitsToPic_eq_one_iff_of_mem (h : O.toSubalgebra ≤ A.toSubalgebra)
    {u : (𝓞 K ⧸ O.conductor)ˣ} {x : A.toRingOfIntegers}
    (hu : u.val = Ideal.Quotient.mk O.conductor (x : 𝓞 K)) :
    O.residueUnitsToPic u = 1 ↔
      ∃ ε : A.toRingOfIntegersˣ, (↑(x * ε.val) : 𝓞 K) ∈ O.toRingOfIntegers := by
  let r := Units.map (Ideal.Quotient.mk O.conductor).toMonoidHom
  have hmul (e : (𝓞 K)ˣ) : u * r e ∈ O.orderResidueUnits ↔
      (x : 𝓞 K) * e.val ∈ O.toRingOfIntegers := by
    rw [mem_orderResidueUnits_iff, Units.val_mul, hu, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_mul]
    exact ⟨fun ⟨_, hy, he⟩ => O.mem_toRingOfIntegers_of_mk_eq hy he,
      fun hx => ⟨_, hx, rfl⟩⟩
  rw [← MonoidHom.mem_ker, ker_residueUnitsToPic]
  constructor
  · intro hu'
    obtain ⟨w, hw, _, ⟨e, rfl⟩, he⟩ := Subgroup.mem_sup.mp hu'
    have hx : (x : 𝓞 K) * (e⁻¹).val ∈ O.toRingOfIntegers := by
      apply (hmul e⁻¹).mp
      rw [map_inv, ← he, mul_inv_cancel_right]
      exact hw
    -- Reduce to the conductor of A to recognize the correcting unit.
    let π := Units.map (Ideal.Quotient.factor (conductor_mono h)).toMonoidHom
    have hxA : π u ∈ A.orderResidueUnits := by
      apply A.mem_orderResidueUnits_iff.mpr
      exact ⟨_, x.property, by simp [π, hu]⟩
    have heA : e⁻¹ ∈ (Units.map (A.toRingOfIntegers.val : A.toRingOfIntegers →* 𝓞 K)).range := by
      rw [← comap_orderResidueUnits, Subgroup.mem_comap]
      have hp : π (u * r e⁻¹) ∈ A.orderResidueUnits := by
        apply A.mem_orderResidueUnits_iff.mpr
        refine ⟨_, toRingOfIntegers_le_toRingOfIntegers_iff.mpr h hx, ?_⟩
        simp [π, r, hu]
      rw [map_mul] at hp
      exact (Subgroup.mul_mem_cancel_left _ hxA).mp hp
    obtain ⟨ε, hε⟩ := heA
    rw [← hε] at hx
    exact ⟨ε, hx⟩
  · rintro ⟨ε, hε⟩
    let e := Units.map (A.toRingOfIntegers.val : A.toRingOfIntegers →* 𝓞 K) ε
    exact Subgroup.mem_sup.mpr ⟨_, (hmul e).mpr hε, _, ⟨e⁻¹, rfl⟩, by
      rw [map_inv, mul_inv_cancel_right]⟩

/-- A class dies on extension to `A` exactly when it comes from a residue unit represented
by an element of `A` modulo the conductor of `O`. -/
theorem mem_ker_mapPic_ofLE_iff_exists_residueUnit (h : O.toSubalgebra ≤ A.toSubalgebra)
    {c : Pic O} :
    c ∈ (Hom.ofLE h).mapPic.ker ↔ ∃ (x : A.toRingOfIntegers) (u : (𝓞 K ⧸ O.conductor)ˣ),
      u.val = Ideal.Quotient.mk O.conductor (x : 𝓞 K) ∧ O.residueUnitsToPic u = c := by
  constructor
  · intro hc
    obtain ⟨J, rfl⟩ := O.picClass_surjective c
    rw [MonoidHom.mem_ker, mapPic_ofLE_picClass, picClass_eq_one_iff] at hc
    obtain ⟨x, hx, hJ⟩ := hc
    rw [coe_integralIdealsPrimeToInclusion] at hJ
    have hu : IsUnit (Ideal.Quotient.mk O.conductor x) := by
      rw [Ideal.Quotient.isUnit_mk_iff, ← hJ]
      exact (O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J.property).2
    exact ⟨⟨x, hx⟩, hu.unit, hu.unit_spec, O.residueUnitsToPic_eq_picClass hJ hu.unit_spec⟩
  · rintro ⟨x, u, hu, rfl⟩
    by_cases hx : (x : 𝓞 K) = 0
    · rw [(residueUnitsToPic_eq_one_iff_of_mem h hu).mpr ⟨1, by simp [hx]⟩]
      exact one_mem _
    have hJ : Ideal.span {(x : 𝓞 K)} ∈ integralIdealsPrimeTo O.conductorModulus := by
      refine O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr
        ⟨Ideal.span_singleton_eq_bot.not.mpr hx, Ideal.Quotient.isUnit_mk_iff.mp ?_⟩
      exact hu ▸ u.isUnit
    rw [MonoidHom.mem_ker, O.residueUnitsToPic_eq_picClass (J := ⟨_, hJ⟩) rfl hu,
      mapPic_ofLE_picClass, picClass_eq_one_iff, coe_integralIdealsPrimeToInclusion]
    exact ⟨_, x.property, rfl⟩

section Relative

variable {I : Ideal A.toRingOfIntegers}

-- Work at a common refinement so both reduction maps are defined.
private abbrev commonModulus (O A : NumberFieldOrder K) (I : Ideal A.toRingOfIntegers) :=
  I ⊓ O.conductor.comap (A.toRingOfIntegers.val : A.toRingOfIntegers →+* 𝓞 K)

private theorem commonModulus_finite (O : NumberFieldOrder K) (hne : I ≠ ⊥) :
    Finite (A.toRingOfIntegers ⧸ commonModulus O A I) := by
  have : Module.Finite ℤ A.toRingOfIntegers :=
    Module.Finite.of_injective A.toRingOfIntegers.val.toLinearMap Subtype.val_injective
  have : Module.Free ℤ A.toRingOfIntegers := Module.free_of_finite_type_torsion_free'
  apply Ideal.finiteQuotientOfFreeOfNeBot
  apply Ideal.inf_ne_bot_of_ne_bot hne
  have : Module.Finite A.toRingOfIntegers (𝓞 K) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Ideal.IsIntegral.under_ne_bot A.toRingOfIntegers O.conductor_ne_bot

private def commonToPic (O A : NumberFieldOrder K) (I : Ideal A.toRingOfIntegers) :
    (A.toRingOfIntegers ⧸ commonModulus O A I)ˣ →* Pic O :=
  O.residueUnitsToPic.comp (Units.map (Ideal.quotientMap O.conductor
    (A.toRingOfIntegers.val : A.toRingOfIntegers →+* 𝓞 K) inf_le_right).toMonoidHom)

private theorem commonToPic_apply
    {v : (A.toRingOfIntegers ⧸ commonModulus O A I)ˣ} {x : A.toRingOfIntegers}
    (hv : v.val = Ideal.Quotient.mk _ x) {u : (𝓞 K ⧸ O.conductor)ˣ}
    (hu : u.val = Ideal.Quotient.mk _ (x : 𝓞 K)) :
    commonToPic O A I v = O.residueUnitsToPic u := by
  rw [commonToPic, MonoidHom.comp_apply]
  exact congrArg O.residueUnitsToPic (Units.ext (by simp [hv, hu]))

private def commonReduction (O A : NumberFieldOrder K) (I : Ideal A.toRingOfIntegers) :
    (A.toRingOfIntegers ⧸ commonModulus O A I)ˣ →* (A.toRingOfIntegers ⧸ I)ˣ :=
  Units.map (Ideal.Quotient.factor inf_le_left).toMonoidHom

private theorem commonReduction_surjective (O : NumberFieldOrder K) (hne : I ≠ ⊥) :
    Function.Surjective (commonReduction O A I) := by
  have := commonModulus_finite O hne
  exact RingHom.surjective_units_map_of_surjective _ (Ideal.Quotient.factor_surjective _)

private theorem ker_commonReduction_le
    (hI : ∀ x ∈ I, (x : 𝓞 K) ∈ O.toRingOfIntegers) :
    (commonReduction O A I).ker ≤ (commonToPic O A I).ker := by
  intro v hv
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective v.val
  have hx1 : x - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_one]
    simpa [commonReduction, ← hx] using congrArg Units.val (MonoidHom.mem_ker.mp hv)
  have hxO : (x : 𝓞 K) ∈ O.toRingOfIntegers := by
    simpa using add_mem (hI _ hx1) (one_mem O.toRingOfIntegers)
  rw [commonToPic, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    ker_residueUnitsToPic]
  exact Subgroup.mem_sup_left (O.mem_orderResidueUnits_iff.mpr ⟨_, hxO, by simp [← hx]⟩)

variable (h : O.toSubalgebra ≤ A.toSubalgebra) (hne : I ≠ ⊥)
  (hI : ∀ x ∈ I, (x : 𝓞 K) ∈ O.toRingOfIntegers)

/-- For a nonzero ideal `I` of `A` contained in `O`, send a unit modulo `I` to
the Picard class of the contraction of a principal ideal generated by a lift prime to
the conductor of `O`. -/
def relativeResidueUnitsToPic : (A.toRingOfIntegers ⧸ I)ˣ →* Pic O :=
  (commonReduction O A I).liftOfSurjective (commonReduction_surjective O hne)
    ⟨commonToPic O A I, ker_commonReduction_le hI⟩

private theorem relativeResidueUnitsToPic_commonReduction
    (v : (A.toRingOfIntegers ⧸ commonModulus O A I)ˣ) :
    relativeResidueUnitsToPic hne hI (commonReduction O A I v) = commonToPic O A I v :=
  MonoidHom.liftOfRightInverse_comp_apply ..

private theorem isUnit_mk_comap_conductor {x : A.toRingOfIntegers}
    {u : (𝓞 K ⧸ O.conductor)ˣ} (hu : u.val = Ideal.Quotient.mk _ (x : 𝓞 K)) :
    IsUnit (Ideal.Quotient.mk (O.conductor.comap
      (A.toRingOfIntegers.val : A.toRingOfIntegers →+* 𝓞 K)) x) := by
  have : Finite (𝓞 K ⧸ O.conductor) := Ideal.finiteQuotientOfFreeOfNeBot _ O.conductor_ne_bot
  apply Ideal.Quotient.isUnit_mk_iff.mpr
  apply Ideal.span_singleton_sup_comap_eq_top isMulTorsion_of_finite _
  exact Ideal.Quotient.isUnit_mk_iff.mp (hu ▸ u.isUnit)

/-- Evaluation on a lift that is a unit modulo the conductor agrees with the absolute
residue-unit map. -/
theorem relativeResidueUnitsToPic_eq_residueUnitsToPic
    {v : (A.toRingOfIntegers ⧸ I)ˣ} {x : A.toRingOfIntegers}
    (hv : v.val = Ideal.Quotient.mk I x) {u : (𝓞 K ⧸ O.conductor)ˣ}
    (hu : u.val = Ideal.Quotient.mk _ (x : 𝓞 K)) :
    relativeResidueUnitsToPic hne hI v = O.residueUnitsToPic u := by
  have hx : IsUnit (Ideal.Quotient.mk (commonModulus O A I) x) := by
    refine Ideal.Quotient.isUnit_mk_iff_forall_isPrime.mpr fun p hp hle => ?_
    rcases hp.inf_le.mp hle with hle | hle
    · exact Ideal.Quotient.isUnit_mk_iff_forall_isPrime.mp (hv ▸ v.isUnit) p hp hle
    · exact Ideal.Quotient.isUnit_mk_iff_forall_isPrime.mp (isUnit_mk_comap_conductor hu) p hp hle
  have he : commonReduction O A I hx.unit = v := Units.ext (by simp [commonReduction, hv])
  rw [← he, relativeResidueUnitsToPic_commonReduction, commonToPic_apply hx.unit_spec hu]

/-- Every residue unit has a representative that is also a unit modulo the conductor,
so the evaluation formula applies to every input. -/
theorem exists_lift_relativeResidueUnitsToPic (v : (A.toRingOfIntegers ⧸ I)ˣ) :
    ∃ (x : A.toRingOfIntegers) (u : (𝓞 K ⧸ O.conductor)ˣ),
      v.val = Ideal.Quotient.mk I x ∧ u.val = Ideal.Quotient.mk _ (x : 𝓞 K) ∧
      relativeResidueUnitsToPic hne hI v = O.residueUnitsToPic u := by
  obtain ⟨w, rfl⟩ := commonReduction_surjective O hne v
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective w.val
  rw [relativeResidueUnitsToPic_commonReduction, commonToPic, MonoidHom.comp_apply]
  exact ⟨x, _, by simp [commonReduction, ← hx], by simp [← hx], rfl⟩

/-- Exactness at the Picard group for any nonzero ideal of the overorder contained in
the smaller order. -/
theorem range_relativeResidueUnitsToPic :
    (relativeResidueUnitsToPic hne hI).range = (Hom.ofLE h).mapPic.ker := by
  ext c
  rw [mem_ker_mapPic_ofLE_iff_exists_residueUnit h]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨x, u, _, hu, he⟩ := exists_lift_relativeResidueUnitsToPic hne hI v
    exact ⟨x, u, hu, he.symm⟩
  · rintro ⟨x, u, hu, rfl⟩
    have := commonModulus_finite O hne
    have hx := isUnit_mk_comap_conductor hu
    obtain ⟨w, hw⟩ := RingHom.surjective_units_map_of_surjective _
      (Ideal.Quotient.factor_surjective (inf_le_right (a := I))) hx.unit
    refine ⟨commonReduction O A I w, ?_⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective w.val
    rw [relativeResidueUnitsToPic_commonReduction]
    apply commonToPic_apply hy.symm
    have he := congrArg Units.val hw
    simp [← hy] at he
    rw [hu, Ideal.Quotient.eq]
    have hxy := Ideal.Quotient.eq.mp he.symm
    exact hxy

include h in
/-- A unit modulo `I` lies in the kernel precisely when **any** representative can be
multiplied into the smaller order by a global unit of `A`. The representative need not
be prime to the conductor. -/
theorem relativeResidueUnitsToPic_eq_one_iff
    {v : (A.toRingOfIntegers ⧸ I)ˣ} {x : A.toRingOfIntegers}
    (hv : v.val = Ideal.Quotient.mk I x) :
    relativeResidueUnitsToPic hne hI v = 1 ↔
      ∃ ε : A.toRingOfIntegersˣ, (↑(x * ε.val) : 𝓞 K) ∈ O.toRingOfIntegers := by
  obtain ⟨y, u, hy, hu, he⟩ := exists_lift_relativeResidueUnitsToPic hne hI v
  have hyx : y - x ∈ I := Ideal.Quotient.eq.mp (hy.symm.trans hv)
  rw [he, residueUnitsToPic_eq_one_iff_of_mem h hu]
  refine exists_congr fun ε => ?_
  have hsub := hI _ (Ideal.mul_mem_right ε.val _ hyx)
  rw [sub_mul, Subalgebra.coe_sub] at hsub
  exact ⟨fun hmem => by simpa using sub_mem hmem hsub,
    fun hmem => by simpa using add_mem hsub hmem⟩

end Relative

section IntegerModulus

variable (A) (c m : ℕ)

/-- The image of `(ℤ/m)ˣ` among the units of `A / mA`. -/
def scalarResidueUnits :
    Subgroup (A.toRingOfIntegers ⧸ Ideal.span {(m : A.toRingOfIntegers)})ˣ :=
  (Units.map (ZMod.castHom ((Ideal.ringChar_quotient_dvd_iff m).mpr
    (Ideal.mem_span_singleton_self _)) _).toMonoidHom).range

/-- The scalar subgroup is the image under the canonical cast from `ZMod m`. -/
theorem scalarResidueUnits_def :
    A.scalarResidueUnits m = (Units.map (ZMod.castHom ((Ideal.ringChar_quotient_dvd_iff m).mpr
      (Ideal.mem_span_singleton_self _)) _).toMonoidHom).range :=
  (rfl)

variable {A m}

/-- Scalar residue units are precisely the units represented by rational integers. -/
theorem mem_scalarResidueUnits_iff
    {u : (A.toRingOfIntegers ⧸ Ideal.span {(m : A.toRingOfIntegers)})ˣ} :
    u ∈ A.scalarResidueUnits m ↔ ∃ a : ℤ, u.val = a := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective w.val
    exact ⟨a, by rw [Units.coe_map, ← ha, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      map_intCast]⟩
  · rintro ⟨a, ha⟩
    have hcop : IsCoprime (a : A.toRingOfIntegers) (m : A.toRingOfIntegers) := by
      rw [← Ideal.sup_eq_top_iff_isCoprime, ← Ideal.Quotient.isUnit_mk_iff, map_intCast, ← ha]
      exact u.isUnit
    have hw : IsUnit (a : ZMod m) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm,
        ← RingOfIntegers.isCoprime_intCast (K := K)]
      simpa using hcop.map (A.toRingOfIntegers.val : A.toRingOfIntegers →+* 𝓞 K)
    refine ⟨hw.unit, Units.ext ?_⟩
    rw [Units.coe_map, hw.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      map_intCast, ha]

/-- The subgroup of residue units generated by scalar units and reductions of global units. -/
def scalarAndGlobalUnits (A : NumberFieldOrder K) (m : ℕ) :
    Subgroup (A.toRingOfIntegers ⧸ Ideal.span {(m : A.toRingOfIntegers)})ˣ :=
  A.scalarResidueUnits m ⊔
    (Units.map (Ideal.Quotient.mk (Ideal.span {(m : A.toRingOfIntegers)})).toMonoidHom).range

/-- The two factors in the subgroup of scalar and global units. -/
theorem scalarAndGlobalUnits_eq_sup (A : NumberFieldOrder K) (m : ℕ) :
    A.scalarAndGlobalUnits m = A.scalarResidueUnits m ⊔
      (Units.map (Ideal.Quotient.mk (Ideal.span {(m : A.toRingOfIntegers)})).toMonoidHom).range :=
  (rfl)

/-- The quotient by scalar and global units is a group. We supply normality explicitly
because instance search does not recognize commutativity through the nested quotient
and unit group instances. -/
instance normal_scalarAndGlobalUnits (A : NumberFieldOrder K) (m : ℕ) :
    (A.scalarAndGlobalUnits m).Normal := by
  have : IsMulCommutative (A.toRingOfIntegers ⧸ Ideal.span {(m : A.toRingOfIntegers)})ˣ :=
    ⟨⟨fun a b => mul_comm a b⟩⟩
  exact Subgroup.normal_of_isMulCommutative _

/-- A residue unit is a product of a scalar and a global unit exactly when a global unit
can make it scalar. -/
theorem mem_scalarAndGlobalUnits_iff
    {u : (A.toRingOfIntegers ⧸ Ideal.span {(m : A.toRingOfIntegers)})ˣ} :
    u ∈ A.scalarAndGlobalUnits m ↔ ∃ ε : A.toRingOfIntegersˣ,
      u * Units.map (Ideal.Quotient.mk (Ideal.span {(m : A.toRingOfIntegers)})).toMonoidHom ε ∈
        A.scalarResidueUnits m := by
  rw [scalarAndGlobalUnits_eq_sup, Subgroup.mem_sup (x := u)]
  constructor
  · rintro ⟨w, hw, _, ⟨ε, rfl⟩, rfl⟩
    exact ⟨ε⁻¹, by rw [map_inv, mul_inv_cancel_right]; exact hw⟩
  · rintro ⟨ε, hε⟩
    exact ⟨_, hε, _, ⟨ε⁻¹, rfl⟩, by rw [map_inv, mul_inv_cancel_right]⟩

variable {c} [NeZero c] [NeZero m]

/-- Inside `O_c`, the order `O_{cm}` is the preimage of the scalar residues modulo `m O_c`. -/
theorem mem_toRingOfIntegers_intAddMulOrder_mul_iff
    {x : (intAddMulOrder K c).toRingOfIntegers} :
    (x : 𝓞 K) ∈ (intAddMulOrder K (c * m)).toRingOfIntegers ↔
      ∃ a : ℤ, Ideal.Quotient.mk (Ideal.span {(m : (intAddMulOrder K c).toRingOfIntegers)}) x =
        a := by
  rw [mem_toRingOfIntegers_intAddMulOrder]
  simp only [← map_intCast (Ideal.Quotient.mk
    (Ideal.span {(m : (intAddMulOrder K c).toRingOfIntegers)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, y, hy⟩
    let z : (intAddMulOrder K c).toRingOfIntegers :=
      ⟨c * y, mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, y, by simp⟩⟩
    refine ⟨a, z, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_sub, SubringClass.coe_intCast, Subalgebra.coe_mul,
      SubringClass.coe_natCast, z, hy, Nat.cast_mul]
    ring
  · rintro ⟨a, y, hy⟩
    obtain ⟨b, z, hz⟩ := mem_toRingOfIntegers_intAddMulOrder.mp y.property
    refine ⟨a + m * b, z, ?_⟩
    rw [eq_add_of_sub_eq hy, Subalgebra.coe_add, Subalgebra.coe_mul, SubringClass.coe_natCast,
      SubringClass.coe_intCast, hz]
    push_cast
    ring

variable (K c m)

/-- The ideal `m O_c` of `O_c` is contained in `O_{cm}`. -/
theorem span_natCast_le_intAddMulOrder_mul :
    ∀ x ∈ Ideal.span {(m : (intAddMulOrder K c).toRingOfIntegers)},
      (x : 𝓞 K) ∈ (intAddMulOrder K (c * m)).toRingOfIntegers := by
  intro x hx
  exact mem_toRingOfIntegers_intAddMulOrder_mul_iff.mpr
    ⟨0, by rw [Int.cast_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hx⟩

/-- For `O_{cm} ⊆ O_c`, the kernel on residue units is generated by the scalar units
and the reductions of global units of `O_c`. -/
theorem ker_relativeResidueUnitsToPic_intAddMulOrder :
    (relativeResidueUnitsToPic
      (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m)))
      (span_natCast_le_intAddMulOrder_mul K c m)).ker =
      (intAddMulOrder K c).scalarAndGlobalUnits m := by
  ext u
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.val
  have h := intAddMulOrder_le_intAddMulOrder_of_dvd K (dvd_mul_right c m)
  rw [MonoidHom.mem_ker, relativeResidueUnitsToPic_eq_one_iff h _ _ hx.symm,
    mem_scalarAndGlobalUnits_iff]
  refine exists_congr fun ε => ?_
  rw [mem_toRingOfIntegers_intAddMulOrder_mul_iff, mem_scalarResidueUnits_iff]
  simp only [map_mul, hx, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

/-- **The relative ring class group as a residue-unit quotient.** For any positive
`c` and `m`, the kernel of extension from `O_{cm}` to `O_c` is the unit group of
`O_c / m O_c` modulo scalar units and the image of `O_cˣ`. This includes both new
and repeated conductor primes and allows extra roots of unity. -/
def residueUnitsQuotientEquivKerMapPic :
    _ ⧸ (intAddMulOrder K c).scalarAndGlobalUnits m ≃*
      (Hom.ofLE (intAddMulOrder_le_intAddMulOrder_of_dvd K (dvd_mul_right c m))).mapPic.ker :=
  (QuotientGroup.quotientMulEquivOfEq
    (ker_relativeResidueUnitsToPic_intAddMulOrder K c m).symm).trans
    ((QuotientGroup.quotientKerEquivRange _).trans
      (MulEquiv.subgroupCongr (range_relativeResidueUnitsToPic ..)))

/-- The quotient isomorphism takes a residue unit to its relative Picard class. -/
@[simp]
theorem coe_residueUnitsQuotientEquivKerMapPic_mk
    (u : ((intAddMulOrder K c).toRingOfIntegers ⧸
      Ideal.span {(m : (intAddMulOrder K c).toRingOfIntegers)})ˣ) :
    (residueUnitsQuotientEquivKerMapPic K c m (QuotientGroup.mk u) :
      Pic (intAddMulOrder K (c * m))) =
    relativeResidueUnitsToPic
      (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m)))
      (span_natCast_le_intAddMulOrder_mul K c m) u := by
  simp only [residueUnitsQuotientEquivKerMapPic, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, MulEquiv.subgroupCongr_apply,
    TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk]

end IntegerModulus

end TauCeti.GlobalNumberFields.NumberFieldOrder
