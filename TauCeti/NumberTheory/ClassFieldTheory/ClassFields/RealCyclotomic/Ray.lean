/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Tower
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Real.Subfield
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Rational ray fields without the real place

For `N ≠ 0` and a primitive `N`-th root `ζ`, the ray fields of `(N)∞` and `(N)` are
`ℚ⟮ζ⟯` and `ℚ⟮ζ + ζ⁻¹⟯`. For `ξ ^ N = 1` the Artin symbol sends `ξ + ξ⁻¹` to
`ξ ^ a + (ξ ^ a)⁻¹`, where the ray class determines `a` modulo `N` up to sign.
-/

public section

open NumberField IntermediateField TauCeti.GlobalNumberFields IsCyclotomicExtension.Rat

namespace TauCeti.ClassFieldTheory

open TauCeti.IsCyclotomicExtension.Rat

variable {N : ℕ} [NeZero N] {ζ : SeparableClosure ℚ}

/-- Restriction to a divisor reduces the cyclotomic exponent and forgets its sign. -/
theorem ratSpanNatEquivZMod_restrictNormalHom {d : ℕ} [NeZero d] (h : d ∣ N)
    (σ : Gal(rayClassField (ratModulus N (NeZero.ne N))/ℚ)) :
    ratSpanNatEquivZMod d ((rayClassArtinEquiv (Modulus.spanNat ℚ d)).symm
      ((inclusion (rayClassField_mono (spanNat_dvd_ratModulus_iff.mpr h))).restrictNormalHom σ)) =
        ↑(ZMod.unitsMap h (galEquivZMod N _ σ)) := by
  obtain ⟨c, rfl⟩ := (rayClassArtinEquiv _).surjective σ
  rw [restrictNormalHom_inclusion_rayClassArtinEquiv (spanNat_dvd_ratModulus_iff.mpr h),
    MulEquiv.symm_apply_apply,
    ratSpanNatEquivZMod_classMap, rayClassArtinEquiv_apply, rayClassArtinMap_ratModulus N _,
    galEquivZMod_ratModulusEquivGal]

/-- The unsigned ray field embeds as the real subfield at the divisor level. -/
theorem fieldRange_inclusion_rayClassField_spanNat_rat {d : ℕ} [NeZero d] (h : d ∣ N) :
    (inclusion (rayClassField_mono
      (spanNat_dvd_ratModulus_iff (hn := NeZero.ne N) |>.mpr h))).fieldRange =
      realCyclotomicSubfield (L := rayClassField (ratModulus N (NeZero.ne N))) h := by
  apply InfiniteGalois.fixingSubgroup_injective
  rw [← AlgHom.ker_restrictNormalHom, fixingSubgroup_realCyclotomicSubfield]
  ext σ
  simpa only [MonoidHom.mem_ker, Subgroup.mem_comap, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff] using
    (congrArg (· = 1) (ratSpanNatEquivZMod_restrictNormalHom h σ)).to_iff

/-- Omitting the real place gives the maximal real cyclotomic field. -/
theorem _root_.IsPrimitiveRoot.rayClassField_spanNat_rat_eq_adjoin_add_inv
    (hζ : IsPrimitiveRoot ζ N) :
    rayClassField (Modulus.spanNat ℚ N) = ℚ⟮ζ + ζ⁻¹⟯ := by
  let E := rayClassField (ratModulus N (NeZero.ne N))
  let z : E := ⟨ζ, mem_rayClassField_ratModulus_of_pow_eq_one hζ.pow_eq_one⟩
  have hz : IsPrimitiveRoot z N := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have h := congrArg (fun S : IntermediateField ℚ E ↦ S.map E.val)
    (fieldRange_inclusion_rayClassField_spanNat_rat (dvd_refl N))
  rwa [AlgHom.map_fieldRange, AlgHom.fieldRange_of_normal (E.val.comp _),
    realCyclotomicSubfield_eq_adjoin_add_inv _ hz, adjoin_map, Set.image_singleton, map_add,
    map_inv₀, IntermediateField.coe_val] at h

/-- The sum of an `N`-th root of unity and its inverse lies in the unsigned ray field. -/
theorem add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one (hζ : ζ ^ N = 1) :
    ζ + ζ⁻¹ ∈ rayClassField (Modulus.spanNat ℚ N) := by
  have hd := orderOf_dvd_of_pow_eq_one hζ
  have : NeZero (orderOf ζ) := NeZero.of_dvd hd
  apply rayClassField_mono (Modulus.spanNat_dvd_spanNat_iff.mpr hd)
  rw [(IsPrimitiveRoot.orderOf ζ).rayClassField_spanNat_rat_eq_adjoin_add_inv]
  exact mem_adjoin_simple_self _ _

/-- The Artin symbol sends `ζ + ζ⁻¹` to `ζ ^ a + (ζ ^ a)⁻¹` for either representative
`a` of the ray class modulo signs. -/
theorem rayClassArtinEquiv_spanNat_rat_apply_add_inv_of_pow_eq_one (hζ : ζ ^ N = 1)
    (c : RayClassGroup (Modulus.spanNat ℚ N)) {u : (ZMod N)ˣ}
    (hu : ratSpanNatEquivZMod N c = ↑u) :
    (rayClassArtinEquiv _ c ⟨_, add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one hζ⟩).val =
      ζ ^ u.val.val + (ζ ^ u.val.val)⁻¹ := by
  let E := rayClassField (ratModulus N (NeZero.ne N))
  let i := inclusion (rayClassField_mono (spanNat_dvd_ratModulus (n := N) (hn := NeZero.ne N)))
  let σ := (galEquivZMod N E).symm u
  have hs : galEquivZMod N E σ = u := MulEquiv.apply_symm_apply _ _
  have hc : i.restrictNormalHom σ = rayClassArtinEquiv _ c := by
    apply (rayClassArtinEquiv _).symm.injective
    apply (ratSpanNatEquivZMod N).injective
    rw [ratSpanNatEquivZMod_restrictNormalHom (dvd_refl N), ZMod.unitsMap_self,
      MonoidHom.id_apply, MulEquiv.symm_apply_apply, hu, hs]
  let z : E := ⟨ζ, mem_rayClassField_ratModulus_of_pow_eq_one hζ⟩
  have hz : z ^ N = 1 := by
    apply Subtype.ext
    simpa only [IntermediateField.coe_pow, IntermediateField.coe_one, z] using hζ
  let x : rayClassField (Modulus.spanNat ℚ N) :=
    ⟨_, add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one hζ⟩
  have hi : i x = z + z⁻¹ := by
    ext
    simp [i, x, z]
  have h := i.restrictNormalHom_commutes σ x
  rw [hc, hi, map_add, map_inv₀, galEquivZMod_apply_of_pow_eq N E σ hz, hs] at h
  simpa only [i, IntermediateField.coe_inclusion, IntermediateField.coe_add,
    IntermediateField.coe_inv, IntermediateField.coe_pow, z] using congrArg Subtype.val h

end TauCeti.ClassFieldTheory
