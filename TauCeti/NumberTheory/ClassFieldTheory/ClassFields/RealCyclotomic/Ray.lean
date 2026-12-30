/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Real.Subfield
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RootsOfUnity
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Tower

/-!
# Rational ray fields without the real place

Let `N ≠ 0` and let `ζ` be a primitive `N`-th root of unity. By
`IsPrimitiveRoot.rayClassField_ratModulus_eq_adjoin` in `KroneckerWeber`, the ray class field
of `(N)·∞` is `ℚ⟮ζ⟯`. Restriction to the ray class field of `(d)` for `d ∣ N` reduces the
cyclotomic exponent modulo `d` and takes its class modulo signs.

* `IsPrimitiveRoot.rayClassField_spanNat_rat_eq_adjoin_add_inv` identifies the ray class field
  of `(N)` with `ℚ⟮ζ + ζ⁻¹⟯`.
* `rayClassArtinEquiv_spanNat_rat_apply_add_inv_of_pow_eq_one` gives the action for any
  `ξ ^ N = 1`. A ray class represented by a unit `a` modulo `N` up to sign sends `ξ + ξ⁻¹` to
  `ξ ^ a + (ξ ^ a)⁻¹`.
-/

public section

open NumberField IntermediateField TauCeti.GlobalNumberFields IsCyclotomicExtension.Rat

namespace TauCeti.ClassFieldTheory

open TauCeti.IsCyclotomicExtension.Rat

variable {N : ℕ} [NeZero N] {ζ : SeparableClosure ℚ}

private theorem mem_rayClassField_ratModulus (hζ : ζ ^ N = 1) :
    ζ ∈ rayClassField (ratModulus N (NeZero.ne N)) :=
  mem_rayClassField_of_pow_eq_one (ratModulus_finitePart N _).le (fun w ↦ by
    rw [ratModulus_infinitePart, Finset.mem_singleton]
    exact Subtype.ext (Subsingleton.elim _ _)) hζ

/-- For `d ∣ N`, restriction from `(N)·∞` to `(d)` reduces the cyclotomic exponent modulo `d`
and takes its class modulo signs. -/
theorem ratSpanNatEquivZMod_restrictNormalHom {d : ℕ} [NeZero d] (h : d ∣ N)
    (σ : Gal(rayClassField (ratModulus N (NeZero.ne N))/ℚ)) :
    ratSpanNatEquivZMod d ((rayClassArtinEquiv (Modulus.spanNat ℚ d)).symm
      ((inclusion (rayClassField_mono (spanNat_dvd_ratModulus_iff.mpr h))).restrictNormalHom σ)) =
        ↑(ZMod.unitsMap h (galEquivZMod N _ σ)) := by
  obtain ⟨c, rfl⟩ := (rayClassArtinEquiv _).surjective σ
  rw [restrictNormalHom_inclusion_rayClassArtinEquiv (spanNat_dvd_ratModulus_iff.mpr h),
    MulEquiv.symm_apply_apply, ratSpanNatEquivZMod_classMap]
  rw [rayClassArtinEquiv_apply, rayClassArtinMap_ratModulus N _, galEquivZMod_ratModulusEquivGal]

/-- For `d ∣ N`, the image of the ray class field of `(d)` in that of `(N)·∞` is the real
cyclotomic subfield of level `d`. -/
theorem fieldRange_inclusion_rayClassField_spanNat_rat {d : ℕ} [NeZero d] (h : d ∣ N) :
    (inclusion (rayClassField_mono
      ((spanNat_dvd_ratModulus_iff (hn := NeZero.ne N)).mpr h))).fieldRange =
      realCyclotomicSubfield (L := rayClassField (ratModulus N (NeZero.ne N))) h := by
  apply InfiniteGalois.fixingSubgroup_injective
  rw [← AlgHom.ker_restrictNormalHom, fixingSubgroup_realCyclotomicSubfield]
  ext σ
  simpa only [MonoidHom.mem_ker, Subgroup.mem_comap, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff] using
    (congrArg (· = 1) (ratSpanNatEquivZMod_restrictNormalHom h σ)).to_iff

/-- For a primitive `N`-th root `ζ` with `N ≠ 0`, the ray class field of `(N)` is generated
over `ℚ` by `ζ + ζ⁻¹`. -/
theorem _root_.IsPrimitiveRoot.rayClassField_spanNat_rat_eq_adjoin_add_inv
    (hζ : IsPrimitiveRoot ζ N) :
    rayClassField (Modulus.spanNat ℚ N) = ℚ⟮ζ + ζ⁻¹⟯ := by
  let E := rayClassField (ratModulus N (NeZero.ne N))
  let z : E := ⟨ζ, mem_rayClassField_ratModulus hζ.pow_eq_one⟩
  have hz : IsPrimitiveRoot z N := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  -- Map both fields back into the separable closure.
  have h := congrArg (fun S : IntermediateField ℚ E ↦ S.map E.val)
    (fieldRange_inclusion_rayClassField_spanNat_rat (dvd_refl N))
  rw [AlgHom.map_fieldRange, AlgHom.fieldRange_of_normal (E.val.comp _),
    realCyclotomicSubfield_eq_adjoin_add_inv _ hz] at h
  simpa only [adjoin_map, Set.image_singleton, IntermediateField.coe_val,
    IntermediateField.coe_add, IntermediateField.coe_inv, z] using h

/-- The sum of an `N`-th root of unity and its inverse lies in the unsigned ray field. -/
theorem add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one (hζ : ζ ^ N = 1) :
    ζ + ζ⁻¹ ∈ rayClassField (Modulus.spanNat ℚ N) := by
  have hd := orderOf_dvd_of_pow_eq_one hζ
  have : NeZero (orderOf ζ) := NeZero.of_dvd hd
  apply rayClassField_mono (Modulus.spanNat_dvd_spanNat_iff.mpr hd)
  rw [(IsPrimitiveRoot.orderOf ζ).rayClassField_spanNat_rat_eq_adjoin_add_inv]
  exact mem_adjoin_simple_self _ _

/-- For `ζ ^ N = 1`, the Artin symbol sends `ζ + ζ⁻¹` to `ζ ^ a + (ζ ^ a)⁻¹` for any
representative `a` of the ray class modulo signs. -/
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
    rw [← MulEquiv.symm_apply_eq]
    apply (ratSpanNatEquivZMod N).injective
    rw [ratSpanNatEquivZMod_restrictNormalHom (dvd_refl N), ZMod.unitsMap_self,
      MonoidHom.id_apply, hu, hs]
  let z : E := ⟨ζ, mem_rayClassField_ratModulus hζ⟩
  have hz : z ^ N = 1 := by
    rw [← OneMemClass.coe_eq_one]
    simpa only [IntermediateField.coe_pow, z] using hζ
  let x : rayClassField (Modulus.spanNat ℚ N) :=
    ⟨_, add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one hζ⟩
  have hi : i x = z + z⁻¹ := by
    apply Subtype.ext
    simp only [i, x, z, coe_inclusion, IntermediateField.coe_add, IntermediateField.coe_inv]
  have h := i.restrictNormalHom_commutes σ x
  rw [hc, hi, map_add, map_inv₀] at h
  rw [galEquivZMod_apply_of_pow_eq N E σ hz, hs] at h
  simpa only [i, IntermediateField.coe_inclusion, IntermediateField.coe_add,
    IntermediateField.coe_inv, IntermediateField.coe_pow, z] using congrArg Subtype.val h

end TauCeti.ClassFieldTheory
