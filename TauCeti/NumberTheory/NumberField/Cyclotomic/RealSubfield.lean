/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Subfield
public import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.Data.ZMod.DyadicOrder
import TauCeti.Data.ZMod.Units
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Real cyclotomic subfields and short signed Frobenius orbits

Inside a cyclotomic field of level `N`, the real subfield of level `m ∣ N` is fixed by the
units reducing to `±1` modulo `m`. At a dyadic level `m`, the corresponding quotient of units
is a `2`-group. Thus if an intermediate field contains the real subfield of level
`2 ^ (n + k + 2)`, a signed Frobenius whose order on the intermediate field is not divisible by
`2 ^ (k + 1)` forces the prime to be `±1` modulo `2 ^ (n + 2)`. When `4 ∣ m`,
adjoining a primitive fourth root of unity to the real subfield recovers `ℚ(μ_m)`.

The construction uses Mathlib's `IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply`
and the description of the maximal real subfield by `ζ ↦ ζ⁻¹` in
`TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one`.
For the cyclotomic restriction description see Washington, *Introduction to Cyclotomic Fields*,
Chapter 3.
-/

public section

open IntermediateField NumberField _root_.IsCyclotomicExtension.Rat

namespace TauCeti.IsCyclotomicExtension.Rat

variable {N m : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [_root_.IsCyclotomicExtension {N} ℚ L]

/-- The real subfield of level `m ∣ N` inside the `N`-th cyclotomic field. Its fixing group is the
preimage of `{±1}` under reduction of cyclotomic exponents from `N` to `m`. -/
noncomputable def realCyclotomicSubfield (h : m ∣ N) : IntermediateField ℚ L :=
  fixedField ((Subgroup.zpowers (-1 : (ZMod m)ˣ)).comap
    ((ZMod.unitsMap h).comp (galEquivZMod N L).toMonoidHom))

/-- The fixing subgroup of the real subfield at level `m` is the preimage of `{±1}` under
reduction of cyclotomic exponents from `N` to `m`. -/
theorem fixingSubgroup_realCyclotomicSubfield (h : m ∣ N) :
    (realCyclotomicSubfield (L := L) h).fixingSubgroup =
      (Subgroup.zpowers (-1 : (ZMod m)ˣ)).comap
        ((ZMod.unitsMap h).comp (galEquivZMod N L).toMonoidHom) := by
  have := _root_.IsCyclotomicExtension.isGalois {N} ℚ L
  rw [realCyclotomicSubfield, fixingSubgroup_fixedField]

/-- An automorphism fixes the real subfield at level `m` exactly when its exponent reduces to a
sign modulo `m`. -/
theorem mem_fixingSubgroup_realCyclotomicSubfield_iff (h : m ∣ N) (σ : Gal(L/ℚ)) :
    σ ∈ (realCyclotomicSubfield h).fixingSubgroup ↔
      ZMod.unitsMap h (galEquivZMod N L σ) = 1 ∨
        ZMod.unitsMap h (galEquivZMod N L σ) = -1 := by
  rw [fixingSubgroup_realCyclotomicSubfield]
  simp

/-- The pointwise form of `mem_fixingSubgroup_realCyclotomicSubfield_iff`. This is the simp
normal form, since `IntermediateField.mem_fixingSubgroup_iff` is a simp lemma. -/
@[simp]
theorem forall_eq_self_on_realCyclotomicSubfield_iff (h : m ∣ N) (σ : Gal(L/ℚ)) :
    (∀ x ∈ realCyclotomicSubfield h, σ x = x) ↔
      ZMod.unitsMap h (galEquivZMod N L σ) = 1 ∨
        ZMod.unitsMap h (galEquivZMod N L σ) = -1 := by
  rw [← IntermediateField.mem_fixingSubgroup_iff, mem_fixingSubgroup_realCyclotomicSubfield_iff]

/-- An element lies in the real subfield at level `m` exactly when it is fixed by every
automorphism whose exponent reduces to a sign modulo `m`. -/
theorem mem_realCyclotomicSubfield_iff (h : m ∣ N) (x : L) :
    x ∈ realCyclotomicSubfield h ↔ ∀ σ : Gal(L/ℚ),
      (ZMod.unitsMap h (galEquivZMod N L σ) = 1 ∨
        ZMod.unitsMap h (galEquivZMod N L σ) = -1) → σ x = x := by
  rw [realCyclotomicSubfield, IntermediateField.mem_fixedField_iff]
  simp

/-- Containment of the real subfield at level `m` can be checked on the fixing subgroup of the
larger field. -/
theorem realCyclotomicSubfield_le_iff (h : m ∣ N) (E : IntermediateField ℚ L) :
    realCyclotomicSubfield h ≤ E ↔ ∀ σ ∈ E.fixingSubgroup,
      ZMod.unitsMap h (galEquivZMod N L σ) = 1 ∨
        ZMod.unitsMap h (galEquivZMod N L σ) = -1 := by
  have := _root_.IsCyclotomicExtension.isGalois {N} ℚ L
  rw [← IsGalois.fixedField_fixingSubgroup (realCyclotomicSubfield h),
    IsGalois.fixedField_le_iff_fixingSubgroup_le]
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_fixingSubgroup_realCyclotomicSubfield_iff]

/-- The real subfield of level `m` is the image of the maximal real subfield of an embedded
`m`-th cyclotomic field. -/
theorem realCyclotomicSubfield_eq_map_maximalRealSubfield (h : m ∣ N)
    (F : IntermediateField ℚ L) [_root_.IsCyclotomicExtension {m} ℚ F] :
    realCyclotomicSubfield h = ((maximalRealSubfield F).toIntermediateField
      (K := ℚ) fun x ↦ SubfieldClass.ratCast_mem _ x).map (IsScalarTower.toAlgHom ℚ F L) := by
  have := _root_.IsCyclotomicExtension.isGalois {N} ℚ L
  have := _root_.IsCyclotomicExtension.isGalois {m} ℚ F
  have : NeZero m := ⟨fun hm ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (hm ▸ h))⟩
  let H := Subgroup.zpowers ((galEquivZMod m F).symm (-1))
  have hH (σ : Gal(L/ℚ)) : σ.restrictNormal F ∈ H ↔
      ZMod.unitsMap h (galEquivZMod N L σ) = 1 ∨
        ZMod.unitsMap h (galEquivZMod N L σ) = -1 := by
    have hsq : ((galEquivZMod m F).symm (-1)) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    rw [Subgroup.mem_zpowers_iff_of_sq_eq_one hsq,
      ← galEquivZMod_restrictNormal_apply N L F h]
    simp only [← (galEquivZMod m F).apply_eq_iff_eq, map_one, MulEquiv.apply_symm_apply]
  have hreal : (maximalRealSubfield F).toIntermediateField
      (K := ℚ) (fun x ↦ SubfieldClass.ratCast_mem _ x) = fixedField H := by
    apply IntermediateField.toSubfield_injective
    simpa only [Subfield.toIntermediateField_toSubfield] using
      (toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one m F).symm
  rw [hreal, ← IsGalois.fixedField_fixingSubgroup (realCyclotomicSubfield h),
    fixingSubgroup_realCyclotomicSubfield, IsGalois.fixedField_eq_iff_fixingSubgroup_eq,
    IntermediateField.map_fixingSubgroup, fixingSubgroup_fixedField]
  exact Subgroup.ext fun σ ↦ by
    simpa only [Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Subgroup.mem_zpowers_neg_one_iff,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] using hH σ

/-- The real cyclotomic subfield at level `m` is generated by `ζ + ζ⁻¹` for any primitive
`m`-th root `ζ` in the ambient field. -/
theorem realCyclotomicSubfield_eq_adjoin_add_inv (h : m ∣ N) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) : realCyclotomicSubfield h = ℚ⟮ζ + ζ⁻¹⟯ := by
  have : NeZero m := NeZero.of_dvd h
  let F := ℚ⟮ζ⟯
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let z : F := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have hz : IsPrimitiveRoot z m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  rw [realCyclotomicSubfield_eq_map_maximalRealSubfield h F,
    ← hz.toSubfield_adjoin_add_inv_eq_maximalRealSubfield (k := ℚ)]
  have heq : (ℚ⟮z + z⁻¹⟯.toSubfield.toIntermediateField
      (fun x : ℚ ↦ SubfieldClass.ratCast_mem _ x)) = ℚ⟮z + z⁻¹⟯ :=
    IntermediateField.toSubfield_injective (Subfield.toIntermediateField_toSubfield _ _)
  rw [heq, IntermediateField.adjoin_map, Set.image_singleton, map_add, map_inv₀]
  simp only [IsScalarTower.coe_toAlgHom', IntermediateField.algebraMap_apply, z]

/-- The real subfield of level `m` lies in every `m`-th cyclotomic subfield. -/
theorem realCyclotomicSubfield_le (h : m ∣ N) (F : IntermediateField ℚ L)
    [_root_.IsCyclotomicExtension {m} ℚ F] : realCyclotomicSubfield h ≤ F := by
  rw [realCyclotomicSubfield_eq_map_maximalRealSubfield h F]
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Adjoining a primitive fourth root to the real subfield of a cyclotomic layer whose level
is divisible by four recovers the full layer. -/
theorem realCyclotomicSubfield_sup_adjoin_eq_adjoin {ι ζ : L} (h : m ∣ N) (hm : 4 ∣ m)
    (hι : IsPrimitiveRoot ι 4) (hζ : IsPrimitiveRoot ζ m) :
    realCyclotomicSubfield h ⊔ ℚ⟮ι⟯ = ℚ⟮ζ⟯ := by
  have : NeZero m := NeZero.of_dvd h
  have := _root_.IsCyclotomicExtension.isGalois {N} ℚ L
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hi : ι ^ m = 1 := (hι.pow_eq_one_iff_dvd m).mpr hm
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hi
  have hmem : ι ∈ ℚ⟮ζ⟯ := hk ▸ pow_mem (mem_adjoin_simple_self ℚ ζ) k
  refine le_antisymm (sup_le (realCyclotomicSubfield_le h _) (adjoin_simple_le_iff.mpr hmem)) ?_
  rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮ζ⟯, IsGalois.fixedField_le_iff_fixingSubgroup_le]
  intro σ hσ
  rw [fixingSubgroup_sup, Subgroup.mem_inf] at hσ
  have hιfix := (mem_fixingSubgroup_iff _ _).mp hσ.2 ι (mem_adjoin_simple_self ℚ ι)
  let u := ZMod.unitsMap h (galEquivZMod N L σ)
  have he : u = 1 ∨ u = -1 := (mem_fixingSubgroup_realCyclotomicSubfield_iff h σ).mp hσ.1
  have hu₄ : ZMod.unitsMap hm u = 1 := by
    dsimp only [u]
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp,
      ← hι.autToPow_eq_unitsMap_galEquivZMod (hm.trans h) σ, hι.autToPow_eq_one_iff]
    exact hιfix
  -- Of the two signs fixing the real field, only `1` also fixes the fourth root.
  have hu : u = 1 := he.resolve_right fun hu => by
    rw [hu, ZMod.unitsMap_neg, map_one] at hu₄
    exact (by decide : (-1 : (ZMod 4)ˣ) ≠ 1) hu₄
  rw [fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def,
    ← hζ.autToPow_eq_one_iff, hζ.autToPow_eq_unitsMap_galEquivZMod h]
  exact hu

/-- If `E` contains the real subfield of level `m`, then raising the reduction of `a` modulo `m`
to the order of the Artin image of `a` on `E` gives a sign. -/
theorem unitsMap_pow_orderOf_cyclotomicArtin_mem_zpowers_neg_one (h : m ∣ N)
    (E : IntermediateField ℚ L) (hE : realCyclotomicSubfield h ≤ E) (a : (ZMod N)ˣ) :
    ZMod.unitsMap h a ^ orderOf (E.cyclotomicArtin N a) ∈
      Subgroup.zpowers (-1 : (ZMod m)ˣ) := by
  have hker : a ^ orderOf (E.cyclotomicArtin N a) ∈ (E.cyclotomicArtin N).ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  rw [ker_cyclotomicArtin, Subgroup.mem_comap] at hker
  simpa only [Subgroup.mem_zpowers_neg_one_iff, map_pow, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply] using (realCyclotomicSubfield_le_iff h E).mp hE _ hker

/-- If `E` contains the real subfield of level `2 ^ (n + k + 2)` and the order of the Artin image
of `a` on `E` is not divisible by `2 ^ (k + 1)`, then `a` is a sign modulo `2 ^ (n + 2)`. -/
theorem unitsMap_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_cyclotomicArtin {n k : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N) (E : IntermediateField ℚ L) (hE : realCyclotomicSubfield h ≤ E)
    {a : (ZMod N)ˣ} (hord : ¬ 2 ^ (k + 1) ∣ orderOf (E.cyclotomicArtin N a)) :
    ZMod.unitsMap ((pow_dvd_pow 2 (by omega : n + 2 ≤ n + k + 2)).trans h) a = 1 ∨
      ZMod.unitsMap ((pow_dvd_pow 2 (by omega : n + 2 ≤ n + k + 2)).trans h) a = -1 := by
  have hsign :=
    (ZMod.unitsMap_eq_one_or_neg_one_iff_exists_not_two_pow_dvd_and_pow_mem_zpowers_neg_one
      (ZMod.unitsMap h a)).mpr
        ⟨_, hord, unitsMap_pow_orderOf_cyclotomicArtin_mem_zpowers_neg_one h E hE a⟩
  rwa [← MonoidHom.comp_apply, ZMod.unitsMap_comp] at hsign

/-- If the order of the Artin image of `-p` on `E` is not divisible by `2 ^ (k + 1)` (for
instance, it is odd, or less than `2 ^ (k + 1)`) and `E` contains the real subfield of level
`2 ^ (n + k + 2)`, then `p ≡ ±1` modulo `2 ^ (n + 2)`. For a prime `p` coprime to `N`, this Artin
image is complex conjugation times arithmetic Frobenius. -/
theorem natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_cyclotomicArtin {n k p : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N) (hp : p.Coprime N) (E : IntermediateField ℚ L)
    (hE : realCyclotomicSubfield h ≤ E)
    (hord : ¬ 2 ^ (k + 1) ∣ orderOf (E.cyclotomicArtin N (-ZMod.unitOfCoprime p hp))) :
    (p : ZMod (2 ^ (n + 2))) = 1 ∨ (p : ZMod (2 ^ (n + 2))) = -1 := by
  have hs := unitsMap_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_cyclotomicArtin h E hE hord
  rw [ZMod.unitsMap_neg, ZMod.unitsMap_unitOfCoprime, Units.ext_iff, Units.ext_iff] at hs
  simpa only [Units.val_neg, ZMod.coe_unitOfCoprime, Units.val_one, neg_eq_iff_eq_neg, neg_neg,
    or_comm] using hs

end TauCeti.IsCyclotomicExtension.Rat
