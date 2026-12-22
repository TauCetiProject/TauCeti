/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# The kernel of a transition map between ray class groups

Let `𝔪 ∣ 𝔫` be moduli of a number field `K`. The ray class exact sequences of `𝔫` and `𝔪`
(`TauCeti.NumberTheory.NumberField.Global.RayClass.Exact`) compare to give the kernel of the
transition map `classMap : Cl_𝔫 → Cl_𝔪`: it consists of the classes `residueSignRayClass 𝔫 a` of
the residue units and sign patterns `a` of `𝔫` that become trivial for `𝔪`, and such a class is
trivial exactly when `a` is the residue and sign pattern of an integer unit congruent to one modulo
`𝔪`. In other words

```text
1 → ker (A 𝔫 → A 𝔪) / (image of U_𝔪) → Cl_𝔫 → Cl_𝔪 → 1
```

is exact, where `A 𝔫 = (𝓞 K ⧸ 𝔫.finitePart)ˣ × (𝔫.infinitePart → ℤˣ)` and `U_𝔪` is
`unitsCongruenceSubgroup 𝔪`. When `𝔫` has no more real places than `𝔪`, the signs disappear and
the kernel is the image under `residueRayClass 𝔫` of the kernel of
`finiteUnitsMap : (𝓞 K ⧸ 𝔫.finitePart)ˣ → (𝓞 K ⧸ 𝔪.finitePart)ˣ`.

The second half of the file treats a modulus `𝔫` whose finite part is the product `I · 𝔪₀` of an
ideal `I` with the finite part `𝔪₀` of `𝔪`, the two being coprime. By the Chinese remainder theorem
`𝓞 K ⧸ I · 𝔪₀ ≅ 𝓞 K ⧸ I × 𝓞 K ⧸ 𝔪₀`, the kernel of `finiteUnitsMap` is a copy of `(𝓞 K ⧸ I)ˣ`,
and the sequence becomes

```text
1 → (𝓞 K ⧸ I)ˣ / (image of U_𝔪) → Cl_𝔫 → Cl_𝔪 → 1.
```

Its left map `coprimeResidueRayClass` sends the class of `u` to the ray class of the principal
ideal `(α)`, for any `α` in `𝓞 K` with `α ≡ 1 mod 𝔪₀` and `α ≡ u mod I`, and it is natural in `I`.
For the moduli `𝔫 = pⁿ 𝔣` and `𝔪 = 𝔣` with `𝔣` prime to `p` this is the unit kernel at level `n` of
the ray class tower of `𝔣 p^∞`.

## Main definitions

* `TauCeti.GlobalNumberFields.coprimeResidueRayClass`: the homomorphism
  `(𝓞 K ⧸ I)ˣ →* RayClassGroup 𝔫` for `𝔫.finitePart = I * 𝔪.finitePart` with coprime factors.
* `TauCeti.GlobalNumberFields.residueUnitsQuotientEquivKerClassMap`: the induced isomorphism from
  `(𝓞 K ⧸ I)ˣ` modulo the image of `unitsCongruenceSubgroup 𝔪` onto the kernel of `classMap`.

## Main results

* `TauCeti.GlobalNumberFields.classMap_eq_one_iff`: the kernel of `classMap : Cl_𝔫 → Cl_𝔪`
  consists of the classes of the residue units and sign patterns of `𝔫` that are trivial for `𝔪`.
* `TauCeti.GlobalNumberFields.residueSignRayClass_eq_one_iff_of_finiteUnitsMap_eq_one`: such a
  class is trivial exactly when it comes from an integer unit congruent to one modulo `𝔪`.
* `TauCeti.GlobalNumberFields.ker_classMap_eq_map_residueRayClass` and
  `TauCeti.GlobalNumberFields.ker_residueRayClass_inf_ker_finiteUnitsMap`: the same two statements
  without signs, when every real place of `𝔫` is a real place of `𝔪`.
* `TauCeti.GlobalNumberFields.coprimeResidueRayClass_map_factor` and
  `TauCeti.GlobalNumberFields.exists_finiteUnitsMap_eq_one_and_map_factor_eq`: the left map on the
  reduction modulo `I` of a residue unit `a` of `𝔫` trivial modulo `𝔪₀` is `residueRayClass 𝔫 a`,
  and every unit modulo `I` is such a reduction.
* `TauCeti.GlobalNumberFields.range_coprimeResidueRayClass` and
  `TauCeti.GlobalNumberFields.ker_coprimeResidueRayClass`: exactness of the sequence of coprime
  moduli at `Cl_𝔫` and at `(𝓞 K ⧸ I)ˣ`; exactness at `Cl_𝔪` is `classMap_surjective`.
* `TauCeti.GlobalNumberFields.idealClass_eq_coprimeResidueRayClass` and
  `TauCeti.GlobalNumberFields.exists_coe_eq_span_singleton_and_sub_one_mem_and_mk_eq`: the left map
  on the class of `u` is the ray class of `(α)` for every `α ≡ 1 mod 𝔪₀` with `α ≡ u mod I`, and
  such `α` exist.
* `TauCeti.GlobalNumberFields.classMap_coprimeResidueRayClass`: the left maps commute with the
  transition maps as `I` shrinks.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Theorem 1.7.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-! ### The kernel of a transition map -/

/-- **The kernel of a transition map between ray class groups.** For `𝔪 ∣ 𝔫`, a ray class of `𝔫`
is killed by `classMap : Cl_𝔫 → Cl_𝔪` exactly when it is the class `residueSignRayClass 𝔫 a` of a
residue unit that reduces to one modulo `𝔪.finitePart`, together with a pattern of signs that is
trivial at the real places of `𝔪`. -/
theorem classMap_eq_one_iff (h : 𝔪 ∣ 𝔫) (c : RayClassGroup 𝔫) :
    classMap h c = 1 ↔ ∃ a : (𝓞 K ⧸ 𝔫.finitePart)ˣ × (𝔫.infinitePart → ℤˣ),
      finiteUnitsMap (Modulus.dvd_iff.mp h).1 a.1 = 1 ∧
        (∀ w : 𝔫.infinitePart, w.val ∈ 𝔪.infinitePart → a.2 w = 1) ∧
          residueSignRayClass 𝔫 a = c := by
  constructor
  · intro hc
    -- The ordinary ideal class of `c` is trivial, so `c` is the class of some `b`.
    have hc' : c ∈ (rayClassToClassGroup 𝔫).ker := by
      rw [ker_rayClassToClassGroup_eq_ker_classMap_one_dvd, MonoidHom.mem_ker,
        ← classMap_classMap (Modulus.one_dvd 𝔪) h, hc, map_one]
    rw [← range_residueSignRayClass] at hc'
    obtain ⟨b, rfl⟩ := hc'
    -- The image of `b` for `𝔪` has trivial class, so it comes from an integer unit `u`.
    rw [classMap_residueSignRayClass, ← MonoidHom.mem_ker, ker_residueSignRayClass] at hc
    obtain ⟨u, hu⟩ := hc
    -- Dividing `b` by the residue and signs of `u` for `𝔫` does not change its class.
    refine ⟨b * (unitsResidueSignHom 𝔫 u)⁻¹, ?_, fun w hw ↦ ?_, ?_⟩
    · rw [Prod.fst_mul, Prod.fst_inv, map_mul, map_inv, finiteUnitsMap_unitsResidueSignHom_fst,
        hu, mul_inv_cancel]
    · have hw' := congrFun (congrArg Prod.snd hu) ⟨w.val, hw⟩
      rw [unitsResidueSignHom_snd_apply] at hw'
      rw [Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply, unitsResidueSignHom_snd_apply,
        hw', mul_inv_cancel]
    · rw [map_mul, map_inv, MonoidHom.mem_ker.mp
        ((ker_residueSignRayClass 𝔫).ge ⟨u, rfl⟩), inv_one, mul_one]
  · rintro ⟨a, ha₁, ha₂, rfl⟩
    have hsign : (fun w : 𝔪.infinitePart ↦ a.2 ⟨w.val, (Modulus.dvd_iff.mp h).2 w.property⟩) = 1 :=
      funext fun w ↦ ha₂ _ w.property
    rw [classMap_residueSignRayClass, ha₁, hsign, Prod.mk_one_one, map_one]

/-- **Exactness on the left of the kernel of a transition map.** For `𝔪 ∣ 𝔫`, a residue unit of
`𝔫` reducing to one modulo `𝔪.finitePart`, with signs trivial at the real places of `𝔪`, has
trivial ray class exactly when it is the residue and sign pattern of an integer unit congruent to
one modulo `𝔪`. -/
theorem residueSignRayClass_eq_one_iff_of_finiteUnitsMap_eq_one (h : 𝔪 ∣ 𝔫)
    {a : (𝓞 K ⧸ 𝔫.finitePart)ˣ × (𝔫.infinitePart → ℤˣ)}
    (ha₁ : finiteUnitsMap (Modulus.dvd_iff.mp h).1 a.1 = 1)
    (ha₂ : ∀ w : 𝔫.infinitePart, w.val ∈ 𝔪.infinitePart → a.2 w = 1) :
    residueSignRayClass 𝔫 a = 1 ↔
      ∃ u ∈ unitsCongruenceSubgroup 𝔪, unitsResidueSignHom 𝔫 u = a := by
  rw [← MonoidHom.mem_ker, ker_residueSignRayClass]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_, hu⟩, fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
  subst hu
  rw [← ker_unitsResidueSignHom, MonoidHom.mem_ker]
  refine Prod.ext ?_ (funext fun w ↦ ?_)
  · rw [← finiteUnitsMap_unitsResidueSignHom_fst (Modulus.dvd_iff.mp h).1, ha₁, Prod.fst_one]
  · have hw := ha₂ ⟨w.val, (Modulus.dvd_iff.mp h).2 w.property⟩ w.property
    rw [unitsResidueSignHom_snd_apply] at hw
    rw [unitsResidueSignHom_snd_apply, hw, Prod.snd_one, Pi.one_apply]

/-! ### Transition maps that add no real place -/

/-- The residue and signs for `𝔫` of an integer unit congruent to one modulo `𝔪`, when every real
place of `𝔫` is a real place of `𝔪`: the signs are trivial. -/
private theorem unitsResidueSignHom_of_mem_unitsCongruenceSubgroup
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) {u : (𝓞 K)ˣ} (hu : u ∈ unitsCongruenceSubgroup 𝔪) :
    unitsResidueSignHom 𝔫 u = (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* _) u, 1) := by
  rw [← ker_unitsResidueSignHom, MonoidHom.mem_ker] at hu
  refine Prod.ext (unitsResidueSignHom_fst 𝔫 u) (funext fun w ↦ ?_)
  have hw := congrFun (congrArg Prod.snd hu) ⟨w.val, hinf w.property⟩
  rw [unitsResidueSignHom_snd_apply, Prod.snd_one, Pi.one_apply] at hw
  rw [unitsResidueSignHom_snd_apply]
  exact hw

/-- **The kernel of a transition map that adds no real place.** When `𝔪 ∣ 𝔫` and every real place
of `𝔫` is a real place of `𝔪`, the kernel of `classMap : Cl_𝔫 → Cl_𝔪` is the image under
`residueRayClass 𝔫` of the residue units of `𝔫` that reduce to one modulo `𝔪.finitePart`. -/
theorem ker_classMap_eq_map_residueRayClass (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) :
    (classMap h).ker =
      (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker.map (residueRayClass 𝔫) := by
  ext c
  rw [MonoidHom.mem_ker, classMap_eq_one_iff, Subgroup.mem_map]
  refine ⟨fun ⟨a, ha₁, ha₂, hac⟩ ↦ ⟨a.1, ha₁, ?_⟩, fun ⟨a, ha, hac⟩ ↦
    ⟨(a, 1), ha, fun _ _ ↦ rfl, (residueRayClass_apply 𝔫 a).symm.trans hac⟩⟩
  rw [residueRayClass_apply, ← hac]
  exact congrArg _ (Prod.ext rfl (funext fun w ↦ (ha₂ w (hinf w.property)).symm))

/-- **Exactness on the left for a transition map that adds no real place.** When `𝔪 ∣ 𝔫` and every
real place of `𝔫` is a real place of `𝔪`, the residue units of `𝔫` that reduce to one modulo
`𝔪.finitePart` and have trivial ray class are the residues of the integer units congruent to one
modulo `𝔪`. -/
theorem ker_residueRayClass_inf_ker_finiteUnitsMap (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) :
    (residueRayClass 𝔫).ker ⊓ (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker =
      (unitsCongruenceSubgroup 𝔪).map
        (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔫.finitePart)) := by
  ext a
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker, Subgroup.mem_map,
    residueRayClass_apply]
  constructor
  · rintro ⟨hac, ha⟩
    obtain ⟨u, hu, hua⟩ :=
      (residueSignRayClass_eq_one_iff_of_finiteUnitsMap_eq_one h (a := (a, 1)) ha (by simp)).mp hac
    exact ⟨u, hu, by rw [← unitsResidueSignHom_fst, hua]⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' := unitsResidueSignHom_of_mem_unitsCongruenceSubgroup hinf hu
    refine ⟨?_, ?_⟩
    · rw [← hu', ← MonoidHom.mem_ker, ker_residueSignRayClass]
      exact ⟨u, rfl⟩
    · rw [← unitsResidueSignHom_fst, finiteUnitsMap_unitsResidueSignHom_fst,
        (MonoidHom.mem_ker.mp ((ker_unitsResidueSignHom 𝔪).ge hu) :), Prod.fst_one]

/-! ### Coprime moduli: the Chinese remainder theorem -/

variable {I : Ideal (𝓞 K)}

/-- The Chinese remainder isomorphism on residue units, `(𝓞 K ⧸ 𝔫₀)ˣ ≃ (𝓞 K ⧸ I)ˣ × (𝓞 K ⧸ 𝔪₀)ˣ`,
for a modulus `𝔫` whose finite part `𝔫₀` is the product of `I` and the finite part `𝔪₀` of `𝔪`, the
two being coprime. -/
private noncomputable def residueUnitsEquivProd (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) :
    (𝓞 K ⧸ 𝔫.finitePart)ˣ ≃* (𝓞 K ⧸ I)ˣ × (𝓞 K ⧸ 𝔪.finitePart)ˣ :=
  (Units.mapEquiv ((Ideal.quotEquivOfEq hfin).trans
    (Ideal.quotientMulEquivQuotientProd I 𝔪.finitePart hcop)).toMulEquiv).trans MulEquiv.prodUnits

/-- The two components of the Chinese remainder isomorphism on residue units are the reductions
modulo `I` and modulo `𝔪.finitePart`. -/
private theorem residueUnitsEquivProd_apply (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (a : (𝓞 K ⧸ 𝔫.finitePart)ˣ) :
    residueUnitsEquivProd hfin hcop a =
      (Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a,
        finiteUnitsMap (Dvd.intro_left I hfin.symm) a) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a : 𝓞 K ⧸ 𝔫.finitePart)
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
    simp [residueUnitsEquivProd, MulEquiv.prodUnits, ← hx, Ideal.quotEquivOfEq_mk]

/-- **The Chinese remainder theorem for the kernel of reduction of residue units.** If the finite
part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two being coprime, every unit
modulo `I` is the reduction of a residue unit of `𝔫` that reduces to one modulo `𝔪.finitePart`. -/
theorem exists_finiteUnitsMap_eq_one_and_map_factor_eq (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    ∃ a : (𝓞 K ⧸ 𝔫.finitePart)ˣ, finiteUnitsMap (Dvd.intro_left I hfin.symm) a = 1 ∧
      Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a = u := by
  have h := residueUnitsEquivProd_apply hfin hcop ((residueUnitsEquivProd hfin hcop).symm (u, 1))
  rw [MulEquiv.apply_symm_apply, Prod.ext_iff] at h
  exact ⟨_, h.2.symm, h.1.symm⟩

/-! ### Coprime moduli: the exact sequence -/

/-- **The ray class of a residue unit modulo a coprime factor of the modulus.** Let the finite part
of `𝔫` be the product of an ideal `I` and the finite part of `𝔪`, the two being coprime. The class
of a unit `u` modulo `I` is `residueRayClass 𝔫` at the residue unit of `𝔫` that reduces to `u`
modulo `I` and to one modulo `𝔪.finitePart` (`coprimeResidueRayClass_map_factor`): the ray class of
`(α)` for any `α ≡ u mod I` with `α ≡ 1 mod 𝔪.finitePart`, when `𝔫` has no real place
(`idealClass_eq_coprimeResidueRayClass`). -/
noncomputable def coprimeResidueRayClass (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) : (𝓞 K ⧸ I)ˣ →* RayClassGroup 𝔫 :=
  (residueRayClass 𝔫).comp
    ((residueUnitsEquivProd hfin hcop).symm.toMonoidHom.comp (MonoidHom.inl _ _))

/-- On the reduction modulo `I` of a residue unit `a` of `𝔫` that reduces to one modulo
`𝔪.finitePart`, `coprimeResidueRayClass` is the class `residueRayClass 𝔫 a`. Every unit modulo `I`
is such a reduction (`exists_finiteUnitsMap_eq_one_and_map_factor_eq`), so this determines
`coprimeResidueRayClass`. -/
theorem coprimeResidueRayClass_map_factor (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) {a : (𝓞 K ⧸ 𝔫.finitePart)ˣ}
    (ha : finiteUnitsMap (Dvd.intro_left I hfin.symm) a = 1) :
    coprimeResidueRayClass hfin hcop
        (Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a) =
      residueRayClass 𝔫 a := by
  rw [coprimeResidueRayClass, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
    ← ha, ← residueUnitsEquivProd_apply hfin hcop, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

/-- **Exactness at the ray class group of the larger modulus.** When `𝔪 ∣ 𝔫` have the same real
places and the finite part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two being
coprime, the image of `coprimeResidueRayClass` is the kernel of `classMap : Cl_𝔫 → Cl_𝔪`. -/
theorem range_coprimeResidueRayClass (h : 𝔪 ∣ 𝔫) (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart) :
    (coprimeResidueRayClass hfin hcop).range = (classMap h).ker := by
  rw [ker_classMap_eq_map_residueRayClass h hinf]
  ext c
  rw [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin hcop u
    exact ⟨a, ha, (coprimeResidueRayClass_map_factor hfin hcop ha).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, coprimeResidueRayClass_map_factor hfin hcop ha⟩

/-- **Exactness at the units modulo the coprime factor.** When `𝔪 ∣ 𝔫` have the same real places
and the finite part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two being coprime,
the kernel of `coprimeResidueRayClass` is the image in `(𝓞 K ⧸ I)ˣ` of the integer units congruent
to one modulo `𝔪`. -/
theorem ker_coprimeResidueRayClass (h : 𝔪 ∣ 𝔫) (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart) :
    (coprimeResidueRayClass hfin hcop).ker =
      (unitsCongruenceSubgroup 𝔪).map (Units.map (Ideal.Quotient.mk I : 𝓞 K →* 𝓞 K ⧸ I)) := by
  have key := ker_residueRayClass_inf_ker_finiteUnitsMap h hinf
  have hfactor (v : (𝓞 K)ˣ) : Units.map (Ideal.Quotient.mk I : 𝓞 K →* 𝓞 K ⧸ I) v =
      Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom
        (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔫.finitePart) v) :=
    Units.ext (by simp)
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro hu
    obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin hcop u
    rw [coprimeResidueRayClass_map_factor hfin hcop ha] at hu
    obtain ⟨v, hv, rfl⟩ := key.le ⟨hu, ha⟩
    exact ⟨v, hv, hfactor v⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv₁, hv₂⟩ := key.ge (Subgroup.mem_map_of_mem _ hv)
    rw [hfactor, coprimeResidueRayClass_map_factor hfin hcop hv₂]
    exact hv₁

/-- **The unit kernel of a transition map between coprime moduli.** When `𝔪 ∣ 𝔫` have the same
real places and the finite part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two
being coprime, `coprimeResidueRayClass` identifies `(𝓞 K ⧸ I)ˣ` modulo the image of the integer
units congruent to one modulo `𝔪` with the kernel of `classMap : Cl_𝔫 → Cl_𝔪`. -/
noncomputable def residueUnitsQuotientEquivKerClassMap (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) :
    (𝓞 K ⧸ I)ˣ ⧸
        (unitsCongruenceSubgroup 𝔪).map (Units.map (Ideal.Quotient.mk I : 𝓞 K →* 𝓞 K ⧸ I)) ≃*
      (classMap h).ker :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_coprimeResidueRayClass h hinf hfin hcop).symm).trans
    (QuotientGroup.quotientKerEquivRange (coprimeResidueRayClass hfin hcop))).trans
    (MulEquiv.subgroupCongr (range_coprimeResidueRayClass h hinf hfin hcop))

/-- `residueUnitsQuotientEquivKerClassMap` sends the coset of `u` to
`coprimeResidueRayClass hfin hcop u`. -/
@[simp]
theorem coe_residueUnitsQuotientEquivKerClassMap_mk (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    (residueUnitsQuotientEquivKerClassMap h hinf hfin hcop u : RayClassGroup 𝔫) =
      coprimeResidueRayClass hfin hcop u := by
  simp [residueUnitsQuotientEquivKerClassMap]

/-- **The left maps commute with the transition maps.** Let `I' ≤ I` be ideals coprime to the
finite part of `𝔪`, and `𝔫 ∣ 𝔫'` moduli with finite parts `I · 𝔪.finitePart` and
`I' · 𝔪.finitePart`. Then `classMap : Cl_𝔫' → Cl_𝔫` carries the class of a unit modulo `I'` to the
class of its reduction modulo `I`. -/
theorem classMap_coprimeResidueRayClass {𝔫' : Modulus K} {I' : Ideal (𝓞 K)} (h : 𝔫 ∣ 𝔫')
    (hI : I' ≤ I) (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart)
    (hfin' : 𝔫'.finitePart = I' * 𝔪.finitePart) (hcop' : IsCoprime I' 𝔪.finitePart)
    (u : (𝓞 K ⧸ I')ˣ) :
    classMap h (coprimeResidueRayClass hfin' hcop' u) =
      coprimeResidueRayClass hfin hcop (Units.map (Ideal.Quotient.factor hI).toMonoidHom u) := by
  obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin' hcop' u
  have ha' : finiteUnitsMap (Dvd.intro_left I hfin.symm)
      (finiteUnitsMap (Modulus.dvd_iff.mp h).1 a) = 1 := by
    rw [← MonoidHom.comp_apply, finiteUnitsMap_comp_finiteUnitsMap]
    exact ha
  have hfactor : Units.map (Ideal.Quotient.factor hI).toMonoidHom
      (Units.map (Ideal.Quotient.factor (hfin'.trans_le Ideal.mul_le_left)).toMonoidHom a) =
      Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom
        (finiteUnitsMap (Modulus.dvd_iff.mp h).1 a) :=
    Units.ext (by simp [Ideal.Quotient.factor_comp_apply])
  rw [coprimeResidueRayClass_map_factor hfin' hcop' ha, hfactor,
    coprimeResidueRayClass_map_factor hfin hcop ha', residueRayClass_apply,
    classMap_residueSignRayClass, residueRayClass_apply]
  -- Both sides are the class of `finiteUnitsMap _ a` with trivial signs, up to projections.
  rfl

/-! ### Coprime moduli: the left map on principal ideals -/

/-- **Generators with a prescribed residue exist.** If the finite part of `𝔫` is the product of `I`
and the finite part of `𝔪`, the two being coprime, every unit `u` modulo `I` is the residue of some
`α` in `𝓞 K` congruent to one modulo `𝔪.finitePart`, and `(α)` is then a nonzero ideal prime to
`𝔫`. -/
theorem exists_coe_eq_span_singleton_and_sub_one_mem_and_mk_eq
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart)
    (u : (𝓞 K ⧸ I)ˣ) :
    ∃ (J : integralIdealsPrimeTo 𝔫) (α : 𝓞 K), (J : Ideal (𝓞 K)) = Ideal.span {α} ∧
      α - 1 ∈ 𝔪.finitePart ∧ Ideal.Quotient.mk I α = u := by
  obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin hcop u
  -- A nonzero representative of `a`.
  obtain ⟨α, hα, hα0⟩ : ∃ α : 𝓞 K, Ideal.Quotient.mk 𝔫.finitePart α = a ∧ α ≠ 0 := by
    obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective (a : 𝓞 K ⧸ 𝔫.finitePart)
    by_cases hα0 : α = 0
    · obtain ⟨β, hβ, hβ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔫.finitePart_ne_bot
      exact ⟨β, by rw [← hα, hα0, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hβ], hβ0⟩
    · exact ⟨α, hα, hα0⟩
  have hprime : 𝔫.IsCoprimeTo (Ideal.span {α}) :=
    Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨by rwa [Ne, Ideal.span_singleton_eq_bot],
      Ideal.Quotient.isUnit_mk_iff.mp (hα ▸ a.isUnit)⟩
  refine ⟨⟨_, Modulus.mem_integralIdealsPrimeTo.mpr hprime⟩, α, rfl, ?_, ?_⟩
  · have h1 := congrArg Units.val ha
    rw [coe_finiteUnitsMap, ← hα, Ideal.Quotient.factor_mk, Units.val_one,
      ← map_one (Ideal.Quotient.mk 𝔪.finitePart), Ideal.Quotient.eq] at h1
    exact h1
  · rw [Units.coe_map, ← hα]
    exact (Ideal.Quotient.factor_mk _ α).symm

/-- **The left map is the ray class of a principal ideal.** Let `𝔫` have no real place and finite
part the product of `I` and the finite part of `𝔪`, the two being coprime. If an integral ideal
prime to `𝔫` is generated by `α ≡ 1 mod 𝔪.finitePart`, its ray class is `coprimeResidueRayClass` at
the residue of `α` modulo `I`. In particular that class depends only on the residue. -/
theorem idealClass_eq_coprimeResidueRayClass (hinf : 𝔫.infinitePart = ∅)
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart)
    {J : integralIdealsPrimeTo 𝔫} {α : 𝓞 K} (hJ : (J : Ideal (𝓞 K)) = Ideal.span {α})
    (hα : α - 1 ∈ 𝔪.finitePart) {u : (𝓞 K ⧸ I)ˣ} (hu : Ideal.Quotient.mk I α = u) :
    idealClass 𝔫 J = coprimeResidueRayClass hfin hcop u := by
  -- The residue of `α` modulo `𝔫.finitePart` is a unit `a`, trivial modulo `𝔪.finitePart`.
  have hunit : IsUnit (Ideal.Quotient.mk 𝔫.finitePart α) := by
    rw [Ideal.Quotient.isUnit_mk_iff, ← hJ]
    exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp J.property)).2
  have ha : finiteUnitsMap (Dvd.intro_left I hfin.symm) hunit.unit = 1 := by
    refine Units.ext ?_
    rw [coe_finiteUnitsMap, IsUnit.unit_spec, Ideal.Quotient.factor_mk, Units.val_one,
      ← map_one (Ideal.Quotient.mk 𝔪.finitePart), Ideal.Quotient.eq]
    exact hα
  have hu' : Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom
      hunit.unit = u := by
    refine Units.ext ?_
    rw [Units.coe_map, IsUnit.unit_spec, ← hu]
    exact Ideal.Quotient.factor_mk _ α
  rw [idealClass_eq_residueRayClass_of_infinitePart_eq_empty hinf hJ hunit.unit_spec.symm,
    ← coprimeResidueRayClass_map_factor hfin hcop ha, hu']

end TauCeti.GlobalNumberFields
