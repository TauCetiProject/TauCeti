/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Product
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# The kernel of a transition map between ray class groups

Let `𝔪 ∣ 𝔫` be moduli of a number field `K`. The ray class exact sequences of `𝔫` and `𝔪`
(`TauCeti.NumberTheory.NumberField.Global.RayClass.Exact`) compare to give the kernel of the
transition map `classMap : Cl_𝔫 → Cl_𝔪`. By `classMap_eq_one_iff` it consists of the classes
`residueSignRayClass 𝔫 a` of the residue units and sign patterns `a` of `𝔫` that become trivial for
`𝔪`, and such a class is trivial exactly when `a` is the residue and sign pattern of an integer unit
congruent to one modulo `𝔪`. In other words

```text
1 → ker (A 𝔫 → A 𝔪) / (image of U_𝔪) → Cl_𝔫 → Cl_𝔪 → 1
```

is exact, where `A 𝔫 = (𝓞 K ⧸ 𝔫.finitePart)ˣ × (𝔫.infinitePart → ℤˣ)` and `U_𝔪` is
`unitsCongruenceSubgroup 𝔪`. When `𝔫` has no more real places than `𝔪`, the signs disappear and
the kernel is the image under `residueRayClass 𝔫` of the kernel of
`finiteUnitsMap : (𝓞 K ⧸ 𝔫.finitePart)ˣ → (𝓞 K ⧸ 𝔪.finitePart)ˣ`.

The second half of the file treats a product `𝔮 * 𝔪` of two moduli with coprime finite parts, where
`𝔮` has no real place outside `𝔪`. By the Chinese remainder theorem the residue units of `𝔮 * 𝔪` are
the pairs of a residue unit of `𝔮` and one of `𝔪`, so the kernel of `finiteUnitsMap` is a copy of
`(𝓞 K ⧸ 𝔮.finitePart)ˣ`, and the sequence becomes

```text
1 → (𝓞 K ⧸ 𝔮.finitePart)ˣ / (image of U_𝔪) → Cl_{𝔮𝔪} → Cl_𝔪 → 1.
```

Its left map `coprimeResidueRayClass` sends the class of `u` to the ray class of the principal
ideal `(α)`, for any `α` in `𝓞 K` that is `u` modulo `𝔮.finitePart`, is `1` modulo `𝔪.finitePart`,
and is positive at the real places of `𝔮 * 𝔪`, and it is natural in `𝔮`. For `𝔮 = (pⁿ)` and `𝔪 = 𝔣`
prime to `p` this is the unit kernel at level `n` of the ray class tower of `𝔣 p^∞`.

## Main definitions

* `TauCeti.GlobalNumberFields.coprimeResidueRayClass`: the homomorphism
  `(𝓞 K ⧸ 𝔮.finitePart)ˣ →* RayClassGroup (𝔮 * 𝔪)` for `𝔮` and `𝔪` with coprime finite parts.
* `TauCeti.GlobalNumberFields.residueUnitsQuotientEquivKerClassMap`: the induced isomorphism from
  `(𝓞 K ⧸ 𝔮.finitePart)ˣ` modulo the image of `unitsCongruenceSubgroup 𝔪` onto the kernel of
  `classMap : Cl_{𝔮𝔪} → Cl_𝔪`, when every real place of `𝔮` is a real place of `𝔪`.

## Main results

* `TauCeti.GlobalNumberFields.residueSignRayClass_eq_one_iff_of_finiteUnitsMap_eq_one`: the class
  of a residue unit and sign pattern of `𝔫` that is trivial for `𝔪` is trivial exactly when it comes
  from an integer unit congruent to one modulo `𝔪`.
* `TauCeti.GlobalNumberFields.ker_classMap_eq_map_residueRayClass` and
  `TauCeti.GlobalNumberFields.ker_residueRayClass_inf_ker_finiteUnitsMap`: the descriptions of the
  kernel of `classMap` and of its trivial classes without signs, when every real place of `𝔫` is a
  real place of `𝔪`.
* `TauCeti.GlobalNumberFields.range_coprimeResidueRayClass` and
  `TauCeti.GlobalNumberFields.ker_coprimeResidueRayClass`: exactness of the sequence of coprime
  moduli at `Cl_{𝔮𝔪}` and at `(𝓞 K ⧸ 𝔮.finitePart)ˣ`, when every real place of `𝔮` is a real place
  of `𝔪`; exactness at `Cl_𝔪` is `classMap_surjective`.
* `TauCeti.GlobalNumberFields.idealClass_eq_coprimeResidueRayClass` and
  `exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq`: the left map on
  the class of `u` is the ray class of `(α)` for every `α` that is `u` modulo `𝔮.finitePart`, is `1`
  modulo `𝔪.finitePart` and is positive at the real places of `𝔮 * 𝔪`, and such `α` exist, even
  totally positive.
* `TauCeti.GlobalNumberFields.classMap_coprimeResidueRayClass`: the left maps commute with the
  transition maps as `𝔮` shrinks.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Theorem 1.7.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-! ### Exactness on the left of the kernel -/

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
  · exact (unitsResidueSignHom_snd_of_mem u ⟨w.val, (Modulus.dvd_iff.mp h).2 w.property⟩
      w.property).symm.trans (ha₂ _ w.property)

/-! ### Transition maps that add no real place -/

/-- The residue and signs for `𝔫` of an integer unit congruent to one modulo `𝔪`, when every real
place of `𝔫` is a real place of `𝔪`: the signs are trivial. -/
private theorem unitsResidueSignHom_of_mem_unitsCongruenceSubgroup
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) {u : (𝓞 K)ˣ} (hu : u ∈ unitsCongruenceSubgroup 𝔪) :
    unitsResidueSignHom 𝔫 u = (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* _) u, 1) := by
  rw [← ker_unitsResidueSignHom, MonoidHom.mem_ker] at hu
  refine Prod.ext (unitsResidueSignHom_fst 𝔫 u) (funext fun w ↦ ?_)
  exact (unitsResidueSignHom_snd_of_mem u w (hinf w.property)).trans
    (congrFun (congrArg Prod.snd hu) ⟨w.val, hinf w.property⟩)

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

/-! ### Coprime moduli: the exact sequence -/

variable {𝔮 : Modulus K}

/-- **The ray class of a residue unit at a coprime factor of the modulus.** For moduli `𝔮` and `𝔪`
with coprime finite parts, the class of a residue unit `u` of `𝔮` is `residueRayClass (𝔮 * 𝔪)` at
the extension of `u` by one, that is, at the residue unit of `𝔮 * 𝔪` that reduces to `u` for `𝔮` and
to one for `𝔪`. It is the ray class of `(α)` for any `α` that is `u` modulo `𝔮.finitePart`, is `1`
modulo `𝔪.finitePart` and is positive at the real places of `𝔮 * 𝔪`
(`idealClass_eq_coprimeResidueRayClass`). -/
noncomputable def coprimeResidueRayClass (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart) :
    (𝓞 K ⧸ 𝔮.finitePart)ˣ →* RayClassGroup (𝔮 * 𝔪) :=
  (residueRayClass (𝔮 * 𝔪)).comp hc.extendResidueUnit

/-- `coprimeResidueRayClass` at `u` is `residueRayClass` at the extension of `u` by one. -/
theorem coprimeResidueRayClass_apply (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart)
    (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    coprimeResidueRayClass hc u = residueRayClass (𝔮 * 𝔪) (hc.extendResidueUnit u) :=
  (rfl)

/-- If every real place of `𝔮` is a real place of `𝔪`, then so is every real place of `𝔮 * 𝔪`. -/
private theorem mul_infinitePart_subset (hinf : 𝔮.infinitePart ⊆ 𝔪.infinitePart) :
    (𝔮 * 𝔪).infinitePart ⊆ 𝔪.infinitePart := by
  rw [Modulus.mul_infinitePart]
  -- `convert` identifies the decidability instance of this union with the classical one.
  classical
  convert Finset.union_subset hinf (Finset.Subset.refl 𝔪.infinitePart)

/-- **Exactness at the ray class group of the product.** When `𝔮` and `𝔪` have coprime finite parts
and every real place of `𝔮` is a real place of `𝔪`, the image of `coprimeResidueRayClass` is the
kernel of `classMap : Cl_{𝔮𝔪} → Cl_𝔪`. -/
theorem range_coprimeResidueRayClass (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart)
    (hinf : 𝔮.infinitePart ⊆ 𝔪.infinitePart) :
    (coprimeResidueRayClass hc).range = (classMap (𝔪.dvd_mul_left 𝔮)).ker := by
  rw [ker_classMap_eq_map_residueRayClass _ (mul_infinitePart_subset hinf),
    ← hc.range_extendResidueUnit, MonoidHom.map_range, coprimeResidueRayClass]

/-- **Exactness at the residue units of the coprime factor.** When `𝔮` and `𝔪` have coprime finite
parts and every real place of `𝔮` is a real place of `𝔪`, the kernel of `coprimeResidueRayClass` is
the image in `(𝓞 K ⧸ 𝔮.finitePart)ˣ` of the integer units congruent to one modulo `𝔪`. -/
theorem ker_coprimeResidueRayClass (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart)
    (hinf : 𝔮.infinitePart ⊆ 𝔪.infinitePart) :
    (coprimeResidueRayClass hc).ker = (unitsCongruenceSubgroup 𝔪).map
      (Units.map (Ideal.Quotient.mk 𝔮.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔮.finitePart)) := by
  have key := ker_residueRayClass_inf_ker_finiteUnitsMap (𝔪.dvd_mul_left 𝔮)
    (mul_infinitePart_subset hinf)
  ext u
  rw [MonoidHom.mem_ker, coprimeResidueRayClass_apply, Subgroup.mem_map]
  constructor
  · intro hu
    obtain ⟨v, hv, hvu⟩ := key.le ⟨hu, hc.finiteUnitsMap_extendResidueUnit_right u⟩
    refine ⟨v, hv, ?_⟩
    rw [← hc.finiteUnitsMap_extendResidueUnit_left u, ← hvu, finiteUnitsMap_unitsMap_mk]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv₁, hv₂⟩ := key.ge (Subgroup.mem_map_of_mem _ hv)
    rw [← (hc.eq_extendResidueUnit_iff _ _).mpr ⟨finiteUnitsMap_unitsMap_mk _ v, hv₂⟩]
    exact hv₁

/-- **The unit kernel of a transition map between coprime moduli.** When `𝔮` and `𝔪` have coprime
finite parts and every real place of `𝔮` is a real place of `𝔪`, `coprimeResidueRayClass` identifies
`(𝓞 K ⧸ 𝔮.finitePart)ˣ` modulo the image of the integer units congruent to one modulo `𝔪` with the
kernel of `classMap : Cl_{𝔮𝔪} → Cl_𝔪`. -/
noncomputable def residueUnitsQuotientEquivKerClassMap
    (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart) (hinf : 𝔮.infinitePart ⊆ 𝔪.infinitePart) :
    (𝓞 K ⧸ 𝔮.finitePart)ˣ ⧸ (unitsCongruenceSubgroup 𝔪).map
        (Units.map (Ideal.Quotient.mk 𝔮.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔮.finitePart)) ≃*
      (classMap (𝔪.dvd_mul_left 𝔮)).ker :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_coprimeResidueRayClass hc hinf).symm).trans
    (QuotientGroup.quotientKerEquivRange (coprimeResidueRayClass hc))).trans
    (MulEquiv.subgroupCongr (range_coprimeResidueRayClass hc hinf))

/-- `residueUnitsQuotientEquivKerClassMap` sends the coset of `u` to
`coprimeResidueRayClass hc u`. -/
@[simp]
theorem coe_residueUnitsQuotientEquivKerClassMap_mk
    (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart) (hinf : 𝔮.infinitePart ⊆ 𝔪.infinitePart)
    (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    (residueUnitsQuotientEquivKerClassMap hc hinf u : RayClassGroup (𝔮 * 𝔪)) =
      coprimeResidueRayClass hc u := by
  simp [residueUnitsQuotientEquivKerClassMap]

/-- **The left maps commute with the transition maps.** For moduli `𝔮` and `𝔮'` such that `𝔮 * 𝔪`
divides `𝔮' * 𝔪`, with the finite part of `𝔮'` coprime to that of `𝔪`, the transition map
`Cl_{𝔮'𝔪} → Cl_{𝔮𝔪}` carries the class of a residue unit of `𝔮'` to the class of its reduction
for `𝔮`. -/
@[simp]
theorem classMap_coprimeResidueRayClass {𝔮' : Modulus K}
    (hc' : IsCoprime 𝔮'.finitePart 𝔪.finitePart) (h : 𝔮 * 𝔪 ∣ 𝔮' * 𝔪)
    (u : (𝓞 K ⧸ 𝔮'.finitePart)ˣ) :
    classMap h (coprimeResidueRayClass hc' u) =
      coprimeResidueRayClass (hc'.of_isCoprime_of_dvd_left
        (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right (Modulus.dvd_iff.mp h).1))
        (finiteUnitsMap
          (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right (Modulus.dvd_iff.mp h).1) u) := by
  rw [coprimeResidueRayClass_apply, coprimeResidueRayClass_apply, classMap_residueRayClass,
    hc'.finiteUnitsMap_extendResidueUnit]

/-! ### Coprime moduli: the left map on principal ideals -/

/-- **Generators with a prescribed residue exist.** If `𝔮` and `𝔪` have coprime finite parts, every
residue unit `u` of `𝔮` is the residue of some totally positive `α` in `𝓞 K` congruent to one modulo
`𝔪.finitePart` and generating a nonzero ideal prime to `𝔮 * 𝔪`. -/
theorem exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq
    (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart) (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    ∃ (J : integralIdealsPrimeTo (𝔮 * 𝔪)) (α : 𝓞 K), (J : Ideal (𝓞 K)) = Ideal.span {α} ∧
      IsTotallyPositive (α : K) ∧ α - 1 ∈ 𝔪.finitePart ∧
        Ideal.Quotient.mk 𝔮.finitePart α = u := by
  -- A nonzero totally positive representative of the extension of `u` by one.
  obtain ⟨β, hβ⟩ :=
    Ideal.Quotient.mk_surjective (hc.extendResidueUnit u : 𝓞 K ⧸ (𝔮 * 𝔪).finitePart)
  obtain ⟨α, hα0, hαβ, hpos⟩ := exists_isTotallyPositive_sub_mem (𝔮 * 𝔪).finitePart_ne_bot β
  have hα : Ideal.Quotient.mk (𝔮 * 𝔪).finitePart α = hc.extendResidueUnit u :=
    (Ideal.Quotient.eq.mpr hαβ).trans hβ
  have hprime : (𝔮 * 𝔪).IsCoprimeTo (Ideal.span {α}) :=
    Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨by rwa [Ne, Ideal.span_singleton_eq_bot],
      Ideal.Quotient.isUnit_mk_iff.mp (hα ▸ (hc.extendResidueUnit u).isUnit)⟩
  obtain ⟨hu, hα₁⟩ := (hc.mk_eq_extendResidueUnit_iff u α).mp hα
  exact ⟨⟨_, Modulus.mem_integralIdealsPrimeTo.mpr hprime⟩, α, rfl, hpos,
    (Ideal.Quotient.mk_eq_one_iff_sub_mem α).mp hα₁, hu⟩

/-- **The left map is the ray class of a principal ideal.** Let `𝔮` and `𝔪` have coprime finite
parts. If an integral ideal prime to `𝔮 * 𝔪` is generated by some `α` that is `1` modulo
`𝔪.finitePart` and positive at the real places of `𝔮 * 𝔪`, its ray class is `coprimeResidueRayClass`
at the residue of `α` modulo `𝔮.finitePart`. In particular that class depends only on the
residue. -/
theorem idealClass_eq_coprimeResidueRayClass (hc : IsCoprime 𝔮.finitePart 𝔪.finitePart)
    {J : integralIdealsPrimeTo (𝔮 * 𝔪)} {α : 𝓞 K} (hJ : (J : Ideal (𝓞 K)) = Ideal.span {α})
    (hpos : ∀ w ∈ (𝔮 * 𝔪).infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (α : K))
    (hα : α - 1 ∈ 𝔪.finitePart) {u : (𝓞 K ⧸ 𝔮.finitePart)ˣ}
    (hu : Ideal.Quotient.mk 𝔮.finitePart α = u) :
    idealClass (𝔮 * 𝔪) J = coprimeResidueRayClass hc u := by
  rw [coprimeResidueRayClass_apply]
  exact idealClass_eq_residueRayClass hJ hpos ((hc.mk_eq_extendResidueUnit_iff u α).mpr
    ⟨hu, (Ideal.Quotient.mk_eq_one_iff_sub_mem α).mpr hα⟩)

end TauCeti.GlobalNumberFields
