/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassGroup.Equiv

import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Invariant.Basic

/-!
# Ambiguous ideal classes

For a ring automorphism `σ` of a domain `R`, an ideal class is *ambiguous* if `σ` fixes it, and
*strongly ambiguous* if it is the class of an invertible fractional ideal fixed by `σ`. If `R` is
a Dedekind domain and `σ` has finite order, the fixed fractional ideal can be replaced by a fixed
nonzero ideal of `R`.

For a cyclic extension `L / K` of number fields of prime degree, let `σ` be the automorphism of
`𝓞 L` that a generator of `Gal(L / K)` induces. Then these two subgroups are the groups `Am` and
`Am_st` of Lemmermeyer. Proposition 1 of his paper gives an exact sequence
`1 → Am_st → Am → (E_K ∩ N L^×) / N E_L → 1`, where `E_K` and `E_L` are the unit groups and `N` is
the norm. Thus the difference between the two subgroups is measured by the units of `K` that are
norms. The paper uses the sequence for the ambiguous class number formula, which gives the order of
`Am`. This file does not construct the sequence.

## Main definitions

* `ClassGroup.ambiguousSubgroup`: the ambiguous ideal classes.
* `ClassGroup.stronglyAmbiguousSubgroup`: the strongly ambiguous ideal classes.

## Main results

* `ClassGroup.stronglyAmbiguousSubgroup_le`: strongly ambiguous classes are ambiguous.
* `ClassGroup.mk0_mem_stronglyAmbiguousSubgroup`: the class of a fixed ideal is strongly ambiguous.
* `ClassGroup.mem_stronglyAmbiguousSubgroup_iff_exists_ideal`: for `σ` of finite order, the
  description by fixed ideals.

## References

* F. Lemmermeyer, *The ambiguous class number formula revisited*, arXiv:1309.1071.
-/

public section

open scoped nonZeroDivisors

namespace ClassGroup

variable {R : Type*} [CommRing R]

section Domain

variable [IsDomain R]

/-- The **ambiguous ideal classes**: the classes fixed by the ring automorphism `σ`. -/
noncomputable def ambiguousSubgroup (σ : R ≃+* R) : Subgroup (ClassGroup R) :=
  MonoidHom.eqLocus (ClassGroup.mulEquiv σ).toMonoidHom (MonoidHom.id _)

/-- An ideal class is ambiguous exactly when `σ` fixes it. -/
@[simp] theorem mem_ambiguousSubgroup {σ : R ≃+* R} {C : ClassGroup R} :
    C ∈ ambiguousSubgroup σ ↔ ClassGroup.mulEquiv σ C = C :=
  Iff.rfl

/-- The **strongly ambiguous ideal classes**: the classes of the invertible fractional ideals fixed
by the ring automorphism `σ`. -/
noncomputable def stronglyAmbiguousSubgroup (σ : R ≃+* R) : Subgroup (ClassGroup R) :=
  (MonoidHom.eqLocus (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv
      (FractionRing R) (FractionRing R) σ).toMulEquiv).toMonoidHom (MonoidHom.id _)).map
    (ClassGroup.mk (FractionRing R))

/-- An automorphism of the fractional ideals fixes the unit `J` exactly when it fixes the fractional
ideal `J`. -/
private theorem mapEquiv_ringEquivOfRingEquiv_eq_self_iff {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {σ : R ≃+* R} {J : (FractionalIdeal R⁰ K)ˣ} :
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K σ).toMulEquiv J = J ↔
      FractionalIdeal.ringEquivOfRingEquiv K K σ (J : FractionalIdeal R⁰ K) = J := by
  rw [Units.ext_iff, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv]

/-- Membership in the subgroup of `stronglyAmbiguousSubgroup`, for any fraction field: `σ` fixes the
fractional ideal `J`. -/
private theorem mem_eqLocus_mapEquiv_iff {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {σ : R ≃+* R} {J : (FractionalIdeal R⁰ K)ˣ} :
    J ∈ MonoidHom.eqLocus (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K σ).toMulEquiv
        ).toMonoidHom (MonoidHom.id _) ↔
      FractionalIdeal.ringEquivOfRingEquiv K K σ (J : FractionalIdeal R⁰ K) = J := by
  rw [MonoidHom.mem_eqLocus, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MonoidHom.id_apply, mapEquiv_ringEquivOfRingEquiv_eq_self_iff]

/-- A fixed invertible fractional ideal can be moved to any other fraction field. -/
private theorem exists_fixed_mk_eq (K₁ K₂ : Type*) [Field K₁] [Field K₂] [Algebra R K₁]
    [Algebra R K₂] [IsFractionRing R K₁] [IsFractionRing R K₂] {σ : R ≃+* R}
    (J : (FractionalIdeal R⁰ K₁)ˣ)
    (hJ : FractionalIdeal.ringEquivOfRingEquiv K₁ K₁ σ (J : FractionalIdeal R⁰ K₁) = J) :
    ∃ J' : (FractionalIdeal R⁰ K₂)ˣ,
      FractionalIdeal.ringEquivOfRingEquiv K₂ K₂ σ (J' : FractionalIdeal R⁰ K₂) = J' ∧
        ClassGroup.mk K₂ J' = ClassGroup.mk K₁ J := by
  refine ⟨Units.mapEquiv (FractionalIdeal.canonicalEquiv R⁰ K₁ K₂).toMulEquiv J,
    ?_, ClassGroup.mk_canonicalEquiv K₁ K₂ J⟩
  simp only [Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv,
    FractionalIdeal.canonicalEquiv_eq_ringEquivOfRingEquiv]
  conv_rhs => rw [← hJ]
  have hσ : (RingEquiv.refl R).trans σ = σ.trans (RingEquiv.refl R) := by ext; rfl
  rw [← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K₁ K₂ K₂,
    ← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K₁ K₁ K₂, hσ]

/-- A class is strongly ambiguous exactly when it is the class of a fixed invertible fractional
ideal. Any fraction field of `R` can be used. -/
theorem mem_stronglyAmbiguousSubgroup {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {σ : R ≃+* R} {C : ClassGroup R} :
    C ∈ stronglyAmbiguousSubgroup σ ↔ ∃ J : (FractionalIdeal R⁰ K)ˣ,
      FractionalIdeal.ringEquivOfRingEquiv K K σ (J : FractionalIdeal R⁰ K) = J ∧
        ClassGroup.mk K J = C := by
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact exists_fixed_mk_eq _ K J (mem_eqLocus_mapEquiv_iff.1 hJ)
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨J', hJ', h⟩ := exists_fixed_mk_eq K (FractionRing R) J hJ
    exact ⟨J', mem_eqLocus_mapEquiv_iff.2 hJ', h⟩

/-- Strongly ambiguous ideal classes are ambiguous. -/
theorem stronglyAmbiguousSubgroup_le (σ : R ≃+* R) :
    stronglyAmbiguousSubgroup σ ≤ ambiguousSubgroup σ := by
  intro C hC
  obtain ⟨J, hJ, rfl⟩ := (mem_stronglyAmbiguousSubgroup (K := FractionRing R)).1 hC
  rw [mem_ambiguousSubgroup, ClassGroup.mulEquiv_mk (FractionRing R),
    mapEquiv_ringEquivOfRingEquiv_eq_self_iff.2 hJ]

end Domain

section Dedekind

variable [IsDedekindDomain R]

/-- The class of a nonzero ideal `I` with `σ I = I` is strongly ambiguous. -/
theorem mk0_mem_stronglyAmbiguousSubgroup {σ : R ≃+* R} (I : (Ideal R)⁰)
    (hI : Ideal.map (σ : R →+* R) (I : Ideal R) = I) :
    ClassGroup.mk0 I ∈ stronglyAmbiguousSubgroup σ := by
  rw [mem_stronglyAmbiguousSubgroup (K := FractionRing R)]
  refine ⟨FractionalIdeal.mk0 _ I, ?_, ClassGroup.mk_mk0 _ I⟩
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.ringEquivOfRingEquiv_coeIdeal, hI]

/-- For `σ` of finite order, a fixed invertible fractional ideal `J` has the class of a fixed ideal
of `R`: multiply `J` by the product of the conjugates of a denominator. -/
private theorem exists_ideal_map_eq_self {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {σ : R ≃+* R} (hσ : IsOfFinOrder σ) {J : (FractionalIdeal R⁰ K)ˣ}
    (hJ : FractionalIdeal.ringEquivOfRingEquiv K K σ (J : FractionalIdeal R⁰ K) = J) :
    ∃ I : (Ideal R)⁰, Ideal.map (σ : R →+* R) (I : Ideal R) = I ∧
      ClassGroup.mk0 I = ClassGroup.mk K J := by
  have : Finite (Subgroup.zpowers σ) := finite_zpowers.2 hσ
  cases nonempty_fintype (Subgroup.zpowers σ)
  set a : R := ((J : FractionalIdeal R⁰ K).den : R)
  obtain ⟨b, hb⟩ : a ∣ TauCeti.orbitProd (Subgroup.zpowers σ) a := by
    rw [TauCeti.orbitProd_def]
    simpa only [one_smul] using
      Finset.dvd_prod_of_mem (fun g : Subgroup.zpowers σ => g • a) (Finset.mem_univ 1)
  have hfix : σ (b * a) = b * a := by
    rw [mul_comm, ← hb]
    rw [← RingAut.smul_def, ← Subgroup.mk_smul σ (Subgroup.mem_zpowers σ)]
    exact TauCeti.smul_orbitProd _ _ a
  have hne : b * a ≠ 0 := by
    rw [mul_comm, ← hb, TauCeti.orbitProd_def]
    exact Finset.prod_ne_zero_iff.2 fun g _ =>
      (smul_ne_zero_iff_ne g).2 (nonZeroDivisors.coe_ne_zero _)
  let u : Kˣ := Units.mk0 (algebraMap R K (b * a))
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hne)
  let I : Ideal R := Ideal.span {b} * (J : FractionalIdeal R⁰ K).num
  have hI : ((toPrincipalIdeal R K u * J : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      I := by
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.den_mul_self_eq_num',
      ← mul_assoc, ← map_mul, ← map_mul]
    simp only [u, a, Units.val_mk0]
  have hI0 : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.2 fun h0 =>
    (toPrincipalIdeal R K u * J).ne_zero (by rw [hI, h0]; simp)
  have hu : IsFractionRing.ringEquivOfRingEquiv σ (u : K) = (u : K) := by
    simp only [u, Units.val_mk0, IsFractionRing.ringEquivOfRingEquiv_algebraMap, hfix]
  refine ⟨⟨I, hI0⟩, (FractionalIdeal.coeIdeal_inj (K := K)).1 ?_, ?_⟩
  · rw [← FractionalIdeal.ringEquivOfRingEquiv_coeIdeal K K, ← hI, Units.val_mul, map_mul, hJ,
      coe_toPrincipalIdeal, FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, hu]
  · have : FractionalIdeal.mk0 K ⟨I, hI0⟩ = toPrincipalIdeal R K u * J :=
      Units.ext (by rw [FractionalIdeal.coe_mk0, hI])
    rw [← ClassGroup.mk_mk0 K, this, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]

/-- For a ring automorphism `σ` of finite order, a class is strongly ambiguous exactly when it is
the class of a nonzero ideal `I` of `R` with `σ I = I`. -/
theorem mem_stronglyAmbiguousSubgroup_iff_exists_ideal {σ : R ≃+* R}
    (hσ : IsOfFinOrder σ) {C : ClassGroup R} :
    C ∈ stronglyAmbiguousSubgroup σ ↔ ∃ I : (Ideal R)⁰,
      Ideal.map (σ : R →+* R) (I : Ideal R) = I ∧ ClassGroup.mk0 I = C := by
  rw [mem_stronglyAmbiguousSubgroup (K := FractionRing R)]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact exists_ideal_map_eq_self hσ hJ
  · rintro ⟨I, hI, rfl⟩
    exact (mem_stronglyAmbiguousSubgroup (K := FractionRing R)).1
      (mk0_mem_stronglyAmbiguousSubgroup I hI)

end Dedekind

end ClassGroup
