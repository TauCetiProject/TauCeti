/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassGroup.Equiv

import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Ambiguous ideal classes

For a ring automorphism `σ` of a domain `R`, an ideal class is *ambiguous* if `σ` fixes it, and
*strongly ambiguous* if it is the class of an invertible fractional ideal fixed by `σ`. If `σ` has
finite order, the fixed fractional ideal can be replaced by a fixed ideal of `R`.

## Main definitions

* `ClassGroup.ambiguousSubgroup`: the ambiguous ideal classes.
* `ClassGroup.stronglyAmbiguousSubgroup`: the strongly ambiguous ideal classes.

## Main results

* `ClassGroup.stronglyAmbiguousSubgroup_le`: strongly ambiguous classes are ambiguous.
* `ClassGroup.mem_stronglyAmbiguousSubgroup_iff_exists_ideal`: for `σ` of finite order, the
  description by fixed ideals.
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

/-- A fixed invertible fractional ideal can be moved to any other fraction field. -/
private theorem exists_fixed_mk_eq (K₁ K₂ : Type*) [Field K₁] [Field K₂] [Algebra R K₁]
    [Algebra R K₂] [IsFractionRing R K₁] [IsFractionRing R K₂] {σ : R ≃+* R}
    (J : (FractionalIdeal R⁰ K₁)ˣ)
    (hJ : Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K₁ K₁ σ).toMulEquiv J = J) :
    ∃ J' : (FractionalIdeal R⁰ K₂)ˣ,
      Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K₂ K₂ σ).toMulEquiv J' = J' ∧
        ClassGroup.mk K₂ J' = ClassGroup.mk K₁ J := by
  refine ⟨Units.mapEquiv (FractionalIdeal.canonicalEquiv R⁰ K₁ K₂).toMulEquiv J,
    Units.ext ?_, ClassGroup.mk_canonicalEquiv K₁ K₂ J⟩
  have hJ' := congrArg Units.val hJ
  simp only [Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv,
    FractionalIdeal.canonicalEquiv_eq_ringEquivOfRingEquiv] at hJ' ⊢
  conv_rhs => rw [← hJ']
  have hσ : (RingEquiv.refl R).trans σ = σ.trans (RingEquiv.refl R) := by ext; rfl
  rw [← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K₁ K₂ K₂,
    ← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K₁ K₁ K₂, hσ]

/-- A class is strongly ambiguous exactly when it is the class of a fixed invertible fractional
ideal. Any fraction field of `R` can be used. -/
theorem mem_stronglyAmbiguousSubgroup {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {σ : R ≃+* R} {C : ClassGroup R} :
    C ∈ stronglyAmbiguousSubgroup σ ↔ ∃ J : (FractionalIdeal R⁰ K)ˣ,
      Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K σ).toMulEquiv J = J ∧
        ClassGroup.mk K J = C := by
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact exists_fixed_mk_eq _ K J hJ
  · rintro ⟨J, hJ, rfl⟩
    exact exists_fixed_mk_eq K (FractionRing R) J hJ

/-- Strongly ambiguous ideal classes are ambiguous. -/
theorem stronglyAmbiguousSubgroup_le (σ : R ≃+* R) :
    stronglyAmbiguousSubgroup σ ≤ ambiguousSubgroup σ := by
  intro C hC
  obtain ⟨J, hJ, rfl⟩ := (mem_stronglyAmbiguousSubgroup (K := FractionRing R)).1 hC
  rw [mem_ambiguousSubgroup, ClassGroup.mulEquiv_mk (FractionRing R), hJ]

end Domain

section Dedekind

variable [IsDedekindDomain R]

/-- For `σ` of finite order, a fixed invertible fractional ideal `J` has the class of a fixed ideal
of `R`: multiply `J` by the product of the conjugates of a denominator. -/
private theorem exists_ideal_map_eq_self {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {σ : R ≃+* R} (hσ : IsOfFinOrder σ) {J : (FractionalIdeal R⁰ K)ˣ}
    (hJ : Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K σ).toMulEquiv J = J) :
    ∃ I : (Ideal R)⁰, Ideal.map (σ : R →+* R) (I : Ideal R) = I ∧
      ClassGroup.mk0 I = ClassGroup.mk K J := by
  have : Finite (Subgroup.zpowers σ) := finite_zpowers.2 hσ
  cases nonempty_fintype (Subgroup.zpowers σ)
  set a : R := ((J : FractionalIdeal R⁰ K).den : R)
  obtain ⟨b, hb⟩ : a ∣ ∏ g : Subgroup.zpowers σ, g • a := by
    simpa only [one_smul] using
      Finset.dvd_prod_of_mem (fun g : Subgroup.zpowers σ => g • a) (Finset.mem_univ 1)
  have hfix : σ (b * a) = b * a := by
    rw [mul_comm, ← hb]
    exact Finset.smul_prod_perm a (⟨σ, Subgroup.mem_zpowers σ⟩ : Subgroup.zpowers σ)
  have hne : b * a ≠ 0 := by
    rw [mul_comm, ← hb]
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
    rfl
  have hI0 : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.2 fun h0 =>
    (toPrincipalIdeal R K u * J).ne_zero (by rw [hI, h0]; simp)
  have hu : Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv σ).toMulEquiv u = u :=
    Units.ext <| (IsFractionRing.ringEquivOfRingEquiv_algebraMap σ _).trans
      (congrArg (algebraMap R K) hfix)
  have hfixI : Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K σ).toMulEquiv
      (toPrincipalIdeal R K u * J) = toPrincipalIdeal R K u * J := by
    rw [map_mul, FractionalIdeal.ringEquivOfRingEquiv_toPrincipalIdeal K, hu, hJ]
  refine ⟨⟨I, hI0⟩, FractionalIdeal.coeIdeal_injective (K := K) ?_, ?_⟩
  · simpa only [Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, hI,
      FractionalIdeal.ringEquivOfRingEquiv_coeIdeal] using congrArg Units.val hfixI
  · rw [← ClassGroup.mk_mk0 K]
    refine mk_eq_mk_iff_exists_mul_toPrincipalIdeal.2 ⟨u⁻¹, ?_⟩
    have : FractionalIdeal.mk0 K ⟨I, hI0⟩ = toPrincipalIdeal R K u * J := Units.ext hI.symm
    rw [this, map_inv, mul_comm, inv_mul_cancel_left]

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
    refine ⟨FractionalIdeal.mk0 _ I, Units.ext ?_, ClassGroup.mk_mk0 _ I⟩
    simp [FractionalIdeal.ringEquivOfRingEquiv_coeIdeal, hI]

end Dedekind

end ClassGroup
