/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Detecting Galois extensions by primes of residue degree one

In a Galois closure with group `G`, let `S` fix the field in question. At an unramified
prime, residue degree one below a chosen prime is equivalent to its Frobenius belonging
to `S`. Chebotarev realizes every conjugacy class away from any finite set. Thus, if one
degree-one prime forces every prime in the same fibre to have degree one, `S` contains
every conjugate of each of its elements and the field is Galois.

## Provenance

* Xiangmiao Yin, [Cox, Theorem 11.1, splitting criteria](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Splitting.lean#L517-L522).
  The Frobenius interpretation of degree-one primes is also used there. The criterion for
  normality proved here uses a fixed field in a Galois closure.
-/

public section

open Filter IntermediateField IsDedekindDomain NumberField.Chebotarev
open scoped NumberField

namespace NumberField

private theorem normal_of_eventually_inertiaDeg_eq_one_imp_forall_fixedField {K N : Type*} [Field K]
    [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (S : Subgroup Gal(N/K))
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P ∈ v.asIdeal.primesOver (𝓞 (fixedField S)),
      ∀ P' ∈ v.asIdeal.primesOver (𝓞 (fixedField S)),
        P.inertiaDeg (𝓞 K) = 1 → P'.inertiaDeg (𝓞 K) = 1) : S.Normal := by
  have : CharZero K := (algebraMap K N).charZero
  have : NumberField K := NumberField.of_tower ℚ N K
  constructor
  intro σ hσ γ
  have hC := (infinite_frobeniusPrimeSet K N (ConjClasses.mk σ)).frequently_cofinite
  obtain ⟨v, hv, hdeg⟩ := (hC.and_eventually h).exists
  have hv' : v ∈ frobeniusPrimeSet K N (ConjClasses.mk (γ * σ * γ⁻¹)) := by
    rwa [← ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨γ, rfl⟩ :
      IsConj σ (γ * σ * γ⁻¹))]
  obtain ⟨⟨Q, hQ, hQv⟩, hF⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  obtain ⟨⟨Q', hQ', hQv'⟩, hF'⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv'
  have := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
  have := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q'
  have := (fixedField S).isScalarTower_mid'
  apply (Ideal.inertiaDeg_under_fixedField_eq_one_iff Q' S hF').mp
  exact hdeg _ ⟨inferInstance, inferInstance⟩ _ ⟨inferInstance, inferInstance⟩
    ((Ideal.inertiaDeg_under_fixedField_eq_one_iff Q S hF).mpr hσ)

/-- A number field extension is Galois if, outside finitely many base primes, having one
degree-one prime forces all primes over that base prime to have residue degree one. -/
theorem isGalois_of_eventually_inertiaDeg_eq_one_imp_forall {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L]
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P ∈ v.asIdeal.primesOver (𝓞 L),
      ∀ P' ∈ v.asIdeal.primesOver (𝓞 L), P.inertiaDeg (𝓞 K) = 1 → P'.inertiaDeg (𝓞 K) = 1) :
    IsGalois K L := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  let N := normalClosure K L (AlgebraicClosure K)
  have : NumberField N := NumberField.of_module_finite K N
  let f := (normalClosure.algHomEquiv K L (AlgebraicClosure K)).symm
    (IsAlgClosed.lift : L →ₐ[K] AlgebraicClosure K)
  obtain ⟨S, hS⟩ : ∃ S, fixedField S = f.fieldRange :=
    ⟨_, IsGalois.fixedField_fixingSubgroup _⟩
  let e := f.equivFieldRange.trans (equivOfEq hS.symm)
  suffices S.Normal by exact IsGalois.of_algEquiv e.symm
  apply normal_of_eventually_inertiaDeg_eq_one_imp_forall_fixedField
  filter_upwards [h] with v hv
  intro P hP P' hP'
  let g := RingOfIntegers.mapAlgEquiv e.symm
  have hmap (I : Ideal (𝓞 (fixedField S))) (hi : I ∈ v.asIdeal.primesOver _) :
      I.map g ∈ v.asIdeal.primesOver (𝓞 L) := by
    have := hi.1
    have := hi.2
    exact ⟨Ideal.map_isPrime_of_equiv g.toRingEquiv, inferInstance⟩
  simpa only [Ideal.inertiaDeg_map_algEquiv] using hv _ (hmap P hP) _ (hmap P' hP')

end NumberField
