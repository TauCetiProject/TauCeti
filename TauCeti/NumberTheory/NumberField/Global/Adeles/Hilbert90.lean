/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.Hilbert90
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# Hilbert's Theorem 90 for finite ideles along a single automorphism

Let `L` be a number field, `σ : L ≃+* L` a ring automorphism of `L`, and `u` a finite adele of `L`
whose norm `∏ i ∈ Finset.range (orderOf σ), σ^i u` is `1`. Then `u * σ c = c` for some invertible
finite adele `c` (`RingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq`, and its specialization
`AlgEquiv.exists_isUnit_mul_finiteAdeleGaloisAction_eq` for `σ : L ≃ₐ[K] L`).

The proof reduces to `Type` via `Shrink.ringEquiv`, observes that `u` is a unit from the `i = 0`
factor of the norm product, lifts to the full idele group over the fixed field of `σ`, applies
cyclic idele Hilbert 90 (`TauCeti.GlobalNumberFields.ideleNormMap_eq_one_iff_exists_div_smul`),
and projects back to the finite ideles.

## Main results

* `RingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq`: Hilbert's Theorem 90 for finite ideles of a
  number field along a single ring automorphism.
* `AlgEquiv.exists_isUnit_mul_finiteAdeleGaloisAction_eq`: specialization for an algebra
  automorphism `σ : L ≃ₐ[K] L` acting via `finiteAdeleGaloisAction`.

## Provenance

Adapted from `New.hilbert90_finite_idele` in
`grh/src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace RingEquiv

/-- Universe-`0` case of `exists_isUnit_mul_finiteAdeleEquiv_eq`, proved via cyclic idele
Hilbert 90 over the fixed field of `σ`. -/
private theorem exists_isUnit_mul_finiteAdeleEquiv_eq_zero {L : Type} [Field L] [NumberField L]
    (σ : L ≃+* L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, IsUnit c ∧ u * finiteAdeleEquiv L L σ c = c := by
  classical
  have hord_rat : orderOf σ = orderOf σ.toRatAlgEquiv := by
    rw [← AlgEquiv.orderOf_toRingEquiv σ.toRatAlgEquiv, RingEquiv.toRingEquiv_toRatAlgEquiv]
  have hu_unit : IsUnit u := isUnit_of_dvd_one <| by
    rw [← hu]; convert Finset.dvd_prod_of_mem _
      (Finset.mem_range.mpr (hord_rat ▸ (isOfFinOrder_of_finite σ.toRatAlgEquiv).orderOf_pos))
    exact (RingEquiv.congr_fun (finiteAdeleEquiv_refl L) u).symm
  let H : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers σ.toRatAlgEquiv
  let K : IntermediateField ℚ L := IntermediateField.fixedField H
  have : NumberField K := NumberField.of_intermediateField K
  have : IsGalois K L := IsGalois.of_fixed_field L H
  let g : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := σ) fun x ↦
    x.property ⟨σ.toRatAlgEquiv, Subgroup.mem_zpowers _⟩
  have hg_eq : g.toRingEquiv = σ := rfl
  have hg : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers g := fun τ ↦ by
    have hτ : τ.restrictScalars ℚ ∈ H :=
      (IntermediateField.fixingSubgroup_fixedField H) ▸ fun x ↦ τ.commutes x
    obtain ⟨n, hn⟩ := hτ; refine ⟨n, AlgEquiv.restrictScalars_injective ℚ ?_⟩
    have hg_rat : AlgEquiv.restrictScalarsHom ℚ g = σ.toRatAlgEquiv := rfl
    rw [← AlgEquiv.restrictScalarsHom_apply, map_zpow, hg_rat]; exact hn
  let x : IdeleGroup (𝓞 L) L := IdeleGroup.ofFiniteIdele (𝓞 L) L hu_unit.unit
  have hx : ideleNormMap K L x = 1 := by
    apply ideleExtension_injective K L; rw [ideleExtension_ideleNormMap, map_one]
    let eG : Fin (orderOf g) ≃ Gal(L/K) := (finEquivZPowers (isOfFinOrder_of_finite g)).trans
      (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun τ ↦ ⟨⟨τ, hg τ⟩, rfl⟩⟩)
    rw [← Fintype.prod_equiv eG (fun i : Fin (orderOf g) ↦ (g ^ (i : ℕ)) • x) _
        (fun _ ↦ idele_smul_def _ _),
      Fin.prod_univ_eq_prod_range (fun i ↦ (g ^ i) • x)]
    have hstep (i : ℕ) : (g ^ i) • x = IdeleGroup.ofFiniteIdele (𝓞 L) L
        (Units.map (finiteAdeleGaloisAction K L (g ^ i) : _ →* _) hu_unit.unit) :=
      (ofFiniteIdele_map_finiteAdeleGaloisAction (g ^ i) hu_unit.unit).symm
    simp_rw [hstep, ← map_prod]
    have hprod : ∏ i ∈ Finset.range (orderOf g), Units.map (finiteAdeleGaloisAction K L (g ^ i) :
        FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) hu_unit.unit = 1 := Units.ext <| by
      rw [← Units.coeHom_apply, map_prod (Units.coeHom (FiniteAdeleRing (𝓞 L) L))]
      simpa only [Units.coeHom_apply, Units.coe_map, MonoidHom.coe_ofClass,
        finiteAdeleGaloisAction_apply, AlgEquiv.toRingEquiv_pow, hg_eq,
        (AlgEquiv.orderOf_toRingEquiv g).symm, IsUnit.unit_spec, Units.val_one] using hu
    rw [hprod, map_one]
  obtain ⟨y, hy⟩ := (ideleNormMap_eq_one_iff_exists_div_smul hg x).mp hx
  have hy' := congrArg (IdeleGroup.toFiniteIdele (𝓞 L) L) hy
  simp only [x, map_div, toFiniteIdele_smul, IdeleGroup.toFiniteIdele_ofFiniteIdele] at hy'
  refine ⟨IdeleGroup.toFiniteIdele (𝓞 L) L y, (IdeleGroup.toFiniteIdele (𝓞 L) L y).isUnit, ?_⟩
  simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
    hg_eq, IsUnit.unit_spec] using congrArg Units.val (eq_mul_of_div_eq hy').symm

/-- **Hilbert's Theorem 90 for finite ideles along a single automorphism.** If `L` is a number
field, `σ : L ≃+* L`, and `∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1`,
then `u * σ c = c` for some invertible finite adele `c`. -/
theorem exists_isUnit_mul_finiteAdeleEquiv_eq {L : Type*} [Field L] [NumberField L]
    (σ : L ≃+* L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, IsUnit c ∧ u * finiteAdeleEquiv L L σ c = c := by
  have : Small.{0} L := Module.Finite.small.{0} ℚ L
  let L₀ : Type := Shrink.{0} L; let e : L₀ ≃+* L := Shrink.ringEquiv L
  have : NumberField L₀ := .of_ringEquiv L L₀ e.symm
  let σ₀ : L₀ ≃+* L₀ := (e.trans σ).trans e.symm
  let u₀ : FiniteAdeleRing (𝓞 L₀) L₀ := finiteAdeleEquiv L L₀ e.symm u
  have hσ₀_pow (i : ℕ) : (e.trans (σ ^ i)).trans e.symm = σ₀ ^ i := by
    induction i with
    | zero => ext x; simp
    | succ i ih => rw [pow_succ', pow_succ', ← ih]; ext x; simp [σ₀]
  have hord : orderOf σ₀ = orderOf σ := orderOf_eq_orderOf_iff.mpr fun n ↦ by
    rw [← hσ₀_pow n]; constructor <;> intro h <;> ext x
    · simpa [RingEquiv.trans_apply] using congrArg e (RingEquiv.congr_fun h (e.symm x))
    · simpa [RingEquiv.trans_apply] using congrArg e.symm (RingEquiv.congr_fun h (e x))
  have hu₀ : ∏ i ∈ Finset.range (orderOf σ₀), finiteAdeleEquiv L₀ L₀ (σ₀ ^ i) u₀ = 1 := by
    rw [hord, ← map_one (finiteAdeleEquiv L L₀ e.symm), ← hu, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [u₀, ← hσ₀_pow i, ← finiteAdeleEquiv_trans, RingEquiv.trans_apply,
      ← finiteAdeleEquiv_symm, RingEquiv.apply_symm_apply]
  obtain ⟨c₀, hc₀_unit, hc₀⟩ := exists_isUnit_mul_finiteAdeleEquiv_eq_zero σ₀ hu₀
  refine ⟨finiteAdeleEquiv L₀ L e c₀, hc₀_unit.map (finiteAdeleEquiv L₀ L e), ?_⟩
  have hmap := congrArg (finiteAdeleEquiv L₀ L e) hc₀
  rw [map_mul] at hmap
  simpa only [u₀, σ₀, ← finiteAdeleEquiv_trans, RingEquiv.trans_apply, ← finiteAdeleEquiv_symm,
    RingEquiv.apply_symm_apply] using hmap

end RingEquiv

namespace AlgEquiv

/-- Specialization of `RingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq` to `σ : L ≃ₐ[K] L` acting
via `finiteAdeleGaloisAction`. -/
theorem exists_isUnit_mul_finiteAdeleGaloisAction_eq {K L : Type*} [Field K] [Field L]
    [NumberField L] [Algebra K L] (σ : L ≃ₐ[K] L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleGaloisAction K L (σ ^ i) u = 1) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, IsUnit c ∧ u * finiteAdeleGaloisAction K L σ c = c := by
  simpa only [finiteAdeleGaloisAction_apply] using
    σ.toRingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq (u := u) (by
      simpa only [AlgEquiv.orderOf_toRingEquiv, ← AlgEquiv.toRingEquiv_pow,
        ← finiteAdeleGaloisAction_apply] using hu)

end AlgEquiv
