/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import Mathlib.Algebra.Field.Shrink
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Algebra.Hom.Rat
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Group.Hom.TwistedNorm
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.RepNorm
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule
import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# Hilbert 90 on norm-one ideles

For a cyclic extension of number fields with generator `σ`, a relative norm-one idele is
`y / σ(y)` for some idele `y`. This is the elementwise form of the vanishing of `H¹` for ideles.
We use the same cyclic cohomology comparison as Mathlib's field-level
`groupCohomology.Hilbert90.exists_div_of_norm_eq_one`.

For finite ideles, lifting via `IdeleGroup.ofFiniteIdele` and projecting back gives the
single-automorphism form (`RingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq` and
`AlgEquiv.exists_finiteIdele_div_map_finiteAdeleGaloisAction_eq_iff_prod_range_orderOf`, adapted
from `New.hilbert90_finite_idele` in `grh/src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` of
[lsernau/grh-lean][short-proof], Apache 2.0, Copyright 2026 Anthropic, PBC). The quadratic
specializations (`exists_idele_div_smul_eq_iff` and
`exists_finiteIdele_div_map_finiteAdeleGaloisAction_eq_iff`) correspond to `New.divStar_surjective`
in `grh/src/Lib/ClassField/HeckeCharacter/Basic.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain NumberField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

open ClassFieldTheory

/-- Hilbert 90 for a cyclic extension of number fields: an idele has relative norm one if and
only if it is the quotient of an idele by its translate under a generator. -/
theorem ideleNormMap_eq_one_iff_exists_div_smul {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] {σ : Gal(L/K)}
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (x : IdeleGroup (𝓞 L) L) :
    ideleNormMap K L x = 1 ↔ ∃ y : IdeleGroup (𝓞 L) L, y / (σ • y) = x := by
  classical
  constructor
  · intro hx
    let a : idelesRep K L := Rep.toAdditive.symm (Additive.ofMul x)
    have ha : (idelesRep K L).norm.asHom.hom a = 0 := by
      apply Rep.toAdditive.injective
      rw [idelesRep_norm_apply, map_zero]
      simp only [a, AddEquiv.apply_symm_apply, toMul_ofMul, hx, map_one]
      rfl
    let : IsCyclic Gal(L/K) := ⟨⟨σ, hσ⟩⟩
    let := IsCyclic.commGroup (α := Gal(L/K))
    let a' : LinearMap.ker (idelesRep K L).norm.asHom.hom.toLinearMap :=
      ⟨a, LinearMap.mem_ker.mpr ha⟩
    obtain ⟨b, hb⟩ :=
      (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff (idelesRep K L) σ hσ 1 odd_one a').mp
        (Subsingleton.elim _ _)
    -- Read the additive coboundary `σ b - b` in the multiplicative idele group.
    have hb' : (idelesRep K L).ρ σ b - b = a := by
      simpa only [Rep.sub_hom, Rep.hom_id, Representation.IntertwiningMap.sub_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_id, LinearMap.sub_apply,
        Representation.IntertwiningMap.coe_toLinearMap, Rep.applyAsHom_apply,
        LinearMap.id_coe, id_eq] using hb
    have hact : (Rep.toAdditive ((idelesRep K L).ρ σ b)).toMul = σ • (Rep.toAdditive b).toMul := by
      rw [idelesRep_ρ_apply, idele_smul_def]
      -- `Rep.toAdditive` identifies the representation carrier with the additive ideles.
      exact Units.ext (adeleGaloisAction_apply K L σ _).symm
    have h : (σ • (Rep.toAdditive b).toMul) / (Rep.toAdditive b).toMul = x := by
      simpa only [map_sub, toMul_sub, hact, a, AddEquiv.apply_symm_apply, toMul_ofMul] using
        congrArg (fun c : idelesRep K L ↦ (Rep.toAdditive c).toMul) hb'
    refine ⟨(Rep.toAdditive b).toMul⁻¹, ?_⟩
    simpa only [smul_inv', inv_div_inv] using h
  · rintro ⟨y, rfl⟩
    rw [map_div, ideleNormMap_smul, div_self']

/-- For a quadratic extension, the adelic norm-one torus is the image of `y ↦ y / (g • y)`
on ideles, where `g` is the nonidentity automorphism. -/
theorem exists_idele_div_smul_eq_iff {K L : Type} [Field K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] {g : L ≃ₐ[K] L}
    (hg : g ≠ 1) (x : IdeleGroup (𝓞 L) L) :
    (∃ y : IdeleGroup (𝓞 L) L, y / (g • y) = x) ↔ x * (g • x) = 1 := by
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  rw [← ideleNormMap_eq_one_iff_mul_smul_eq_one hg x]
  refine (ideleNormMap_eq_one_iff_exists_div_smul (σ := g) ?_ x).symm
  intro σ
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hg σ with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

/-- For a cyclic extension of number fields with generator `σ`, a finite idele whose Galois
conjugate product is `1` has the form `y / σ(y)`. -/
private theorem exists_finiteIdele_div_map_finiteAdeleGaloisAction_of_prod_eq_one {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {σ : Gal(L/K)} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {x : (FiniteAdeleRing (𝓞 L) L)ˣ}
    (hx : ∏ τ : Gal(L/K), Units.map (finiteAdeleGaloisAction K L τ :
      FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) x = 1) :
    ∃ y, y / Units.map (finiteAdeleGaloisAction K L σ : _ →* _) y = x := by
  have hnorm : ideleNormMap K L (IdeleGroup.ofFiniteIdele (𝓞 L) L x) = 1 :=
    (ideleNormMap_ofFiniteIdele_eq_one_iff K L x).mpr hx
  obtain ⟨y, hy⟩ := (ideleNormMap_eq_one_iff_exists_div_smul hσ _).mp hnorm
  refine ⟨IdeleGroup.toFiniteIdele (𝓞 L) L y, ?_⟩
  simpa only [map_div, toFiniteIdele_smul, IdeleGroup.toFiniteIdele_ofFiniteIdele] using
    congrArg (IdeleGroup.toFiniteIdele (𝓞 L) L) hy

/-- The twisted norm product of a finite idele over `Finset.range (orderOf σ)` equals `1` in the
finite idele group iff the corresponding product equals `1` in the finite adele ring. -/
private theorem prod_range_units_map_finiteAdeleGaloisAction_eq_one_iff {K L : Type*}
    [Field K] [Field L] [NumberField L] [Algebra K L] (σ : L ≃ₐ[K] L)
    (x : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    ∏ i ∈ Finset.range (orderOf σ),
        Units.map (finiteAdeleGaloisAction K L (σ ^ i) :
          FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) x = 1 ↔
      ∏ i ∈ Finset.range (orderOf σ.toRingEquiv),
        finiteAdeleEquiv L L (σ.toRingEquiv ^ i) (x : FiniteAdeleRing (𝓞 L) L) = 1 := by
  rw [Units.ext_iff, Units.coe_prod, Units.val_one]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
    AlgEquiv.toRingEquiv_pow, AlgEquiv.orderOf_toRingEquiv]

end TauCeti.GlobalNumberFields

namespace RingEquiv

open TauCeti.GlobalNumberFields

/-- Universe-`0` case of `exists_isUnit_mul_finiteAdeleEquiv_eq`, proved via cyclic finite-idele
Hilbert 90 over the fixed field of `σ`. -/
private theorem exists_isUnit_mul_finiteAdeleEquiv_eq_aux {L : Type} [Field L] [NumberField L]
    (σ : L ≃+* L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, IsUnit c ∧ u * finiteAdeleEquiv L L σ c = c := by
  classical
  have hu_unit : IsUnit u := by
    have hprod_unit : IsUnit (∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u) := by
      rw [hu]; exact isUnit_one
    have h0 := (IsUnit.prod_iff.mp hprod_unit) 0 (Finset.mem_range.mpr
      (RingEquiv.orderOf_toRatAlgEquiv σ ▸ (isOfFinOrder_of_finite σ.toRatAlgEquiv).orderOf_pos))
    simpa only [pow_zero, RingAut.one_eq_refl, finiteAdeleEquiv_refl, RingEquiv.refl_apply] using h0
  let K : IntermediateField ℚ L := IntermediateField.fixedField (Subgroup.zpowers σ.toRatAlgEquiv)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsGalois K L := IsGalois.of_fixed_field L (Subgroup.zpowers σ.toRatAlgEquiv)
  let g : Gal(L/K) := σ.toRatAlgEquiv.toFixedFieldAlgEquiv
  have hg_eq : g.toRingEquiv = σ := RingEquiv.ext fun x ↦ by
    rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.toFixedFieldAlgEquiv_apply, RingEquiv.coe_toRatAlgEquiv]
  have hg : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers g := fun τ ↦ by
    rw [AlgEquiv.zpowers_toFixedFieldAlgEquiv_eq_top]; trivial
  have hnorm : ∏ τ : Gal(L/K), Units.map (finiteAdeleGaloisAction K L τ :
      FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) hu_unit.unit = 1 := by
    rw [← TauCeti.prod_range_orderOf_eq_prod g hg,
      prod_range_units_map_finiteAdeleGaloisAction_eq_one_iff]
    simpa only [hg_eq, IsUnit.unit_spec] using hu
  obtain ⟨y, hy⟩ := exists_finiteIdele_div_map_finiteAdeleGaloisAction_of_prod_eq_one hg hnorm
  refine ⟨y, y.isUnit, ?_⟩
  simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
    hg_eq, IsUnit.unit_spec] using congrArg Units.val (eq_mul_of_div_eq hy).symm

/-- **Hilbert's Theorem 90 for finite ideles along a single automorphism.** If `L` is a number
field, `σ : L ≃+* L`, and `∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1`,
then `u * σ c = c` for some invertible finite adele `c`. Adapted from `New.hilbert90_finite_idele`
in `grh/src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_isUnit_mul_finiteAdeleEquiv_eq {L : Type*} [Field L] [NumberField L]
    (σ : L ≃+* L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, IsUnit c ∧ u * finiteAdeleEquiv L L σ c = c := by
  -- `ideleNormMap_eq_one_iff_exists_div_smul` (and `exists_isUnit_mul_finiteAdeleEquiv_eq_aux`)
  -- require `L : Type`, so we transport `σ` and `u` along `Shrink.ringEquiv L` to `L₀ : Type`,
  -- apply the `Type`-level lemma, and transport the witness back to `L`.
  have : Small.{0} L := Module.Finite.small.{0} ℚ L
  let L₀ : Type := Shrink.{0} L; let e : L₀ ≃+* L := Shrink.ringEquiv L
  have : NumberField L₀ := .of_ringEquiv L L₀ e.symm
  let conj : (L ≃ₐ[ℚ] L) ≃* (L₀ ≃ₐ[ℚ] L₀) := e.toRatAlgEquiv.symm.autCongr
  let σ₀ : L₀ ≃+* L₀ := (conj σ.toRatAlgEquiv).toRingEquiv
  let u₀ : FiniteAdeleRing (𝓞 L₀) L₀ := finiteAdeleEquiv L L₀ e.symm u
  have hring : e.symm.trans σ₀ = σ.trans e.symm := RingEquiv.ext fun x ↦ by
    simp only [σ₀, conj, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.autCongr_apply,
      AlgEquiv.trans_apply, RingEquiv.symm_toRatAlgEquiv, RingEquiv.symm_symm,
      RingEquiv.coe_toRatAlgEquiv, RingEquiv.apply_symm_apply]
  have hcomm (a : FiniteAdeleRing (𝓞 L) L) :
      finiteAdeleEquiv L₀ L₀ σ₀ (finiteAdeleEquiv L L₀ e.symm a) =
        finiteAdeleEquiv L L₀ e.symm (finiteAdeleEquiv L L σ a) := by
    rw [← RingEquiv.trans_apply, finiteAdeleEquiv_trans, hring, ← finiteAdeleEquiv_trans,
      RingEquiv.trans_apply]
  have hord : orderOf σ₀ = orderOf σ := by
    rw [AlgEquiv.orderOf_toRingEquiv, MulEquiv.orderOf_eq, RingEquiv.orderOf_toRatAlgEquiv]
  have hu₀ : ∏ i ∈ Finset.range (orderOf σ₀), finiteAdeleEquiv L₀ L₀ (σ₀ ^ i) u₀ = 1 := by
    have htn := MonoidHom.map_twistedNorm (MonoidHom.ofClass (finiteAdeleEquiv L L₀ e.symm))
      (τ := MonoidHom.ofClass (finiteAdeleEquiv L L σ))
      (τ' := MonoidHom.ofClass (finiteAdeleEquiv L₀ L₀ σ₀))
      (fun a ↦ (hcomm a).symm) (orderOf σ) u
    rw [MonoidHom.twistedNorm_eq_prod_iterate, MonoidHom.twistedNorm_eq_prod_iterate] at htn
    simp only [MonoidHom.coe_ofClass, ← RingAut.coe_pow, finiteAdeleEquiv_pow] at htn
    rw [hord, ← htn, hu, map_one]
  obtain ⟨c₀, hc₀_unit, hc₀⟩ := exists_isUnit_mul_finiteAdeleEquiv_eq_aux σ₀ hu₀
  refine ⟨finiteAdeleEquiv L₀ L e c₀, hc₀_unit.map (finiteAdeleEquiv L₀ L e), ?_⟩
  have hstep := congrArg (finiteAdeleEquiv L₀ L e) (hcomm (finiteAdeleEquiv L₀ L e c₀))
  simp only [← finiteAdeleEquiv_symm, RingEquiv.apply_symm_apply,
    RingEquiv.symm_apply_apply] at hstep
  have hmap := congrArg (finiteAdeleEquiv L₀ L e) hc₀
  simp only [u₀, map_mul, ← finiteAdeleEquiv_symm, RingEquiv.apply_symm_apply, hstep] at hmap
  exact hmap

end RingEquiv

namespace AlgEquiv

open TauCeti.GlobalNumberFields

/-- The Galois action of `σ ^ i` on bundled finite ideles equals the `i`-th iterate of the action
of `σ`. -/
private theorem units_map_finiteAdeleGaloisAction_pow {K L : Type*} [Field K] [Field L]
    [NumberField L] [Algebra K L] (σ : L ≃ₐ[K] L) (i : ℕ) (z : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    Units.map (finiteAdeleGaloisAction K L (σ ^ i) :
        FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) z =
      (Units.map (finiteAdeleGaloisAction K L σ :
        FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L))^[i] z := by
  apply Units.ext
  have hsc : Function.Semiconj Units.val
      (Units.map (finiteAdeleGaloisAction K L σ :
        FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L))
      (finiteAdeleGaloisAction K L σ) :=
    fun u ↦ by simp only [Units.coe_map, MonoidHom.coe_ofClass]
  rw [Units.coe_map, MonoidHom.coe_ofClass, map_pow, RingAut.coe_pow, ← hsc.iterate_right i]

/-- **Cyclic Hilbert's Theorem 90 on bundled finite ideles.** For any algebra automorphism
`σ : L ≃ₐ[K] L` of a number field `L`, a finite idele `x` is of the form `y / σ(y)` if and only if
its twisted norm product over `Finset.range (orderOf σ)` is `1`. -/
theorem exists_finiteIdele_div_map_finiteAdeleGaloisAction_eq_iff_prod_range_orderOf {K L : Type*}
    [Field K] [Field L] [NumberField L] [Algebra K L] (σ : L ≃ₐ[K] L)
    (x : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    (∃ y, y / Units.map (finiteAdeleGaloisAction K L σ : _ →* _) y = x) ↔
      ∏ i ∈ Finset.range (orderOf σ),
        Units.map (finiteAdeleGaloisAction K L (σ ^ i) :
          FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) x = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Finset.prod_congr rfl fun i _ ↦ units_map_finiteAdeleGaloisAction_pow σ i _]
    refine TauCeti.prod_range_iterate_div_eq_one_of_iterate_eq _ ?_
    rw [← units_map_finiteAdeleGaloisAction_pow, pow_orderOf_eq_one,
      ← pow_zero σ, units_map_finiteAdeleGaloisAction_pow, Function.iterate_zero_apply]
  · intro hx
    have hval := (prod_range_units_map_finiteAdeleGaloisAction_eq_one_iff σ x).mp hx
    obtain ⟨c, hc_unit, hc⟩ := σ.toRingEquiv.exists_isUnit_mul_finiteAdeleEquiv_eq hval
    refine ⟨hc_unit.unit, div_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
    simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
      IsUnit.unit_spec] using hc.symm

end AlgEquiv

namespace TauCeti.GlobalNumberFields

/-- For a quadratic extension, the finite adelic norm-one torus is the image of `y ↦ y / conj y`
on finite ideles. The conjugate is taken via the Galois action on the finite adele ring. -/
theorem exists_finiteIdele_div_map_finiteAdeleGaloisAction_eq_iff {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L] {g : L ≃ₐ[K] L}
    (hg : g ≠ 1) (x : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    (∃ y, y / Units.map (finiteAdeleGaloisAction K L g : _ →* _) y = x) ↔
      x * Units.map (finiteAdeleGaloisAction K L g : _ →* _) x = 1 := by
  rw [g.exists_finiteIdele_div_map_finiteAdeleGaloisAction_eq_iff_prod_range_orderOf,
    Algebra.IsQuadraticExtension.orderOf_algEquiv_eq_two K L hg,
    Finset.prod_range_succ, Finset.prod_range_one, pow_one,
    AlgEquiv.units_map_finiteAdeleGaloisAction_pow, Function.iterate_zero_apply]

end TauCeti.GlobalNumberFields
