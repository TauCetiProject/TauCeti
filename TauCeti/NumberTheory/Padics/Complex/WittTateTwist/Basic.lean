/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.CFlat.Integers
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.WittVector.Ideal.Basic
public import TauCeti.RingTheory.WittVector.Ideal.TensorModPow
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.Data.ZMod.Quotient.Ring
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import TauCeti.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.LocalRing.Pointwise
import TauCeti.RingTheory.Valuation.Integral.Basic
import TauCeti.RingTheory.WittVector.ArtinSchreier.TensorModPow
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Witt Tate twist `W(C♭) ⊗ ℤ/p^m(1)` and its small part

Let `C♭` be the fraction field of the tilt of `𝓞_ℂ_[p]`. This file defines the module
`M = W(C♭) ⊗ ℤ/p^m` with the Frobenius `φ ⊗ id` and the action `σ ⊗ χ(σ)` of
`Gal(PadicAlgCl p / ℚ_p)`, `χ` the cyclotomic character modulo `p ^ m`, and its small part
`S_m = W(𝔪♭)·(1 ⊗ 1)`, `𝔪♭` the maximal ideal of the tilt of `𝓞_ℂ_[p]`.

This is the Artin–Schreier–Witt sequence over the tilt: `φ - 1` is onto `M`, and its kernel
modulo `S_m` consists of the constants `1 ⊗ ℤ/p^m`. It is used to compare cup products of
crystalline classes with values in `ℤ/p^m(1)`: a cochain with values in `M` that `φ` fixes up to
`S_m` is a constant up to `S_m`, and a constant in `S_m` is `0`.

Through `WittTateTwist.quotEquiv : M ≃ W(C♭) ⊗ (ℤ ⧸ p^m ℤ)` the results are the general ones of
`TauCeti.RingTheory.WittVector.ArtinSchreier.TensorModPow` for `R = ℤ`, `K = C♭` and the tilt
inside `C♭`.

## Main definitions

* `TauCeti.PadicComplexInt.WittTateTwist p m`: the module `W(C♭) ⊗ ℤ/p^m`.
* `TauCeti.PadicComplexInt.WittTateTwist.gal`: the action `g ↦ j g ⊗ χ(j g)` of a group over the
  Galois group of `ℚ_p`.
* `TauCeti.PadicComplexInt.WittTateTwist.frob`: the Frobenius `φ ⊗ id`.
* `TauCeti.PadicComplexInt.WittTateTwist.smallPart`: `W(𝔪♭)·(1 ⊗ 1)`.
* `TauCeti.PadicComplexInt.WittTateTwist.quotEquiv`: `M ≃ W(C♭) ⊗ (ℤ ⧸ p^m ℤ)`.

## Main results

* `TauCeti.PadicComplexInt.WittTateTwist.pow_nsmul_eq_zero`: `p ^ m M = 0`.
* `TauCeti.PadicComplexInt.WittTateTwist.exists_eq_frob_sub`: `φ - 1` is onto `M`, as `C♭` is
  algebraically closed.
* `TauCeti.PadicComplexInt.WittTateTwist.mem_smallPart_iff_quotEquiv_mem`: `S_m` corresponds
  under `quotEquiv` to `TauCeti.WittVector.tensorIdealModPow`.
* `TauCeti.PadicComplexInt.WittTateTwist.tmul_one_mem_smallPart_iff`: `w ⊗ 1 ∈ S_m` exactly when
  `w ∈ W(𝔪♭) + p^m W(C♭)`.
* `TauCeti.PadicComplexInt.WittTateTwist.exists_sub_one_tmul_mem_smallPart`: if `φ x - x ∈ S_m`,
  then `x` is a constant `1 ⊗ t` modulo `S_m`.
* `TauCeti.PadicComplexInt.WittTateTwist.eq_zero_of_one_tmul_mem_smallPart`: `1 ⊗ t ∈ S_m` only
  for `t = 0`.

## References

* L. Herr, *Sur la cohomologie galoisienne des corps p-adiques*, Bull. Soc. Math. France **126**
  (1998), 563–600.

## Provenance

Adapted from `src/Lib/PadicHodge/ArtinSchreierSequence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; `New.Lift.TateTwist.*`, `New.Lift.smallPart`), descending from
`grh-lean`, https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

open TensorProduct

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The underlying `ℤ`-module `W(C♭) ⊗ ℤ/p^m` of the Tate twist `W(C♭) ⊗ ℤ/p^m(1)`, with the
twisted Galois action `WittTateTwist.gal` and the Frobenius `WittTateTwist.frob`. -/
abbrev WittTateTwist (m : ℕ) : Type := WittVector p (CFlat p) ⊗[ℤ] ZMod (p ^ m)

namespace WittTateTwist

variable (p) {Γ : Type*} [Group Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℕ)

/-- `σ ⊗ χ(σ)` on `W(C♭) ⊗ ℤ/p^m`, as a `ℤ`-linear map. -/
private def galMap (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    WittTateTwist p m →ₗ[ℤ] WittTateTwist p m :=
  TensorProduct.map (DistribSMul.toLinearMap ℤ (WittVector p (CFlat p)) σ)
    (LinearMap.mulLeft ℤ (cyclotomicCharacterModPow p ℚ_[p] (PadicAlgCl p) m σ : ZMod (p ^ m)))

private theorem galMap_tmul (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (w : WittVector p (CFlat p)) (t : ZMod (p ^ m)) :
    galMap p m σ (w ⊗ₜ t) =
      (σ • w) ⊗ₜ ((cyclotomicCharacterModPow p ℚ_[p] (PadicAlgCl p) m σ : ZMod (p ^ m)) * t) := by
  rw [galMap, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply, LinearMap.mulLeft_apply]

private theorem galMap_mul (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    galMap p m (σ * τ) = galMap p m σ ∘ₗ galMap p m τ :=
  TensorProduct.ext' fun w t ↦ by
    rw [LinearMap.comp_apply, galMap_tmul, galMap_tmul, galMap_tmul, map_mul, Units.val_mul,
      mul_smul, mul_assoc]

private theorem galMap_one : galMap p m 1 = LinearMap.id :=
  TensorProduct.ext' fun w t ↦ by
    rw [galMap_tmul, map_one, Units.val_one, one_smul, one_mul, LinearMap.id_apply]

/-- The action `g ↦ j g ⊗ χ(j g)` of `Γ` on `W(C♭) ⊗ ℤ/p^m`, `χ` the cyclotomic character modulo
`p ^ m`. -/
def gal : Γ →* (WittTateTwist p m ≃ₗ[ℤ] WittTateTwist p m) where
  toFun g := LinearEquiv.ofLinearMap (galMap p m (j g)) (galMap p m (j g⁻¹))
    (by rw [← galMap_mul, ← map_mul, mul_inv_cancel, map_one, galMap_one])
    (by rw [← galMap_mul, ← map_mul, inv_mul_cancel, map_one, galMap_one])
  map_one' := LinearEquiv.ext fun x ↦ by simp [galMap_one]
  map_mul' g h := LinearEquiv.ext fun x ↦ by simp [galMap_mul]

variable {p j m} in
@[simp]
theorem gal_tmul (g : Γ) (w : WittVector p (CFlat p)) (t : ZMod (p ^ m)) :
    gal p j m g (w ⊗ₜ t) =
      (j g • w) ⊗ₜ ((cyclotomicCharacterModPow p ℚ_[p] (PadicAlgCl p) m (j g) : ZMod (p ^ m)) *
        t) := by
  rw [gal, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_ofLinearMap, galMap_tmul]

/-- The Frobenius `φ ⊗ id`. -/
def frob : WittTateTwist p m ≃ₗ[ℤ] WittTateTwist p m :=
  LinearEquiv.rTensor (ZMod (p ^ m))
    (WittVector.frobeniusEquiv p (CFlat p)).toAddEquiv.toIntLinearEquiv

variable {p m} in
@[simp]
theorem frob_tmul (w : WittVector p (CFlat p)) (t : ZMod (p ^ m)) :
    frob p m (w ⊗ₜ t) = WittVector.frobeniusEquiv p (CFlat p) w ⊗ₜ t :=
  LinearEquiv.rTensor_tmul _ _ _ _

/-- The small part `W(𝔪♭)·(1 ⊗ 1)`, `𝔪♭` the maximal ideal of the tilt of `𝓞_ℂ_[p]`. -/
def smallPart : Submodule (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (WittTateTwist p m) :=
  Submodule.map (LinearMap.toSpanSingleton _ _ ((1 : WittVector p (CFlat p)) ⊗ₜ 1))
    (WittVector.ideal p (IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p)))

/-- `W(C♭) ⊗ ℤ/p^m`, with `ℤ/p^m` written as a quotient of `ℤ`: the form of the general
Artin–Schreier–Witt results of `TauCeti.RingTheory.WittVector.ArtinSchreier.TensorModPow`. -/
def quotEquiv :
    WittTateTwist p m ≃ₗ[ℤ] WittVector p (CFlat p) ⊗[ℤ] (ℤ ⧸ Ideal.span {(p : ℤ) ^ m}) :=
  LinearEquiv.lTensor _ (Int.quotientSpanPowEquivZMod p m).symm.toAddEquiv.toIntLinearEquiv

variable {p j m}

theorem mem_smallPart {x : WittTateTwist p m} :
    x ∈ smallPart p m ↔ ∃ a ∈ WittVector.ideal p (IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p)),
      algebraMap _ (WittVector p (CFlat p)) a ⊗ₜ (1 : ZMod (p ^ m)) = x := by
  simp only [smallPart, Submodule.mem_map, LinearMap.toSpanSingleton_apply, smul_tmul',
    Algebra.smul_def, mul_one]

theorem gal_smul (g : Γ) (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : WittTateTwist p m) :
    gal p j m g (r • x) = (j g • r) • gal p j m g x := by
  induction x using TensorProduct.inductionOn with
  | tmul w t => simp only [smul_tmul', gal_tmul, smul_distrib_smul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem frob_smul (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : WittTateTwist p m) :
    frob p m (r • x) = WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) r • frob p m x := by
  induction x using TensorProduct.inductionOn with
  | tmul w t => rw [smul_tmul', frob_tmul, frob_tmul, frobeniusEquiv_ainf_smul, smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem frob_gal (g : Γ) (x : WittTateTwist p m) :
    frob p m (gal p j m g x) = gal p j m g (frob p m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul w t =>
    rw [gal_tmul, frob_tmul, frob_tmul, gal_tmul, WittVector.frobeniusEquiv_apply,
      WittVector.frobenius_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

@[simp]
theorem quotEquiv_tmul (w : WittVector p (CFlat p)) (t : ZMod (p ^ m)) :
    quotEquiv p m (w ⊗ₜ t) = w ⊗ₜ (Int.quotientSpanPowEquivZMod p m).symm t := by
  rw [quotEquiv, LinearEquiv.lTensor_tmul, AddEquiv.coe_toIntLinearEquiv,
    RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv]

/-- `φ ⊗ id` corresponds under `quotEquiv` to the Frobenius of the general results. -/
theorem quotEquiv_frob (x : WittTateTwist p m) :
    quotEquiv p m (frob p m x) =
      LinearMap.rTensor _ (WittVector.frobeniusAlgHom (R := ℤ)
        (fun _ ↦ by simp)).toLinearMap (quotEquiv p m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul w t =>
    rw [frob_tmul, quotEquiv_tmul, quotEquiv_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      WittVector.frobeniusAlgHom_apply, WittVector.frobeniusEquiv_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `p ^ m` kills `W(C♭) ⊗ ℤ/p^m`. -/
theorem pow_nsmul_eq_zero (x : WittTateTwist p m) : p ^ m • x = 0 := by
  refine (quotEquiv p m).injective ?_
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_pow]
  exact TensorProduct.smul_eq_zero_of_mem_of_quotient _ (Ideal.subset_span rfl)

/-- Every element of `W(C♭) ⊗ ℤ/p^m` is `w ⊗ 1`. -/
theorem exists_eq_tmul_one (x : WittTateTwist p m) :
    ∃ w : WittVector p (CFlat p), x = w ⊗ₜ (1 : ZMod (p ^ m)) := by
  obtain ⟨w, hw⟩ := Ideal.exists_tmul_one_eq (Ideal.span {(p : ℤ) ^ m}) (quotEquiv p m x)
  exact ⟨w, (quotEquiv p m).injective (by rw [quotEquiv_tmul, map_one, hw])⟩

/-- `φ - 1` is onto `W(C♭) ⊗ ℤ/p^m` (Artin–Schreier–Witt over the algebraically closed `C♭`). -/
theorem exists_eq_frob_sub (x : WittTateTwist p m) : ∃ y, x = frob p m y - y := by
  have : IsAlgClosed (CFlat p) :=
    IsAbsolutelyIntegrallyClosed.isAlgClosed (A := PreTilt 𝓞_ℂ_[p] p) _
  obtain ⟨d, hd⟩ := TauCeti.WittVector.surjective_rTensor_frobenius_sub_id (R := ℤ)
    (fun _ ↦ by simp) m (quotEquiv p m x)
  refine ⟨(quotEquiv p m).symm d, (quotEquiv p m).injective ?_⟩
  rw [map_sub, quotEquiv_frob, LinearEquiv.apply_symm_apply, ← hd]

theorem gal_mem_smallPart (g : Γ) {x : WittTateTwist p m} (h : x ∈ smallPart p m) :
    gal p j m g x ∈ smallPart p m := by
  obtain ⟨a, ha, rfl⟩ := h
  have hga : j g • a ∈ WittVector.ideal p (IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p)) := by
    rw [SetLike.mem_coe, WittVector.mem_ideal_iff] at ha
    refine WittVector.mem_ideal_iff.mpr fun n ↦ ?_
    rw [WittVector.coeff_smul, ← pow_one (IsLocalRing.maximalIdeal _),
      TauCeti.IsLocalRing.smul_mem_maximalIdeal_pow_iff, pow_one]
    exact ha n
  set c := (cyclotomicCharacterModPow p ℚ_[p] (PadicAlgCl p) m (j g) : ZMod (p ^ m)) with hcdef
  have hc : (1 : WittVector p (CFlat p)) ⊗ₜ[ℤ] c =
      (c.val : ℤ) • ((1 : WittVector p (CFlat p)) ⊗ₜ[ℤ] (1 : ZMod (p ^ m))) := by
    rw [← tmul_smul ((c.val : ℕ) : ℤ), Int.smul_one_eq_cast, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  refine ⟨(c.val : ℤ) • j g • a, Submodule.smul_of_tower_mem _ _ hga, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, gal_smul, gal_tmul,
    smul_one, mul_one, ← hcdef, hc, smul_assoc, smul_comm (j g • a)]

theorem frob_mem_smallPart {x : WittTateTwist p m} (h : x ∈ smallPart p m) :
    frob p m x ∈ smallPart p m := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨WittVector.frobeniusEquiv p _ a, WittVector.mem_ideal_iff.mpr fun n ↦ ?_, ?_⟩
  · rw [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP]
    exact Ideal.pow_mem_of_mem _ (WittVector.mem_ideal_iff.mp ha n) p (Fact.out : p.Prime).pos
  · rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, frob_smul, frob_tmul,
      map_one]

/-- `ℤ_[p]` acts on `W(C♭) ⊗ ℤ/p^m` through `ℤ_[p] → ℤ/p^m`. -/
theorem padicInt_smul_tmul (c : ℤ_[p]) (w : WittVector p (CFlat p)) (t : ZMod (p ^ m)) :
    c • (w ⊗ₜ t : WittTateTwist p m) = w ⊗ₜ (PadicInt.toZModPow m c * t) := by
  have hx : (p : ℤ_[p]) ^ m • (w ⊗ₜ t : WittTateTwist p m) = 0 := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, pow_nsmul_eq_zero]
  rw [c.smul_eq_appr_nsmul hx, PadicInt.toZModPow_eq_natCast_appr, ← nsmul_eq_mul,
    ← TensorProduct.tmul_smul]

/-- An element lies in the small part exactly when it corresponds under `quotEquiv` to an element
of `W(𝔪♭) · (1 ⊗ 1)` in the sense of `TauCeti.WittVector.tensorIdealModPow`. -/
theorem mem_smallPart_iff_quotEquiv_mem (x : WittTateTwist p m) :
    x ∈ smallPart p m ↔
      quotEquiv p m x ∈ TauCeti.WittVector.tensorIdealModPow p ℤ (tiltMaximalIdeal p) m := by
  let e := WittVector.mapEquiv (p := p) (ValuationRing.equivInteger (PreTilt 𝓞_ℂ_[p] p) (CFlat p))
  have he (a : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
      WittVector.map (Subring.subtype _) (e a) = algebraMap _ (WittVector p (CFlat p)) a := by
    ext n
    rw [WittVector.map_coeff, WittVector.coeff_mapEquiv, algebraMap_ainf_wittCFlat_apply,
      WittVector.map_coeff, Subring.coe_subtype, ValuationRing.coe_equivInteger_apply]
  rw [mem_smallPart, TauCeti.WittVector.mem_tensorIdealModPow]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨e a, WittVector.mem_ideal_iff.mpr fun n ↦ ?_, ?_⟩
    · rw [WittVector.coeff_mapEquiv, equivInteger_mem_tiltMaximalIdeal_iff]
      exact WittVector.mem_ideal_iff.mp ha n
    · rw [he, quotEquiv_tmul, map_one]
  · rintro ⟨u, hu, he'⟩
    refine ⟨e.symm u, WittVector.mem_ideal_iff.mpr fun n ↦ ?_, (quotEquiv p m).injective ?_⟩
    · rw [WittVector.mapEquiv_symm, WittVector.coeff_mapEquiv, ← mem_tiltMaximalIdeal_iff]
      exact WittVector.mem_ideal_iff.mp hu n
    · rw [quotEquiv_tmul, map_one, ← he, RingEquiv.apply_symm_apply, he']

/-- `w ⊗ 1` lies in the small part exactly when `w ∈ W(𝔪♭) + p^m W(C♭)`. -/
@[simp]
theorem tmul_one_mem_smallPart_iff (w : WittVector p (CFlat p)) :
    w ⊗ₜ (1 : ZMod (p ^ m)) ∈ smallPart p m ↔
      w ∈ TauCeti.WittVector.idealModPow p (tiltMaximalIdeal p) m := by
  rw [mem_smallPart_iff_quotEquiv_mem, quotEquiv_tmul, map_one,
    TauCeti.WittVector.tmul_one_mem_tensorIdealModPow_iff]

/-- If `φ x - x` lies in the small part, then `x` is a constant `1 ⊗ t` modulo the small part. -/
theorem exists_sub_one_tmul_mem_smallPart {x : WittTateTwist p m}
    (h : frob p m x - x ∈ smallPart p m) :
    ∃ t, x - (1 : WittVector p (CFlat p)) ⊗ₜ t ∈ smallPart p m := by
  rw [mem_smallPart_iff_quotEquiv_mem, map_sub, quotEquiv_frob] at h
  obtain ⟨c, hc⟩ := TauCeti.WittVector.exists_sub_one_tmul_intCast_mem_tensorIdealModPow
    (fun z hz ↦ Valuation.mem_integer_of_pow_sub_mem _ (Fact.out : p.Prime).one_lt hz) _ h
  exact ⟨c, by rwa [mem_smallPart_iff_quotEquiv_mem, map_sub, quotEquiv_tmul, map_intCast]⟩

/-- A constant `1 ⊗ t` lies in the small part only for `t = 0`. -/
theorem eq_zero_of_one_tmul_mem_smallPart {t : ZMod (p ^ m)}
    (h : (1 : WittVector p (CFlat p)) ⊗ₜ t ∈ smallPart p m) : t = 0 := by
  rw [← ZMod.intCast_zmod_cast t, mem_smallPart_iff_quotEquiv_mem, quotEquiv_tmul,
    map_intCast] at h
  have h0 := TauCeti.WittVector.intCast_eq_zero_of_one_tmul_mem_tensorIdealModPow
    (Ideal.IsPrime.ne_top inferInstance) h
  rwa [← map_intCast (Int.quotientSpanPowEquivZMod p m).symm,
    map_eq_zero_iff _ (Int.quotientSpanPowEquivZMod p m).symm.injective,
    ZMod.intCast_zmod_cast] at h0

end WittTateTwist

end TauCeti.PadicComplexInt
