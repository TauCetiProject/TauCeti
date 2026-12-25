/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.WittCFlat
public import TauCeti.RingTheory.WittVector.Action
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.WittVector.Ideal.Basic
public import TauCeti.RingTheory.WittVector.ArtinSchreier.TensorModPow
public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.UniformTilt.IsAlgClosed
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.RingTheory.WittVector.Ideal.TensorModPow

import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# The Tate twist `W(C♭) ⊗ ℤ/p^m(1)` and its small part

Let `C♭` be the fraction field of the tilt of `𝓞_ℂ_[p]`. This file defines the module
`M = W(C♭) ⊗ ℤ/p^m` with the Frobenius `φ ⊗ id` and the action `σ ⊗ χ(σ)` of
`Gal(PadicAlgCl p / ℚ_p)`, `χ` the cyclotomic character, and its small part
`S_m = W(𝔪♭)·(1 ⊗ 1)`, `𝔪♭` the maximal ideal of the tilt of `𝓞_ℂ_[p]`
(CrystallineRepresentationsAndKisinModules §4.3).

## Main definitions

* `TauCeti.PadicComplexInt.TwistAmbient p m`: the module `W(C♭) ⊗ ℤ/p^m`.
* `TauCeti.PadicComplexInt.TwistAmbient.gal`: the action `g ↦ j g ⊗ χ(j g)` of a group over the
  Galois group of `ℚ_p`.
* `TauCeti.PadicComplexInt.TwistAmbient.frob`: the Frobenius `φ ⊗ id`.
* `TauCeti.PadicComplexInt.TwistAmbient.smallPart`: `W(𝔪♭)·(1 ⊗ 1)`.
* `TauCeti.PadicComplexInt.TwistAmbient.quotEquiv`: `M ≃ W(C♭) ⊗ (ℤ ⧸ p^m ℤ)`, through which the
  results below are the general ones of `TauCeti.RingTheory.WittVector.ArtinSchreier.TensorModPow`
  for `R = ℤ`, `K = C♭` and `O` the tilt of `𝓞_ℂ_[p]`.

## Main results

* `TauCeti.PadicComplexInt.TwistAmbient.pow_nsmul_eq_zero`: `p ^ m M = 0`.
* `TauCeti.PadicComplexInt.TwistAmbient.exists_eq_frob_sub`: `φ - 1` is onto `M`, as `C♭` is
  algebraically closed.
* `TauCeti.PadicComplexInt.TwistAmbient.mem_smallPart_iff`: `S_m` corresponds under `quotEquiv`
  to `TauCeti.WittVector.tensorIdealModPow`.
* `TauCeti.PadicComplexInt.TwistAmbient.tmul_one_mem_smallPart_iff`: `w ⊗ 1 ∈ S_m` exactly when
  `w ∈ W(𝔪♭) + p^m W(C♭)`.
* `TauCeti.PadicComplexInt.TwistAmbient.exists_sub_mk1_mem_smallPart`: if `φ x - x ∈ S_m`, then
  `x` is a constant `1 ⊗ t` modulo `S_m`.
* `TauCeti.PadicComplexInt.TwistAmbient.eq_zero_of_mk1_mem_smallPart`: `1 ⊗ t ∈ S_m` only for
  `t = 0`.

## Provenance

Adapted from `src/Lib/PadicHodge/ArtinSchreierSequence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

@[expose] public section

noncomputable section

open TensorProduct

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- `W(C♭) ⊗ ℤ/p^m`, the module of values of extended pairings modulo `p ^ m`. -/
abbrev TwistAmbient (m : ℕ) : Type := WittVector p (CFlat p) ⊗[ℤ] ZMod (p ^ m)

local notation "𝒪♭" => Valuation.integer (ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) (CFlat p))

variable (p) in
/-- The maximal ideal of the tilt of `𝓞_ℂ_[p]`, as an ideal of its image `𝒪♭` in `C♭`. -/
def tiltIdeal : Ideal 𝒪♭ :=
  (IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p)).comap
    (ValuationRing.equivInteger (PreTilt 𝓞_ℂ_[p] p) (CFlat p)).symm.toRingHom

instance : (tiltIdeal p).IsPrime := Ideal.comap_isPrime _ _

theorem mem_tiltIdeal (a : PreTilt 𝓞_ℂ_[p] p) :
    ValuationRing.equivInteger _ (CFlat p) a ∈ tiltIdeal p ↔
      a ∈ IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p) := by
  simp only [tiltIdeal, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]

/-- The tilt is integrally closed in `C♭`: a root `z` of `z ^ p - z = a`, `a` integral, is
integral. -/
theorem mem_integer_of_pow_sub_mem (z : CFlat p) (hz : z ^ p - z ∈ 𝒪♭) : z ∈ 𝒪♭ := by
  obtain ⟨a, ha⟩ := (ValuationRing.mem_integer_iff _ _ _).mp hz
  have := (ValuationRing.integers (PreTilt 𝓞_ℂ_[p] p) (CFlat p)).isIntegrallyClosed
  have hdeg : (Polynomial.X + Polynomial.C a).degree < (p : WithBot ℕ) := by
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  refine (ValuationRing.mem_integer_iff _ _ _).mpr
    ((IsIntegrallyClosed.isIntegral_iff (R := PreTilt 𝓞_ℂ_[p] p)).mp
      ⟨_, Polynomial.monic_X_pow_sub hdeg, ?_⟩)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_C, ha]
  ring

theorem map_subtype_map_equivInteger (a : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (𝒪♭).subtype
        (WittVector.map (ValuationRing.equivInteger _ (CFlat p)).toRingHom a) =
      algebraMap _ (WittVector p (CFlat p)) a := by
  ext n
  rw [WittVector.map_coeff, WittVector.map_coeff, RingHom.algebraMap_toAlgebra,
    WittVector.map_coeff, Subring.coe_subtype, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    ValuationRing.coe_equivInteger_apply]

theorem map_equivInteger_map_symm (u : WittVector p 𝒪♭) :
    WittVector.map (ValuationRing.equivInteger _ (CFlat p)).toRingHom
      (WittVector.map (ValuationRing.equivInteger (PreTilt 𝓞_ℂ_[p] p) _).symm.toRingHom u) = u := by
  ext n
  rw [WittVector.map_coeff, WittVector.map_coeff, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]


namespace TwistAmbient

variable (p) {Γ : Type*} [Group Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℕ)

/-- `1 ⊗ t`. -/
def mk1 : ZMod (p ^ m) →+ TwistAmbient p m :=
  (TensorProduct.mk ℤ (WittVector p (CFlat p)) (ZMod (p ^ m)) 1).toAddMonoidHom

/-- The cyclotomic character modulo `p ^ m`. -/
def cycloMod : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* ZMod (p ^ m) :=
  (PadicInt.toZModPow m).toMonoidHom.comp ((Units.coeHom ℤ_[p]).comp
    (padicAlgClContinuousCyclotomicCharacter p ℚ_[p]).toMonoidHom)

/-- `σ ⊗ χ(σ)` on `W(C♭) ⊗ ℤ/p^m`, as a `ℤ`-linear map. -/
def galMap (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : TwistAmbient p m →ₗ[ℤ] TwistAmbient p m :=
  TensorProduct.map (DistribSMul.toLinearMap ℤ (WittVector p (CFlat p)) σ)
    (LinearMap.mulLeft ℤ (cycloMod p m σ))

theorem galMap_tmul (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (w : WittVector p (CFlat p))
    (t : ZMod (p ^ m)) : galMap p m σ (w ⊗ₜ t) = (σ • w) ⊗ₜ (cycloMod p m σ * t) := by
  rw [galMap, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
    LinearMap.mulLeft_apply]

theorem galMap_mul (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    galMap p m (σ * τ) = galMap p m σ ∘ₗ galMap p m τ :=
  TensorProduct.ext' fun w t ↦ by
    rw [LinearMap.comp_apply, galMap_tmul, galMap_tmul, galMap_tmul, map_mul, mul_smul,
      mul_assoc]

theorem galMap_one : galMap p m 1 = LinearMap.id :=
  TensorProduct.ext' fun w t ↦ by rw [galMap_tmul, map_one, one_smul, one_mul,
    LinearMap.id_apply]

/-- The action `g ↦ j g ⊗ χ(j g)` of `Γ` on `W(C♭) ⊗ ℤ/p^m`. -/
def gal : Γ →* (TwistAmbient p m ≃ₗ[ℤ] TwistAmbient p m) where
  toFun g := LinearEquiv.ofLinearMap (galMap p m (j g)) (galMap p m (j g⁻¹))
    (by rw [← galMap_mul, ← map_mul, mul_inv_cancel, map_one, galMap_one])
    (by rw [← galMap_mul, ← map_mul, inv_mul_cancel, map_one, galMap_one])
  map_one' := LinearEquiv.ext fun x ↦ by simp [galMap_one]
  map_mul' g h := LinearEquiv.ext fun x ↦ by simp [galMap_mul]

theorem gal_apply (g : Γ) (x : TwistAmbient p m) : gal p j m g x = galMap p m (j g) x :=
  -- `gal g` is built on `galMap (j g)`
  rfl

/-- The Frobenius `φ ⊗ id`. -/
def frob : TwistAmbient p m ≃ₗ[ℤ] TwistAmbient p m :=
  LinearEquiv.rTensor (ZMod (p ^ m))
    (WittVector.frobeniusEquiv p (CFlat p)).toAddEquiv.toIntLinearEquiv

theorem frob_tmul (w : WittVector p (CFlat p)) (t : ZMod (p ^ m)) :
    frob p m (w ⊗ₜ t) = WittVector.frobeniusEquiv p (CFlat p) w ⊗ₜ t :=
  LinearEquiv.rTensor_tmul _ _ _ _

/-- The small part `W(𝔪♭)·(1 ⊗ 1)`, `𝔪♭` the maximal ideal of the tilt of `𝓞_ℂ_[p]`. -/
def smallPart : Submodule (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (TwistAmbient p m) :=
  Submodule.map (LinearMap.toSpanSingleton _ _ (mk1 p m 1))
    (WittVector.ideal p (IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p)))

variable {p j m}

theorem gal_smul (g : Γ) (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : TwistAmbient p m) :
    gal p j m g (r • x) = (j g • r) • gal p j m g x := by
  induction x using TensorProduct.inductionOn with
  | tmul w t =>
    simp only [smul_tmul', gal_apply, galMap_tmul, smul_distrib_smul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem gal_mk1 (g : Γ) (t : ZMod (p ^ m)) :
    gal p j m g (mk1 p m t) = mk1 p m (cycloMod p m (j g) * t) := by
  simp only [mk1, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, gal_apply, galMap_tmul,
    smul_one]

theorem frob_smul (r : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (x : TwistAmbient p m) :
    frob p m (r • x) = WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) r • frob p m x := by
  induction x using TensorProduct.inductionOn with
  | tmul w t => rw [smul_tmul', frob_tmul, frob_tmul, frobeniusEquiv_ainf_smul, smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem frob_mk1 (t : ZMod (p ^ m)) : frob p m (mk1 p m t) = mk1 p m t := by
  simp only [mk1, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, frob_tmul, map_one]

theorem frob_gal (g : Γ) (x : TwistAmbient p m) :
    frob p m (gal p j m g x) = gal p j m g (frob p m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul w t =>
    rw [gal_apply, gal_apply, galMap_tmul, frob_tmul, frob_tmul, galMap_tmul,
      WittVector.frobeniusEquiv_apply, WittVector.frobenius_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable (p m) in
/-- `ℤ/p^m` as the quotient of `ℤ` by `p ^ m`. -/
def zmodEquivQuot : ZMod (p ^ m) ≃+* ℤ ⧸ Ideal.span {(p : ℤ) ^ m} :=
  ((Ideal.quotEquivOfEq (by rw [Nat.cast_pow])).trans (Int.quotientSpanNatEquivZMod (p ^ m))).symm

variable (p m) in
/-- `W(C♭) ⊗ ℤ/p^m`, with `ℤ/p^m` written as a quotient of `ℤ`: the form of the general
Artin–Schreier–Witt results of `TauCeti.RingTheory.WittVector.ArtinSchreier.TensorModPow`. -/
def quotEquiv :
    TwistAmbient p m ≃ₗ[ℤ] WittVector p (CFlat p) ⊗[ℤ] (ℤ ⧸ Ideal.span {(p : ℤ) ^ m}) :=
  LinearEquiv.lTensor _ (zmodEquivQuot p m).toAddEquiv.toIntLinearEquiv

theorem quotEquiv_tmul (w : WittVector p (CFlat p)) (t : ZMod (p ^ m)) :
    quotEquiv p m (w ⊗ₜ t) = w ⊗ₜ zmodEquivQuot p m t := by
  rw [quotEquiv, LinearEquiv.lTensor_tmul, AddEquiv.coe_toIntLinearEquiv,
    RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv]

theorem quotEquiv_tmul_one (w : WittVector p (CFlat p)) :
    quotEquiv p m (w ⊗ₜ 1) = w ⊗ₜ 1 := by
  rw [quotEquiv_tmul, map_one]

theorem quotEquiv_mk1_intCast (c : ℤ) :
    quotEquiv p m (mk1 p m c) = (1 : WittVector p (CFlat p)) ⊗ₜ (c : ℤ ⧸ _) := by
  rw [mk1, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, quotEquiv_tmul, map_intCast]

/-- `φ ⊗ id` corresponds under `quotEquiv` to the Frobenius of the general results. -/
theorem quotEquiv_frob (x : TwistAmbient p m) :
    quotEquiv p m (frob p m x) =
      LinearMap.rTensor _ (WittVector.frobeniusAlgHom (R := ℤ)
        (fun _ ↦ by simp)).toLinearMap (quotEquiv p m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul w t =>
    rw [frob_tmul, quotEquiv_tmul, quotEquiv_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      WittVector.frobeniusAlgHom_apply, WittVector.frobeniusEquiv_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `p ^ m` kills `W(C♭) ⊗ ℤ/p^m`. -/
theorem pow_nsmul_eq_zero (x : TwistAmbient p m) : p ^ m • x = 0 := by
  refine (quotEquiv p m).injective ?_
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_pow]
  exact TensorProduct.smul_eq_zero_of_mem_of_quotient _ (Ideal.subset_span rfl)

/-- Every element of `W(C♭) ⊗ ℤ/p^m` is `w ⊗ 1`. -/
theorem exists_eq_tmul_one (x : TwistAmbient p m) :
    ∃ w : WittVector p (CFlat p), x = w ⊗ₜ (1 : ZMod (p ^ m)) := by
  obtain ⟨w, hw⟩ := Ideal.exists_tmul_one_eq (Ideal.span {(p : ℤ) ^ m}) (quotEquiv p m x)
  exact ⟨w, (quotEquiv p m).injective (by rw [quotEquiv_tmul_one, hw])⟩

/-- `φ - 1` is onto `W(C♭) ⊗ ℤ/p^m` (Artin–Schreier–Witt over the algebraically closed `C♭`). -/
theorem exists_eq_frob_sub (x : TwistAmbient p m) : ∃ y, x = frob p m y - y := by
  have : IsAlgClosed (CFlat p) :=
    IsAbsolutelyIntegrallyClosed.isAlgClosed (A := PreTilt 𝓞_ℂ_[p] p) _
  obtain ⟨d, hd⟩ := TauCeti.WittVector.surjective_rTensor_frobenius_sub_id (R := ℤ)
    (fun _ ↦ by simp) m (quotEquiv p m x)
  refine ⟨(quotEquiv p m).symm d, (quotEquiv p m).injective ?_⟩
  rw [map_sub, quotEquiv_frob, LinearEquiv.apply_symm_apply, ← hd]

theorem gal_mem_smallPart (g : Γ) {x : TwistAmbient p m} (h : x ∈ smallPart p m) :
    gal p j m g x ∈ smallPart p m := by
  obtain ⟨a, ha, rfl⟩ := h
  have hga : j g • a ∈ WittVector.ideal p (IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p)) := by
    rw [SetLike.mem_coe, WittVector.mem_ideal_iff] at ha
    rw [WittVector.mem_ideal_iff]
    intro n
    have h := ha n
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h ⊢
    rw [WittVector.smul_def, WittVector.map_coeff]
    exact fun hu ↦ h (by simpa using hu.map (MulSemiringAction.toRingHom _ _ (j g)⁻¹))
  refine ⟨((cycloMod p m (j g)).val : ℤ) • j g • a, Submodule.smul_of_tower_mem _ _ hga, ?_⟩
  have hc : mk1 p m (cycloMod p m (j g)) = ((cycloMod p m (j g)).val : ℤ) • mk1 p m 1 := by
    rw [← map_zsmul, Int.smul_one_eq_cast, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [LinearMap.toSpanSingleton_apply, gal_smul, gal_mk1, mul_one, hc, smul_assoc,
    smul_comm (j g • a)]

theorem toSpanSingleton_mk1 (a : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    LinearMap.toSpanSingleton _ _ (mk1 p m 1) a =
      algebraMap _ (WittVector p (CFlat p)) a ⊗ₜ (1 : ZMod (p ^ m)) := by
  rw [LinearMap.toSpanSingleton_apply, mk1, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply,
    smul_tmul', Algebra.smul_def, mul_one]

theorem mk1_intCast (c : ℤ) :
    mk1 p m c = (c : WittVector p (CFlat p)) ⊗ₜ (1 : ZMod (p ^ m)) := by
  rw [← Int.smul_one_eq_cast (R := ZMod (p ^ m)), map_zsmul,
    ← Int.smul_one_eq_cast (R := WittVector p (CFlat p)), ← smul_tmul', mk1,
    LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply]

/-- `ℤ_[p]` acts on the constants `1 ⊗ t` through `ℤ_[p] → ℤ/p^m`. -/
theorem padicInt_smul_mk1 (c : ℤ_[p]) (t : ZMod (p ^ m)) :
    c • mk1 p m t = mk1 p m (PadicInt.toZModPow m c * t) := by
  set u := PadicInt.toZModPow m c with hu
  have hmem : c - (u.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      hu, sub_self]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmem
  rw [eq_add_of_sub_eq hd.symm, add_smul, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ m), pow_nsmul_eq_zero, smul_zero, zero_add,
    Nat.cast_smul_eq_nsmul ℤ_[p] u.val, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- An element lies in the small part exactly when it corresponds under `quotEquiv` to an element
of `W(𝔪♭) · (1 ⊗ 1)` in the sense of `TauCeti.WittVector.tensorIdealModPow`. -/
theorem mem_smallPart_iff (x : TwistAmbient p m) :
    x ∈ smallPart p m ↔
      quotEquiv p m x ∈ TauCeti.WittVector.tensorIdealModPow p ℤ (tiltIdeal p) m := by
  rw [TauCeti.WittVector.mem_tensorIdealModPow]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨WittVector.map (ValuationRing.equivInteger _ _).toRingHom a,
      WittVector.mem_ideal_iff.mpr fun n ↦ ?_, ?_⟩
    · rw [WittVector.map_coeff, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, mem_tiltIdeal]
      exact WittVector.mem_ideal_iff.mp ha n
    · rw [toSpanSingleton_mk1, map_subtype_map_equivInteger, quotEquiv_tmul_one]
  · rintro ⟨u, hu, he⟩
    refine ⟨WittVector.map (ValuationRing.equivInteger _ _).symm.toRingHom u,
      WittVector.mem_ideal_iff.mpr fun n ↦ ?_, (quotEquiv p m).injective ?_⟩
    · rw [WittVector.map_coeff, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      exact WittVector.mem_ideal_iff.mp hu n
    · rw [toSpanSingleton_mk1, quotEquiv_tmul_one, ← map_subtype_map_equivInteger,
        map_equivInteger_map_symm, he]

/-- `w ⊗ 1` lies in the small part exactly when `w ∈ W(𝔪♭) + p^m W(C♭)`. -/
theorem tmul_one_mem_smallPart_iff (w : WittVector p (CFlat p)) :
    w ⊗ₜ (1 : ZMod (p ^ m)) ∈ smallPart p m ↔
      w ∈ TauCeti.WittVector.idealModPow p (tiltIdeal p) m := by
  rw [mem_smallPart_iff, quotEquiv_tmul_one,
    TauCeti.WittVector.tmul_one_mem_tensorIdealModPow_iff]

/-- If `φ x - x` lies in the small part, then `x` is a constant `1 ⊗ t` modulo the small part. -/
theorem exists_sub_mk1_mem_smallPart {x : TwistAmbient p m}
    (h : frob p m x - x ∈ smallPart p m) : ∃ t, x - mk1 p m t ∈ smallPart p m := by
  rw [mem_smallPart_iff, map_sub, quotEquiv_frob] at h
  obtain ⟨c, hc⟩ := TauCeti.WittVector.exists_sub_one_tmul_intCast_mem_tensorIdealModPow
    mem_integer_of_pow_sub_mem _ h
  exact ⟨c, by rwa [mem_smallPart_iff, map_sub, quotEquiv_mk1_intCast]⟩

/-- A constant `1 ⊗ t` lies in the small part only for `t = 0`. -/
theorem eq_zero_of_mk1_mem_smallPart {t : ZMod (p ^ m)} (h : mk1 p m t ∈ smallPart p m) :
    t = 0 := by
  rw [← ZMod.intCast_zmod_cast t, mem_smallPart_iff, quotEquiv_mk1_intCast] at h
  have h0 := TauCeti.WittVector.intCast_eq_zero_of_one_tmul_mem_tensorIdealModPow
    (Ideal.IsPrime.ne_top inferInstance) h
  rw [← map_intCast (zmodEquivQuot p m), map_eq_zero_iff _ (zmodEquivQuot p m).injective,
    ZMod.intCast_zmod_cast] at h0
  exact h0

end TwistAmbient

end TauCeti.PadicComplexInt
