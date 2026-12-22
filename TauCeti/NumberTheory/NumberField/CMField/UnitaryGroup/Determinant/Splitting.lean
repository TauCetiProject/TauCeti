/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM

/-!
# Splitting characters at the determinants of finite points

Let `E` be a CM field, `υ` a splitting character of `E`, and `S` a set of finite places containing
no place together with its conjugate. For `g ∈ G_f` integral outside `S ∪ conj S`,
`υ(det g) = υ(det g_S)²`, where `g_S` is the matrix equal to `g` at the places of `S` and to `1`
elsewhere. The cut of `g` along `S ∪ conj S` is the product of its cuts along `S` and `conj S`,
`υ` takes the same value on their determinants as `υ(conj x) = υ(x)⁻¹`, and `υ` is trivial on the
determinant of the integral part of `g` outside `S ∪ conj S`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finitePart_det_eq_sq`:
  `υ(det g) = υ(det g_S)²`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {m : Type*} [Fintype m]
  [DecidableEq m] {Φ : CMType E} {υ : HeckeCharacter E}

/-- For a splitting character `υ`, a set `S` of finite places containing no place together with its
conjugate, and `g ∈ G_f` integral outside `S ∪ conj S`, `υ(det g) = υ(det g_S)²`, where `g_S` is
the matrix equal to `g` at the places of `S` and to `1` elsewhere. -/
theorem finitePart_det_eq_sq (hυ : υ.IsSplitting Φ) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {g : finiteAdelicUnitaryGroup E m}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ) :
    υ.finitePart (GeneralLinearGroup.det (g : GL m 𝔸ᶠ[E])) =
      υ.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))) ^ 2 := by
  set T := S ∪ conjPlace ⁻¹' S
  have hT : conjPlace ⁻¹' T = T := Function.Involutive.preimage_union_preimage conjPlace_conjPlace S
  have hTc : conjPlace ⁻¹' Tᶜ = Tᶜ := by rw [Set.preimage_compl, hT]
  -- The cut along `T` is the product of the cuts along `S` and `conj S`.
  have hcut : (isIdempotentElem_indicatorOne T).cutGL (g : GL m 𝔸ᶠ[E]) =
      (isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]) *
        (isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E]) := by
    have h0 : indicatorOne (K := E) S * indicatorOne (conjPlace ⁻¹' S) = 0 := by
      rwa [← star_indicatorOne]
    have he : indicatorOne (K := E) T = indicatorOne S + indicatorOne (conjPlace ⁻¹' S) := by
      rw [indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero hS, star_indicatorOne]
    ext : 1
    rw [← IsIdempotentElem.cutGL_add_of_mul_eq_zero _ _ (he ▸ isIdempotentElem_indicatorOne T) h0,
      IsIdempotentElem.val_cutGL, IsIdempotentElem.val_cutGL, he]
  -- `υ` takes the same value at `det g_S` and `det g_{conj S}`, as `υ(conj x) = υ(x)⁻¹`.
  have hυS : υ.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E]))) =
      υ.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne S).cutGL (g : GL m 𝔸ᶠ[E]))) := by
    have h₁ : υ.finitePart (star (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E])))) =
        (υ.finitePart (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL m 𝔸ᶠ[E]))))⁻¹ := by
      rw [finitePart_apply, finitePart_apply, ofFiniteIdele_star, ← ideleClass_smul_mk,
        hυ.apply_conj]
    rwa [finiteAdelicUnitaryGroup.star_det_cutGL_preimage_conjPlace, map_inv, _root_.inv_inj,
      eq_comm] at h₁
  -- `υ` is trivial on the determinant of the integral part of `g` outside `T`.
  have hυK : υ.finitePart (GeneralLinearGroup.det
      (finiteAdelicUnitaryGroup.cut E m Tᶜ hTc g : GL m 𝔸ᶠ[E])) = 1 := by
    rw [finitePart_apply]
    exact hυ.apply_ofFiniteIdele (integralAdelicUnitaryGroup.det_mem_integralUnits ⟨_,
      (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hTc).2 hg⟩)
  conv_lhs => rw [← finiteAdelicUnitaryGroup.cut_mul_cut_compl hT g]
  rw [Subgroup.coe_mul, map_mul, map_mul, hυK, mul_one, finiteAdelicUnitaryGroup.coe_cut, hcut,
    map_mul, map_mul, hυS, sq]

end TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting
