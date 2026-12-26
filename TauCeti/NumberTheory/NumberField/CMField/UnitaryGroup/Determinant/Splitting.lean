/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.SupportedOn

/-!
# Splitting characters at the determinants of finite points

Let `E` be a CM field, `υ` a splitting character of `E`, and `S` a set of finite places containing
no place together with its conjugate. For `g ∈ G_f` integral outside `S ∪ conj S`,
`υ(det g) = υ(det g_S)²`, where `g_S` is the matrix equal to `g` at the places of `S` and to `1`
elsewhere. The cut of `g` along `S ∪ conj S` has determinant `d / conj d` for `d = det g_S`
(`TauCeti.finiteAdelicUnitaryGroup.det_cutGL_union_preimage_conjPlace`), `υ(conj d) = υ(d)⁻¹`, and
`υ` is trivial on the determinant of the integral part of `g` outside `S ∪ conj S`.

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
  -- `υ` is trivial on the determinant of the integral part of `g` outside `T`.
  have hυK : υ.finitePart (GeneralLinearGroup.det
      (finiteAdelicUnitaryGroup.cut E m Tᶜ hTc g : GL m 𝔸ᶠ[E])) = 1 := by
    rw [finitePart_apply]
    exact hυ.apply_ofFiniteIdele (integralAdelicUnitaryGroup.det_mem_integralUnits ⟨_,
      (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hTc).2 hg⟩)
  conv_lhs => rw [← finiteAdelicUnitaryGroup.cut_mul_cut_compl hT g]
  rw [Subgroup.coe_mul, map_mul, map_mul, hυK, mul_one, finiteAdelicUnitaryGroup.coe_cut,
    finiteAdelicUnitaryGroup.det_cutGL_union_preimage_conjPlace hS, map_div,
    hυ.finitePart_star_eq_inv, div_inv_eq_mul, sq]

end TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting
