/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces

/-!
# Determinants of finite points supported on a set of places and its conjugate

Let `E` be a CM field, `S` a set of finite places disjoint from its conjugate, and `g ∈ G_f` an
element of the finite adelic unitary group. Let `g_S` be the matrix equal to `g` at the places of
`S` and to `1` elsewhere, and `d = det g_S`.

The cut of `g` along `S ∪ conj S` is the product of `g_S` and the cut `g_{conj S}` of `g` along
`conj S`. As `g` is unitary, `conj (det g_{conj S}) = d⁻¹`, so the cut along `S ∪ conj S` has
determinant `d / conj d`. If `g` is equal to `1` outside `S ∪ conj S`, it is its own cut, so
`det g = d / conj d`, and the determinant of `(1, g) ∈ G(s)` is the norm-one idele `d / conj d`
(`TauCeti.ideleDivConj`).

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.det_cutGL_union_preimage_conjPlace`: the cut of `g` along
  `S ∪ conj S` has determinant `det g_S / conj (det g_S)`.
* `TauCeti.finiteAdelicUnitaryGroup.det_eq_div_star_of_mem_supportedOn`:
  `det g = det g_S / conj (det g_S)` for `g` equal to `1` outside `S ∪ conj S`.
* `TauCeti.adelicUnitaryGroup.det_ofFinite_eq_ideleDivConj_of_mem_supportedOn`: the determinant of
  `(1, g)` is `d / conj d` for the idele `d` with finite part `det g_S` and infinite part `1`.

## Attribution

This is the determinant step in the characters of `New.pairWeil_schrodingerOp_of_mem_supportedOn`
in `grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean (https://github.com/lsernau/grh-lean
at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {S : Set (HeightOneSpectrum (𝓞 E))}

/-- **The determinant of the cut along `S ∪ conj S`**: for `S` disjoint from its conjugate
(`e_S · conj e_S = 0`) and `g ∈ G_f`, the cut of `g` along `S ∪ conj S` has determinant
`det g_S / conj (det g_S)`, where `g_S` is the matrix equal to `g` at the places of `S` and to `1`
elsewhere. -/
theorem det_cutGL_union_preimage_conjPlace
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : finiteAdelicUnitaryGroup E n) :
    GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S ∪ conjPlace ⁻¹' S)).cutGL (g : GL n 𝔸ᶠ[E])) =
      GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E])) /
        star (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) := by
  -- The cut along `S ∪ conj S` is the product of the cuts along `S` and `conj S`.
  have hcut : (isIdempotentElem_indicatorOne (S ∪ conjPlace ⁻¹' S)).cutGL (g : GL n 𝔸ᶠ[E]) =
      (isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]) *
        (isIdempotentElem_indicatorOne (conjPlace ⁻¹' S)).cutGL (g : GL n 𝔸ᶠ[E]) := by
    have h0 : indicatorOne (K := E) S * indicatorOne (conjPlace ⁻¹' S) = 0 := by
      rwa [← star_indicatorOne]
    ext : 1
    rw [← IsIdempotentElem.cutGL_add_of_mul_eq_zero _ _ h0, IsIdempotentElem.val_cutGL,
      IsIdempotentElem.val_cutGL, indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero hS,
      star_indicatorOne]
  rw [hcut, map_mul, div_eq_mul_inv, ← star_inv, ← star_det_cutGL_preimage_conjPlace, star_star]

/-- **The determinant of a finite point supported on `S ∪ conj S`**: for `S` disjoint from its
conjugate and `g ∈ G_f` equal to `1` outside `S ∪ conj S`, `det g = det g_S / conj (det g_S)`,
where `g_S` is the matrix equal to `g` at the places of `S` and to `1` elsewhere. -/
theorem det_eq_div_star_of_mem_supportedOn
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {g : finiteAdelicUnitaryGroup E n} (hg : g ∈ supportedOn E n (S ∪ conjPlace ⁻¹' S)) :
    GeneralLinearGroup.det (g : GL n 𝔸ᶠ[E]) =
      GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E])) /
        star (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) := by
  rw [← det_cutGL_union_preimage_conjPlace hS, cutGL_indicatorOne_eq_self_of_mem_supportedOn hg]

end finiteAdelicUnitaryGroup

namespace adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}

/-- **The determinant of `(1, g)` for `g` supported on `S ∪ conj S`** is the norm-one idele
`d / conj d`, where `S` is disjoint from its conjugate and `d` is the idele with finite part
`det g_S` and infinite part `1`, for `g_S` the matrix equal to `g` at the places of `S` and to `1`
elsewhere. -/
theorem det_ofFinite_eq_ideleDivConj_of_mem_supportedOn
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S)) :
    det E s (ofFinite E s g) = ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E
      (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E])))) :=
  Subtype.ext <| by
    rw [coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOne,
      finiteAdelicUnitaryGroup.det_eq_div_star_of_mem_supportedOn hS hg,
      coe_ideleDivConj_ofFiniteIdele]

end adelicUnitaryGroup

end TauCeti
