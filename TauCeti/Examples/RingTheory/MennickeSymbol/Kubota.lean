/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.MennickeSymbol.Matrix
public import TauCeti.RingTheory.MennickeSymbol.Kubota

/-!
# Kubota's homomorphism: examples

Concrete checks of Bass–Milnor–Serre Theorem 6.1 (including its final assertion on deeper congruence
levels) over `ℤ` at level `2`:

* `TauCeti.KubotaExamples.kubotaSL_five_mul_fiveTranspose`: multiplicativity and transpose
  inversion give `hs.kubotaSL (five * fiveTranspose) = 1` for `five = [[5, 2], [12, 5]]`.
* Anonymous `example`s verifying triviality on `diag(-1, 1)`, `[[-1, 2], [-2, 3]]`, and the
  level-`2` elementary matrix `[[1, 2], [0, 1]]` directly from `TauCeti.MennickeFirstRowExamples`.
* `TauCeti.KubotaExamples.kubotaGL_conj_transvection_five`: conjugating `five` by the level-`1`
  elementary matrix `[[1, 0], [1, 1]] ∈ E₂(ℤ)` preserves `kubotaGL`.
* `TauCeti.KubotaExamples.kubotaGL_eq_of_orientedRel`: matrices of the form `1 + U diag(2, 1)` and
  `1 + diag(2, 1) U` with `U 0 0` even have the same `kubotaGL` value.
* `TauCeti.KubotaExamples.exists_kubotaSL_four_eq_five`: the final assertion of Theorem 6.1
  produces a matrix in `SL₂(ℤ, 4ℤ)` with the same universal Kubota value in `C_{(2)}` as `five`.
-/

public section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open Ideal Ideal.MennickePair TauCeti.MennickeFirstRowExamples

namespace TauCeti.KubotaExamples

section Symbol

variable {C : Type*} [Group C] {s : MennickePair (span {(2 : ℤ)}) → C}

/-- Multiplicativity and transpose inversion yield `kubotaSL (five * fiveTranspose) = 1`. -/
theorem kubotaSL_five_mul_fiveTranspose (hs : IsMennickeSymbol s) :
    hs.kubotaSL (five * fiveTranspose) = 1 := by
  rw [map_mul, hs.kubotaSL_apply, hs.kubotaSL_apply, map_ofSL_fiveTranspose hs, mul_inv_cancel]

/-- Every Mennicke symbol satisfies `kubotaSL (five * five) = (kubotaSL five) ^ 2`. -/
theorem kubotaSL_five_mul_five (hs : IsMennickeSymbol s) :
    hs.kubotaSL (five * five) = hs.kubotaSL five ^ 2 := by
  rw [map_mul, sq]

-- `kubotaGL` vanishes on `diag(-1, 1) ∈ GL₂(ℤ, 2ℤ)`.
example (hs : IsMennickeSymbol s) : hs.kubotaGL diagNegOne = 1 := by
  rw [hs.kubotaGL_apply]
  exact map_ofGL_diagNegOne hs

-- `kubotaSL` vanishes on `[[-1, 2], [-2, 3]] ∈ SL₂(ℤ, 2ℤ)`.
example (hs : IsMennickeSymbol s) : hs.kubotaSL negOneTwo = 1 := by
  rw [hs.kubotaSL_apply]
  exact map_ofSL_negOneTwo hs

-- `kubotaSL` vanishes on the level-`2` elementary matrix `[[1, 2], [0, 1]]`.
example (hs : IsMennickeSymbol s) :
    hs.kubotaSL ⟨SpecialLinearGroup.transvection zero_ne_one (2 : ℤ),
      (SpecialLinearGroup.transvection_mem_ker_map_quotientMk_iff
        (span {(2 : ℤ)}) zero_ne_one 2).2 (mem_span_singleton.2 dvd_rfl)⟩ = 1 := by
  rw [hs.kubotaSL_apply]
  exact map_ofSL_transvection hs (mem_span_singleton.2 dvd_rfl)

/-- Conjugating `five` by `[[1, 0], [1, 1]] ∈ E₂(ℤ)` preserves `kubotaGL`. -/
theorem kubotaGL_conj_transvection_five (hs : IsMennickeSymbol s)
    (h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {(2 : ℤ)}))).ker)
    (hh : (h : GL (Fin 2) ℤ) = transvectionUnit one_ne_zero (1 : ℤ) *
      (SpecialLinearGroup.kerMapToGL _ five : GL (Fin 2) ℤ) *
      (transvectionUnit one_ne_zero (1 : ℤ))⁻¹) :
    hs.kubotaGL h = hs.kubotaSL five := by
  rw [← hs.kubotaGL_kerMapToGL]
  exact hs.kubotaGL_conj_elementarySubgroup (transvectionUnit_mem_elementarySubgroup one_ne_zero 1)
    hh

/-- Oriented-relation invariance at level `2` for any pair `g, h ∈ GL₂(ℤ, 2ℤ)` of the form
`g = 1 + U diag(2, 1)` and `h = 1 + diag(2, 1) U`, assuming `U 0 0` is even. -/
theorem kubotaGL_eq_of_orientedRel (hs : IsMennickeSymbol s)
    (g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {(2 : ℤ)}))).ker)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : U 0 0 ∈ span {(2 : ℤ)})
    (hg : ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      1 + U * Matrix.diagonal (Pi.mulSingle 0 (2 : ℤ)))
    (hh : ((h : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      1 + Matrix.diagonal (Pi.mulSingle 0 (2 : ℤ)) * U) :
    hs.kubotaGL g = hs.kubotaGL h := by
  refine hs.kubotaGL_eq_of_orientedRel (i₀ := 0) (mem_span_singleton.2 dvd_rfl) ?_
  rw [hg, hh]
  exact orientedRel_one_add_mul hU

end Symbol

/-- By the final assertion of Bass–Milnor–Serre Theorem 6.1, there exists `g ∈ SL₂(ℤ, 4ℤ)` having
the same universal Kubota value in `C_{(2)}` as `five = [[5, 2], [12, 5]]`. -/
theorem exists_kubotaSL_four_eq_five :
    ∃ g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {(4 : ℤ)}))).ker,
      MennickeGroup.kubotaSL
        (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono
          ((span_singleton_le_iff_mem (span {(2 : ℤ)})).2
            (mem_span_singleton.2 ⟨2, by norm_num⟩))) g) =
      MennickeGroup.kubotaSL five := by
  have h42 : span {(4 : ℤ)} ≤ span {(2 : ℤ)} :=
    (span_singleton_le_iff_mem _).2 (mem_span_singleton.2 ⟨2, by norm_num⟩)
  have h4ne : span {(4 : ℤ)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    norm_num
  exact MennickeGroup.kubotaSL_comp_inclusion_surjective h42 h4ne (MennickeGroup.kubotaSL five)

end TauCeti.KubotaExamples
