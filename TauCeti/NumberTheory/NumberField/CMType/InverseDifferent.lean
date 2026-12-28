/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar

import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMType.Generalized.PositiveCone
import TauCeti.NumberTheory.NumberField.Discriminant.Different

/-!
# Purely imaginary elements in the inverse different of a CM field

Given a CM number field `E` with a CM type `Φ`, an integer `γ ∈ 𝓞 E` with `γ ^ 2 = -1`, trivial
relative different `differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`, and a nonzero natural number `s`, this file
constructs a purely imaginary element `ξ` in the inverse different of `E` with positive imaginary
parts under `Φ` such that `m ξ = s c - 1` for some `m ∈ differentIdeal ℤ (𝓞 E)` and `c ∈ 𝓞 E`.

## Main results

* `TauCeti.exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one`: existence of `ξ` in the
  inverse different with `conj ξ = -ξ`, `Im φ(ξ) > 0` for `φ ∈ Φ`, and `m ξ = s c - 1`.

## References

* Adapted from `New.Variety.exists_star_eq_neg_and_im_pos` in
  `Lib/Shimura/IntegralModel/PELDataExistence.lean` in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic, PBC). The choice of imaginary shift uses
  `TauCeti.GeneralizedCMType.exists_ringOfIntegers_mem_positiveImaginaryCone` and
  `TauCeti.CMType.exists_nat_im_add_mul_pos` instead of an adelic fundamental domain.
-/

public section

noncomputable section

open FractionalIdeal Ideal IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Existence of a purely imaginary parameter `ξ` in the inverse different.** Given a CM type `Φ`
of `E`, an integer `γ ∈ 𝓞 E` with `γ ^ 2 = -1`, trivial relative different
`differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`, and `s ≠ 0`, there exist `ξ ∈ E`, `c ∈ 𝓞 E`, and
`m ∈ differentIdeal ℤ (𝓞 E)` such that:
* `conj ξ = -ξ` and `Im φ(ξ) > 0` for every `φ ∈ Φ`;
* `ξ` lies in the inverse different, i.e., `ψ_f(ξ u) = 1` for all `u ∈ Ô`;
* `m ξ = s c - 1`. -/
theorem exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one (Φ : CMType E) {γ : 𝓞 E}
    (hγ : γ ^ 2 = -1)
    (hdiff : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤) {s : ℕ} (hs : s ≠ 0) :
    ∃ (ξ : E) (c : 𝓞 E),
      complexConj E ξ = -ξ ∧
      (∀ φ : Φ, 0 < ((φ : E →+* ℂ) ξ).im) ∧
      (∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] ξ * u) = 1) ∧
      ∃ m ∈ differentIdeal ℤ (𝓞 E),
        algebraMap (𝓞 E) E (s * c - 1) = algebraMap (𝓞 E) E m * ξ := by
  let F := maximalRealSubfield E
  have hγ_conj : ringOfIntegersComplexConj E γ = -γ :=
    ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hγ
  have hγ_sq_E : (γ : E) * (γ : E) = -1 := by
    have := congrArg (algebraMap (𝓞 E) E) hγ
    simpa [sq] using this
  obtain ⟨cF, μ, a, hμ, ha, hx_add⟩ :=
    NumberField.exists_add_mul_mem_dual_one_eq_one (s := (s : 𝓞 F)) (Nat.cast_ne_zero.mpr hs)
  obtain ⟨z₀, hz₀⟩ := (GeneralizedCMType.ofCMType Φ).exists_ringOfIntegers_mem_positiveImaginaryCone
  rw [GeneralizedCMType.mem_positiveImaginaryCone_iff_complexConj_eq_neg] at hz₀
  obtain ⟨hz₀_conj, hz₀_im⟩ := hz₀
  have hsz₀_im : ∀ φ : Φ, 0 < ((φ : E →+* ℂ) ((s : E) * (z₀ : E))).im := fun φ ↦ by
    have hφ1 : GeneralizedCMType.ofCMType Φ (φ : E →+* ℂ) = 1 :=
      GeneralizedCMType.ofCMType_apply_eq_one_iff.mpr φ.property
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) (hz₀_im φ hφ1)
  obtain ⟨k, hk⟩ := Φ.exists_nat_im_add_mul_pos (algebraMap F E a * (γ : E)) ((s : E) * (z₀ : E))
    hsz₀_im
  let ξ : E := algebraMap F E a * (γ : E) + (k : E) * ((s : E) * (z₀ : E))
  let m : 𝓞 E := γ * algebraMap (𝓞 F) (𝓞 E) μ
  let c : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) cF + m * (k : 𝓞 E) * z₀
  refine ⟨ξ, c, ?_, hk, ?_, m, ?_, ?_⟩
  · have ha_conj : complexConj E (algebraMap F E a) = algebraMap F E a :=
      AlgEquiv.commutes (complexConj E) a
    have hγE : complexConj E (γ : E) = -(γ : E) := by
      rw [← coe_ringOfIntegersComplexConj, hγ_conj]
      simp only [RingOfIntegers.coe_eq_algebraMap, map_neg]
    simp only [ξ, map_add, map_mul, map_natCast, ha_conj, hγE, hz₀_conj]
    ring
  · have hγ_mem : (γ : E) ∈ dual (𝓞 F) F (1 : FractionalIdeal (𝓞 E)⁰ E) :=
      FractionalIdeal.one_le_dual_one (𝓞 F) F (coe_mem_one (𝓞 E)⁰ γ)
    have hξ_mem : ξ ∈ (dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) :=
      Submodule.add_mem _ (by
        rw [← Algebra.smul_def]
        exact smul_mem_dual_one ℤ ℚ _ _ _ _ ha hγ_mem) (by
        have hint : (k : E) * ((s : E) * (z₀ : E)) =
            algebraMap (𝓞 E) E ((k : 𝓞 E) * ((s : 𝓞 E) * z₀)) := by simp
        rw [hint]
        exact FractionalIdeal.one_le_dual_one ℤ ℚ (coe_mem_one (𝓞 E)⁰ _))
    exact (forall_finiteAdeleAddChar_mul_eq_one_iff (algebraMap E 𝔸ᶠ[E] ξ)).mpr
      ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hξ_mem)
  · rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E), hdiff, top_mul]
    exact Ideal.mul_mem_left _ γ (Ideal.mem_map_of_mem _ hμ)
  · have hx_E : (s : E) * algebraMap (𝓞 F) E cF + algebraMap (𝓞 F) E μ * algebraMap F E a = 1 := by
      have h := congrArg (algebraMap F E) hx_add
      simp only [map_add, map_mul, map_natCast, map_one, ← IsScalarTower.algebraMap_apply] at h
      exact h
    simp only [c, m, ξ, map_sub, map_add, map_mul, map_natCast, map_one,
      ← IsScalarTower.algebraMap_apply]
    linear_combination hx_E - algebraMap (𝓞 F) E μ * algebraMap F E a * hγ_sq_E

end TauCeti
