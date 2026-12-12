/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic
import Mathlib.Combinatorics.Pigeonhole
import TauCeti.InformationTheory.Coding.Bounds.Singleton
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Residual codes

Deleting the support of a codeword `c` gives its residual code. For a nonzero word of
minimum weight the dimension drops by one. Over a finite division ring, the ratios of
a lift to `c` on its support determine how many coordinates each translate cancels.
This bounds the minimum distance of the residual code in terms of the weight of `c`.

The argument follows V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*,
Exercise 4.18.
-/

public section

namespace TauCeti

open Function Set Module

variable {F ι : Type*} [DivisionRing F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {c : ι → F}

/-- Deleting the support of a minimum-weight nonzero word drops dimension by exactly one. -/
theorem finrank_puncture_compl_support_add_one (hc : c ∈ C) (hc₀ : c ≠ 0)
    (hw : hammingNorm c = (C : Set (ι → F)).hammingMinDist) :
    finrank F (puncture C (support c)ᶜ) + 1 = finrank F C := by
  classical
  set s := support c
  have hmem : s.domRestrict c ∈ shorten C s :=
    mem_shorten.mpr ⟨c, hc, fun i hi ↦ notMem_support.mp hi,
      fun j ↦ (domRestrict_apply c s j).symm⟩
  have hS : shorten C s ≠ ⊥ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc₀
    rw [Pi.zero_apply] at hi
    intro h
    have hz : s.domRestrict c = 0 := by simpa [h] using hmem
    apply hi
    simpa only [domRestrict_apply, Pi.zero_apply] using congrFun hz ⟨i, mem_support.mpr hi⟩
  -- Shortening has positive dimension and length equal to its lower bound on distance.
  have hpos := Submodule.finrank_eq_zero.not.mpr hS
  have hd := hammingMinDist_le_hammingMinDist_shorten C s hS
  have hbound := finrank_add_hammingMinDist_le (shorten C s)
  have hcard : Nat.card s = hammingNorm c := natCard_subtype_apply_ne_zero c
  rw [← Nat.card_eq_fintype_card, hcard] at hbound
  have hrank := finrank_shorten_add_finrank_puncture_compl C s
  omega

open Classical in
/-- If deleting the support of a word of weight `m` leaves a nonzero code of minimum
distance `d'`, then `q * d + m ≤ q * (m + d')`, where `d` is the original minimum distance
and `q` is the order of the finite division ring. -/
theorem natCard_mul_hammingMinDist_add_hammingNorm_le_natCard_mul_add_puncture_compl_support
    [Finite F] (hc : c ∈ C) (hD : puncture C (support c)ᶜ ≠ ⊥) :
    Nat.card F * (C : Set (ι → F)).hammingMinDist + hammingNorm c ≤
      Nat.card F * (hammingNorm c +
        (puncture C (support c)ᶜ : Set (↥(support c)ᶜ → F)).hammingMinDist) := by
  classical
  let := Fintype.ofFinite F
  let s := support c
  have hcard : Nat.card s = hammingNorm c := natCard_subtype_apply_ne_zero c
  obtain ⟨y, hy, hy₀, hyw⟩ := exists_hammingNorm_eq_hammingMinDist
    (Submodule.toAddSubgroup_injective.ne hD)
  simp only [Submodule.coe_toAddSubgroup] at hyw
  obtain ⟨x, hx, hxy⟩ := mem_puncture.mp hy
  simp only [← hyw, ← hcard, Nat.card_eq_fintype_card]
  by_contra! hlt
  -- A larger ratio fiber would give a translate of weight below the minimum distance.
  have hlt' : Fintype.card F • ((Fintype.card s : ℤ) + hammingNorm y -
      (C : Set (ι → F)).hammingMinDist) < (Fintype.card s : ℤ) := by
    rw [nsmul_eq_mul, mul_sub, sub_lt_iff_lt_add']
    exact_mod_cast hlt
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_nsmul_lt_card
    (fun i : s ↦ x i / c i) hlt'
  let z := x - a • c
  have hz : sᶜ.domRestrict z = y := by
    funext i
    have hi := notMem_support.mp ((mem_compl_iff s _).mp i.property)
    simp [domRestrict_apply, z, hi, hxy i]
  have hz₀ : z ≠ 0 := by
    intro h
    apply hy₀
    rw [← hz, h]
    funext _
    simp only [domRestrict_apply, Pi.zero_apply]
  have hd := hammingMinDist_le_hammingNorm C.zero_mem (C.sub_mem hx (C.smul_mem a hc)) hz₀
  rw [hammingNorm_eq_domRestrict_add_domRestrict_compl s z, hz] at hd
  have heq (i : s) : s.domRestrict z i = 0 ↔ x i / c i = a := by
    rw [domRestrict_apply, div_eq_iff (mem_support.mp i.property)]
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
  have hcanc := card_filter_eq_zero_add_hammingNorm (s.domRestrict z)
  simp only [heq] at hcanc
  omega

open Classical in
/-- Over a finite division ring of order `q`, deleting the support of a minimum-weight
word leaves a code of minimum distance at least `⌈d / q⌉` if the residual code is nonzero.
Here `d` is the original minimum distance. -/
theorem hammingMinDist_le_natCard_mul_hammingMinDist_puncture_compl_support [Finite F]
    (hc : c ∈ C) (hw : hammingNorm c = (C : Set (ι → F)).hammingMinDist)
    (hD : puncture C (support c)ᶜ ≠ ⊥) :
    (C : Set (ι → F)).hammingMinDist ≤
      Nat.card F * (puncture C (support c)ᶜ : Set (↥(support c)ᶜ → F)).hammingMinDist := by
  simpa only [hw, mul_add, Nat.add_le_add_iff_left] using
    natCard_mul_hammingMinDist_add_hammingNorm_le_natCard_mul_add_puncture_compl_support hc hD

end TauCeti
