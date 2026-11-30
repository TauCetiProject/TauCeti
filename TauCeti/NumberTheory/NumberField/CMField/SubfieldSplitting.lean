/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Inertia
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.Ideal.Pointwise

/-!
# Splitting in a CM extension from splitting in a CM subfield

If a rational prime splits completely in a CM subfield `K` of `E`, all places above it in the
maximal real subfield `E⁺` split in `E`. Complex conjugation already moves the prime below on
`K`, so it must move the prime of `E`. No unramifiedness over `ℚ` in the larger field is needed.
-/

public section

open NumberField
open scoped Pointwise

namespace Ideal

/-- A prime `w` of `E⁺` splits in `E` if the rational prime below it splits completely in a CM
subfield `K` of `E`. This applies even when `w` ramifies over `ℤ`. -/
theorem ncard_primesOver_eq_two_of_splitsIn_cmSubfield
    {K E : Type*} [Field K] [NumberField K] [IsCMField K]
    [Field E] [NumberField E] [IsCMField E] [Algebra K E]
    (w : Ideal (𝓞 (maximalRealSubfield E))) [w.IsPrime]
    (hsplit : ((w.under ℤ).primesOver (𝓞 K)).ncard = Module.finrank ℤ (𝓞 K)) :
    (w.primesOver (𝓞 E)).ncard = 2 := by
  obtain ⟨⟨Q, hQprime, hQw⟩⟩ := w.nonempty_primesOver (S := 𝓞 E)
  have := hQprime
  have := hQw
  rw [Ideal.over_def Q w, Ideal.under_under] at hsplit
  let q := Q.under (𝓞 K)
  let q₀ := q.under (𝓞 (maximalRealSubfield K))
  have : q.IsPrime := Ideal.IsPrime.under (𝓞 K) Q
  have : q.LiesOver (Q.under ℤ) := ⟨(Ideal.under_under (B := 𝓞 K) Q).symm⟩
  obtain ⟨he, hf⟩ :=
    ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (Q.under ℤ) q hsplit
  rw [ramificationIdx_tower q₀ q, mul_eq_one] at he
  rw [inertiaDeg_tower q₀ q, mul_eq_one] at hf
  have hq : IsCMField.complexConj K • q ≠ q := fun h ↦ by
    have := (IsCMField.inertiaDeg_eq_two_iff_complexConj_smul_eq q he.2).2 h
    simp [hf.2] at this
  have hconj (x : 𝓞 K) :
      algebraMap (𝓞 K) (𝓞 E) (IsCMField.complexConj K • x) =
        IsCMField.complexConj E • algebraMap (𝓞 K) (𝓞 E) x := by
    apply FaithfulSMul.algebraMap_injective (𝓞 E) E
    simp only [algebraMap_smul_eq_apply, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 K) K E, IsCMField.complexConj_algebraMap]
  have hQ : IsCMField.complexConj E • Q ≠ Q := fun h ↦
    hq ((Ideal.under_smul_eq_smul_under hconj Q).symm.trans (congrArg (Ideal.under (𝓞 K)) h))
  have hcard : Nat.card (E ≃ₐ[maximalRealSubfield E] E) = 2 :=
    (IsGalois.card_aut_eq_finrank _ _).trans (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
  rw [← hcard, ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot _ w Q]
  apply le_antisymm _ bot_le
  intro σ hσ
  rcases IsCMField.eq_one_or_eq_complexConj σ with rfl | rfl
  · exact Subgroup.one_mem _
  · exact (hQ (MulAction.mem_stabilizer_iff.mp hσ)).elim

end Ideal
