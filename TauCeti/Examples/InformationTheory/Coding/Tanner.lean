/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Tanner
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.Tanner.Distance
import TauCeti.InformationTheory.Coding.Tanner.ZigZagFamily

/-!
# Tanner codes on a complete bipartite graph and a single edge

The product of two binary even-weight codes of length three attains the bound
of `TauCeti.mul_le_hammingNorm_of_mem_tannerCode`. The graph is complete bipartite,
so the second singular value is zero. Its nine edges form a square array with even
row and column sums. The smallest nonempty support is a rectangle of four entries.

For the zig-zag family starting at a single vertex with one half-loop, the double
cover has one edge at every step. With the whole space as inner code,
`TauCeti.tannerCode_zigZagFamily` gives a dimension bound of one and a weight bound
of one half on nonzero words.

## References

* Daniel A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025,
  Theorem 29.4.1 (pp. 239–240). Keeping the spectral parameter in the weight bound
  from the proof gives equality here, whereas the half-square bound loses a factor of two.
-/

public section

namespace TauCeti.Examples

/-- The Tanner code on `K₃,₃` with the binary even-weight inner code has minimum
distance four, equal to the square of the inner minimum distance. -/
theorem hammingMinDist_tannerCode_prod_swap_singleParityCheckCode_fin_three :
    (tannerCode Prod.swap (singleParityCheckCode (ZMod 2) (Fin 3)) :
      Set (Fin 3 × Fin 3 → ZMod 2)).hammingMinDist = 4 := by
  let C := singleParityCheckCode (ZMod 2) (Fin 3)
  let x : Fin 3 × Fin 3 → ZMod 2 := fun p ↦ if p.1 ≠ 2 ∧ p.2 ≠ 2 then 1 else 0
  have hx : x ∈ tannerCode Prod.swap C := by
    simp only [mem_tannerCode, C, mem_singleParityCheckCode, x]
    decide
  have hw : hammingNorm x = 4 := by
    dsimp only [x]
    decide
  have hx0 := hammingNorm_ne_zero_iff.mp (hw.trans_ne (by decide))
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm (zero_mem _) hx hx0).trans_eq hw) ?_
  have hne : (tannerCode Prod.swap C).toAddSubgroup ≠ ⊥ :=
    Submodule.toAddSubgroup_eq_bot.not.mpr ((Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne]
  have hC : ∀ c ∈ C, c ≠ 0 → (2 / 3 : ℝ) * Fintype.card (Fin 3) ≤ hammingNorm c := by
    intro c hc hc0
    have he : BinaryCode.IsEven C := BinaryCode.isEven_iff_le_singleParityCheckCode.mpr le_rfl
    have hval : (2 / 3 : ℝ) * Fintype.card (Fin 3) = 2 := by norm_num
    rw [hval]
    exact_mod_cast he.two_le_hammingNorm hc hc0
  intro y hy hy0
  have h := mul_le_hammingNorm_of_mem_tannerCode (ε := 0) Prod.swap_bijective
    (by norm_num) hC (by simp) ((Submodule.mem_toAddSubgroup _).mp hy) hy0
  have hfour : (2 / 3 : ℝ) * (2 / 3 - 0) * Fintype.card (Fin 3) * Fintype.card (Fin 3) = 4 := by
    norm_num
  rw [hfour] at h
  exact_mod_cast h

/-- The bounds for the single half-loop with a full inner code at every index. -/
example {F : Type*} [DivisionRing F] [DecidableEq F] (e : (Fin 2 → Unit × Unit) ≃ Unit) (n : ℕ) :
    2 ≤ Module.finrank F (tannerCode (zigZagFamily id e n) (⊤ : LinearCode F (Unit × Unit))) + 1 ∧
      ∀ x ∈ tannerCode (zigZagFamily id e n) (⊤ : LinearCode F (Unit × Unit)),
        x ≠ 0 → (1 / 2 : ℝ) ≤ hammingNorm x := by
  have hc : ∀ c ∈ (⊤ : LinearCode F (Unit × Unit)), c ≠ 0 →
      (1 : ℝ) * Fintype.card (Unit × Unit) ≤ hammingNorm c := by
    intro c _ hc0
    simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_iff.mpr (hammingNorm_pos_iff.mpr hc0))
  have ht := tannerCode_zigZagFamily (H := id) (by simp [Function.Involutive]) e
    (by simp) (by norm_num) hc n
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [Fintype.card_unit, Fintype.card_prod, one_pow, Nat.cast_one, mul_one, one_mul,
    finrank_top, Module.finrank_fintype_fun_eq_card, hhalf] using ht

end TauCeti.Examples
