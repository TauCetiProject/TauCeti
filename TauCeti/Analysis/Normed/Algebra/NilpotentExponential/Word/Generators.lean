/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Word.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Bounds on generators of exponential words

A common norm bound on the generators is unchanged under reversal and
negation. Scalar multiplication changes the bound by the norm of the scalar.
-/

public section

namespace TauCeti.ExpWord

variable {K R : Type*} [NormedField K] [SeminormedRing R] [NormedAlgebra K R]
  {A : Submodule K R}

/-- Every generator in the list `l` has norm at most `M`. -/
def WordBound (l : List A) (M : ℝ) : Prop := ∀ x ∈ l, ‖x.val‖ ≤ M

section WordBound

variable {l m : List A} {M N : ℝ}

theorem wordBound_iff : WordBound l M ↔ ∀ x ∈ l, ‖x.val‖ ≤ M := Iff.rfl

@[simp] theorem wordBound_nil : WordBound (A := A) [] M := by simp [wordBound_iff]

@[simp] theorem wordBound_cons_iff {x : A} :
    WordBound (x :: l) M ↔ ‖x.val‖ ≤ M ∧ WordBound l M := by
  simp [wordBound_iff]

theorem WordBound.norm_le (h : WordBound l M) {x : A} (hx : x ∈ l) : ‖x.val‖ ≤ M :=
  h x hx

theorem WordBound.mono (h : WordBound l M) (hle : M ≤ N) : WordBound l N :=
  fun x hx ↦ (h x hx).trans hle

theorem WordBound.append (hl : WordBound l M) (hm : WordBound m N) :
    WordBound (l ++ m) (max M N) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact le_max_of_le_left (hl _ hx)
  · exact le_max_of_le_right (hm _ hx)

theorem WordBound.reverseNeg (hl : WordBound l M) :
    WordBound (TauCeti.ExpWord.reverseNeg l) M := by
  intro x hx
  simpa only [Submodule.coe_neg, norm_neg] using hl _ (mem_reverseNeg.mp hx)

theorem WordBound.smul (hl : WordBound l M) (t : K) :
    WordBound (l.map (fun x ↦ t • x)) (‖t‖ * M) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [Submodule.coe_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hl _ hy) (norm_nonneg _)

theorem exists_wordBound (l : List A) : ∃ M : ℝ, 0 ≤ M ∧ WordBound l M := by
  refine ⟨(l.map fun x ↦ ‖x.val‖).sum, List.sum_nonneg (by simp), fun x hx ↦ ?_⟩
  exact List.single_le_sum (by simp) _ (List.mem_map_of_mem hx)

end WordBound

end TauCeti.ExpWord
