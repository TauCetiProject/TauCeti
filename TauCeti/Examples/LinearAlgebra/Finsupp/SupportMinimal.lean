/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Finsupp.SupportMinimal
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checks for support-minimal vectors

Coefficient vectors over `ℂ` indexed by `Fin 2` and `Fin 3`, standing for virtual characters
expanded in two or three irreducible characters.

* In the line spanned by `(1, 2)` every nonzero vector is support-minimal. The coordinate
  rescaling `(3, 3)` keeps `(1, 2)` in the line, giving `(3, 6)`, while `(3, 5)` gives `(3, 10)`,
  which scalar rigidity excludes from the line: `(3, 10) - 3 • (1, 2) = (0, 4)` would be a nonzero
  vector of smaller support.
* In the span of `(1, 2, 0)` and `(1, 1, 1)` the vector `(1, 1, 1)` is not support-minimal, since
  `(1, 2, 0)` has smaller support; none of the nonempty proper `0/1` partial sums of `(1, 1, 1)`
  lies in the span, so arbitrary coefficients are needed to see this.
* In the whole space, the case where every virtual character is stable, the basis vector `(1, 0)`
  is support-minimal and `(1, 1)` is not.
-/

open Finsupp Submodule

-- In the line spanned by `(1, 2)`, the nonzero vector `3 • (1, 2)` is support-minimal.
example : (ℂ ∙ (single 0 1 + single 1 2 : Fin 2 →₀ ℂ)).IsSupportMinimal
    ((3 : ℂ) • (single 0 1 + single 1 2)) := by
  refine isSupportMinimal_span_singleton_iff.mpr
    ⟨smul_mem _ _ (mem_span_singleton_self _), fun h ↦ ?_⟩
  simpa using congr($h 0)

-- Equal eigenvalues `3, 3` send `(1, 2)` to `(3, 6) = 3 • (1, 2)`, inside the line.
example : (![3, 3] : Fin 2 → ℂ) • (single 0 1 + single 1 2 : Fin 2 →₀ ℂ) ∈
    ℂ ∙ (single 0 1 + single 1 2 : Fin 2 →₀ ℂ) := by
  refine mem_span_singleton.mpr ⟨3, Finsupp.ext fun i ↦ ?_⟩
  fin_cases i <;> simp

-- Unequal eigenvalues `3, 5` send `(1, 2)` to `(3, 10)`, outside the line.
example : (![3, 5] : Fin 2 → ℂ) • (single 0 1 + single 1 2 : Fin 2 →₀ ℂ) ∉
    ℂ ∙ (single 0 1 + single 1 2 : Fin 2 →₀ ℂ) := fun h ↦ by
  have hv : (ℂ ∙ (single 0 1 + single 1 2 : Fin 2 →₀ ℂ)).IsSupportMinimal
      (single 0 1 + single 1 2) :=
    isSupportMinimal_span_singleton_iff.mpr
      ⟨mem_span_singleton_self _, fun h ↦ by simpa using congr($h 0)⟩
  have := hv.apply_eq_apply_of_smul_mem h (i := 0) (j := 1) (by simp) (by simp)
  norm_num at this

-- `(1, 1, 1)` is not support-minimal in the span of `(1, 2, 0)` and `(1, 1, 1)`.
example : ¬ (span ℂ {(single 0 1 + single 1 2 : Fin 3 →₀ ℂ),
    single 0 1 + single 1 1 + single 2 1}).IsSupportMinimal
      (single 0 1 + single 1 1 + single 2 1) := fun h ↦ by
  have hss : (single 0 1 + single 1 2 : Fin 3 →₀ ℂ).support ⊂
      (single 0 1 + single 1 1 + single 2 1 : Fin 3 →₀ ℂ).support := by
    refine Finset.ssubset_iff_of_subset (fun i _ ↦ ?_) |>.mpr ⟨2, by simp, by simp⟩
    fin_cases i <;> simp
  have := h.eq_zero_of_support_ssubset (subset_span (by simp)) hss
  simpa using congr($this 0)

-- In the whole space the basis vector `(1, 0)` is support-minimal ...
example : (⊤ : Submodule ℂ (Fin 2 →₀ ℂ)).IsSupportMinimal (single 0 1) :=
  isSupportMinimal_top_iff.mpr ⟨0, 1, one_ne_zero, rfl⟩

-- ... and `(1, 1)` is not.
example : ¬ (⊤ : Submodule ℂ (Fin 2 →₀ ℂ)).IsSupportMinimal (single 0 1 + single 1 1) := by
  rintro h
  obtain ⟨i, c, -, hi⟩ := isSupportMinimal_top_iff.mp h
  -- The vector `(1, 1)` has nonzero coordinates at both indices, a multiple of a basis vector not.
  have h0 := congr($hi 0)
  have h1 := congr($hi 1)
  fin_cases i <;> simp at h0 h1
