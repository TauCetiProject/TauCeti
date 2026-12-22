/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Enumeration.Completeness
import Mathlib.Order.Preorder.Finite
import TauCeti.FieldTheory.IntermediateField.Adjoin.PrimitiveElement
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Subfield reduction for Hunter enumeration

In composite degree the small algebraic integer supplied by Hunter's theorem need not generate
the full number field. If the field has no proper nontrivial intermediate field, the absolute
Hunter candidates suffice. Otherwise one can pass to a maximal proper intermediate field `F`.
The discriminant tower formula gives `|discr F| ^ [K : F] ≤ |discr K|`, so a bound on the
absolute discriminant of `K` restricts the possible base fields of the relative enumeration.

The reduction in `exists_mem_hunterCandidates_or_subfield` gives a maximal intermediate field in
the second case, so every element of `K` outside it generates `K` over it.
-/

public section

open Module Matrix NumberField

namespace TauCeti.NumberField

/-- If `K` has absolute discriminant at most `D` and `Γ` is admissible in rank `[K : ℚ] - 1`,
then either an absolute Hunter candidate defines `K` or `K` has a nontrivial maximal proper
intermediate field `F` with `|discr F| ^ [K : F] ≤ D`. The latter field has strictly smaller
absolute degree than `K`. As in Hunter's theorem, admissibility excludes degree one. -/
theorem exists_mem_hunterCandidates_or_subfield (K : Type*) [Field K] [NumberField K]
    {D : ℕ} (hD : |discr K| ≤ D) {Γ : ℝ}
    (hΓ : ∀ A : Matrix (Fin (finrank ℚ K - 1)) (Fin (finrank ℚ K - 1)) ℝ,
      A.PosDef → ∃ x : Fin (finrank ℚ K - 1) → ℤ, x ≠ 0 ∧
        (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) ≤
          Γ * A.det ^ (1 / ((finrank ℚ K : ℝ) - 1))) :
    (∃ P ∈ hunterCandidates (finrank ℚ K) D Γ, P ∈ definingPolys K) ∨
      ∃ F : IntermediateField ℚ K, IsCoatom F ∧ 1 < finrank ℚ F ∧
        finrank ℚ F < finrank ℚ K ∧ (discr F).natAbs ^ finrank F K ≤ D := by
  classical
  by_cases h : ∀ F : IntermediateField ℚ K, F = ⊥ ∨ F = ⊤
  · exact Or.inl (exists_mem_hunterCandidates_of_forall_eq_bot_or_eq_top K h hD hΓ)
  push Not at h
  obtain ⟨E, hEbot, hEtop⟩ := h
  -- The extension is finite and separable, so its intermediate fields form a finite poset.
  obtain ⟨F, hEF, hF⟩ := Finite.exists_le_maximal (p := fun F : IntermediateField ℚ K ↦ F ≠ ⊤)
    hEtop
  have hFbot : F ≠ ⊥ := fun h ↦ hEbot (le_bot_iff.mp (h ▸ hEF))
  have hcoatom : IsCoatom F := ⟨hF.prop, fun G hFG ↦ by
    by_contra hG
    exact hFG.not_ge (hF.2 hG hFG.le)⟩
  have hdegree : 1 < finrank ℚ F := by
    have hne := mt IntermediateField.finrank_eq_one_iff.mp hFbot
    have := finrank_pos (R := ℚ) (M := F)
    omega
  have hlt : finrank ℚ F < finrank ℚ K := by
    by_contra! hle
    exact hF.prop (IntermediateField.eq_of_le_of_finrank_le le_top
      (by simpa only [IntermediateField.finrank_top'] using hle))
  refine Or.inr ⟨F, hcoatom, hdegree, hlt, ?_⟩
  exact (_root_.NumberField.natAbs_discr_pow_finrank_le F K).trans
    (Int.ofNat_le.mp (by rwa [Int.natCast_natAbs]))

end TauCeti.NumberField
