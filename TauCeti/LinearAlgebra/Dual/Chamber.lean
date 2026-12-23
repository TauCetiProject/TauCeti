/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Positive systems of linear functionals and closed chambers

Let `Φ` be a finite set of nonzero functionals, stable under negation, on a vector space `V` over a
linearly ordered field,
such as the set of restricted roots of a maximal abelian subspace `V = 𝔞` of `𝔭`. A subset
`Φ⁺ ⊆ Φ` is the set of the `μ ∈ Φ` positive at some `H₀ : V` on which no `μ ∈ Φ` vanishes exactly
when

* for every `μ ∈ Φ`, `μ ∈ Φ⁺` or `-μ ∈ Φ⁺`; and
* the closed chamber `{X | ∀ μ ∈ Φ⁺, 0 ≤ μ X}` spans `V`

(`TauCeti.exists_eq_setOf_pos_iff`). The first form is the one used to construct positive systems,
the second is the usual list of conditions on a system of positive restricted roots with its closed
positive chamber.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open Module

namespace TauCeti

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

/-- **The closed chamber of a positive system spans**: if the finitely many functionals `μ ∈ S` are
positive at `H₀`, the cone `{X | ∀ μ ∈ S, 0 ≤ μ X}` spans `V`. -/
theorem span_setOf_forall_nonneg_eq_top {S : Set (Dual K V)} (hS : S.Finite) {H₀ : V}
    (hH₀ : ∀ μ ∈ S, 0 < μ H₀) : Submodule.span K {X : V | ∀ μ ∈ S, 0 ≤ μ X} = ⊤ := by
  -- the cone contains `X + t H₀` for every `X` and large `t`
  refine eq_top_iff.2 fun X _ ↦ ?_
  obtain ⟨t, ht⟩ := (hS.image fun μ ↦ -(μ X) / μ H₀).bddAbove
  have hmem : X + t • H₀ ∈ Submodule.span K {X : V | ∀ μ ∈ S, 0 ≤ μ X} := by
    refine Submodule.subset_span fun μ hμ ↦ ?_
    have h := (div_le_iff₀ (hH₀ μ hμ)).1 (ht ⟨μ, hμ, rfl⟩)
    rw [map_add, map_smul, smul_eq_mul]
    linarith
  have hH : H₀ ∈ Submodule.span K {X : V | ∀ μ ∈ S, 0 ≤ μ X} :=
    Submodule.subset_span fun μ hμ ↦ (hH₀ μ hμ).le
  simpa using sub_mem hmem (Submodule.smul_mem _ t hH)

/-- **Positive systems from chambers.** Let `Φ` be a finite set of nonzero functionals, stable under
negation. A subset `P` is the set of the `μ ∈ Φ` positive at some `H₀` on which no `μ ∈ Φ` vanishes
exactly when `P` contains `μ` or `-μ` for every `μ ∈ Φ` and the closed chamber
`{X | ∀ μ ∈ P, 0 ≤ μ X}` spans. -/
theorem exists_eq_setOf_pos_iff {Φ P : Set (Dual K V)} (hΦ : Φ.Finite) (h0 : ∀ μ ∈ Φ, μ ≠ 0)
    (hneg : ∀ μ ∈ Φ, -μ ∈ Φ) (hP : P ⊆ Φ) :
    (∃ H₀ : V, (∀ μ ∈ Φ, μ H₀ ≠ 0) ∧ P = {μ ∈ Φ | 0 < μ H₀}) ↔
      (∀ μ ∈ Φ, μ ∈ P ∨ -μ ∈ P) ∧ Submodule.span K {X : V | ∀ μ ∈ P, 0 ≤ μ X} = ⊤ := by
  constructor
  · rintro ⟨H₀, hne, rfl⟩
    refine ⟨fun μ hμ ↦ ?_, span_setOf_forall_nonneg_eq_top (hΦ.subset fun _ h ↦ h.1)
      fun _ h ↦ h.2⟩
    rcases (hne μ hμ).lt_or_gt with h | h
    · exact .inr ⟨hneg μ hμ, by simpa using h⟩
    · exact .inl ⟨hμ, h⟩
  · rintro ⟨hsign, hspan⟩
    -- every `μ ∈ P` is positive somewhere on the chamber; add up such points
    have hex : ∀ μ ∈ P, ∃ X : V, (∀ ν ∈ P, 0 ≤ ν X) ∧ 0 < μ X := fun μ hμ ↦ by
      by_contra! h
      refine h0 μ (hP hμ) (LinearMap.ext fun X ↦ ?_)
      have hle : Submodule.span K {X : V | ∀ ν ∈ P, 0 ≤ ν X} ≤ LinearMap.ker μ :=
        Submodule.span_le.2 fun X hX ↦ le_antisymm (h X hX) (hX μ hμ)
      exact LinearMap.mem_ker.1 (hle (hspan ▸ Submodule.mem_top))
    choose! X hX hpos using hex
    have hPfin : P.Finite := hΦ.subset hP
    have hH₀ : ∀ μ ∈ P, 0 < μ (∑ ν ∈ hPfin.toFinset, X ν) := fun μ hμ ↦ by
      rw [map_sum]
      exact Finset.sum_pos' (fun ν hν ↦ hX ν (hPfin.mem_toFinset.1 hν) μ hμ)
        ⟨μ, hPfin.mem_toFinset.2 hμ, hpos μ hμ⟩
    refine ⟨_, fun μ hμ ↦ ?_, Set.Subset.antisymm (fun μ hμ ↦ ⟨hP hμ, hH₀ μ hμ⟩) fun μ hμ ↦ ?_⟩
    · rcases hsign μ hμ with h | h
      · exact (hH₀ μ h).ne'
      · exact fun h' ↦ (hH₀ _ h).ne' (by rw [LinearMap.neg_apply, h', neg_zero])
    · refine (hsign μ hμ.1).resolve_right fun h ↦ ?_
      have := hH₀ _ h
      rw [LinearMap.neg_apply] at this
      linarith [hμ.2]

end TauCeti
