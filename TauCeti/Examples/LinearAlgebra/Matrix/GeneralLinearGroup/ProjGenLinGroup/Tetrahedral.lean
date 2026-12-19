/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Tetrahedral

/-!
# The determinant-kernel criterion for finite groups in odd characteristic: example

The criterion `MonoidHom.hasInvariantLine_ker_det_or_tetrahedral` is stated for any group and any
algebraically closed field with `2 ≠ 0`, with a determinant that is merely nontrivial. This example
specializes it to the setting of Caraiani–Newton, Lemma 5.6.5: a finite group, an algebraically
closed field of odd prime characteristic `p` and a determinant whose image has more than one
element. The line predicate is spelled out as a one-dimensional subspace preserved by every element
of determinant one, and the projective images as ranges of the composite with
`GL(2, K) → PGL(2, K)`.
-/

public section

open Matrix MonoidHom

open scoped MatrixGroups

namespace TauCeti.TetrahedralExamples

/-- The criterion for a finite group in odd characteristic, with a determinant of order greater
than one. -/
example (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {K G : Type*} [Field K] [IsAlgClosed K] [CharP K p]
    [Group G] [Finite G] (ρ : G →* GL (Fin 2) K)
    (hd : 1 < Nat.card (GeneralLinearGroup.det.comp ρ).range)
    (htrace : ∀ g : G, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2) :
    (∃ W : Submodule K (Fin 2 → K), Module.finrank K W = 1 ∧
      ∀ g : G, GeneralLinearGroup.det (ρ g) = 1 →
        ∀ v ∈ W, (ρ g : Matrix (Fin 2) (Fin 2) K) *ᵥ v ∈ W) ∨
    (Nat.card (GeneralLinearGroup.det.comp ρ).range = 3 ∧
      Nonempty ((ProjGenLinGroup.mk.comp ρ).range ≃* alternatingGroup (Fin 4)) ∧
      ¬ (∃ W : Submodule K (Fin 2 → K), Module.finrank K W = 1 ∧
        ∀ g : G, GeneralLinearGroup.det (ρ g) = 1 →
          ∀ v ∈ W, (ρ g : Matrix (Fin 2) (Fin 2) K) *ᵥ v ∈ W) ∧
      Nonempty ((ProjGenLinGroup.mk.comp (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype)).range
        ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 hdvd)
  have hd' : ∃ g, GeneralLinearGroup.det (ρ g) ≠ 1 := by
    by_contra! h
    have hbot : (GeneralLinearGroup.det.comp ρ).range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨g, rfl⟩
      exact h g
    rw [hbot, Subgroup.card_bot] at hd
    exact lt_irrefl 1 hd
  have := hasInvariantLine_ker_det_or_tetrahedral h2 hd' htrace
  rwa [hasInvariantLine_comp_ker_det_subtype_iff, projectiveImage_def, projectiveImage_def] at this

end TauCeti.TetrahedralExamples
