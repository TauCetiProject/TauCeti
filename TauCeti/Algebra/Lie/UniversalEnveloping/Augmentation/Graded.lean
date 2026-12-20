/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.Cofinality

/-!
# Augmentation powers for graded abelian Lie algebras

For an abelian Lie algebra the square of the augmentation ideal detects whether the
grading has bounded support in total degree. This gives a converse to the bounded
generation criterion for cofinality in this case.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

variable {Γ R L : Type*} [AddCommMonoid Γ] [CommRing R] [LieRing L] [LieAlgebra R L]
  [DecidableEq Γ] (ℒ : Γ → Submodule R L) [GradedLieAlgebra ℒ] (d : Γ →+ ℤ)
  (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

local notation "J" => HopfIdeal.toIdeal (HopfIdeal.augmentation R (UniversalEnvelopingAlgebra R L))

/-- A bound on the degrees of nonzero Lie components gives a linear bound for the
degree cutoff needed to reach each augmentation power. -/
theorem degreeFiltration_le_augmentation_pow_of_bounded (k : ℕ)
    (hb : ∀ n, (k : ℤ) < d n → ℒ n = ⊥) (j : ℕ) :
    (degreeFiltration ℒ d hneg).ideal (k * (j - 1) + 1) ≤ J ^ j := by
  let S := Σ n : {n // d n ≤ k}, ℒ n
  let e : S → L := fun s => s.2
  refine degreeFiltration_le_augmentation_pow ℒ d hneg e (fun s => s.1.val) ?_
    (fun s => s.2.property) k (fun s => s.1.property) j
  apply LieSubalgebra.toSubmodule_injective
  apply top_unique
  rw [← (DirectSum.Decomposition.isInternal ℒ).submodule_iSup_eq_top]
  refine iSup_le fun n => ?_
  rcases le_or_gt (d n) k with hn | hn
  · intro x hx
    exact LieSubalgebra.subset_lieSpan (R := R) (L := L) (s := Set.range e)
      ⟨⟨⟨n, hn⟩, ⟨x, hx⟩⟩, rfl⟩
  · rw [hb n hn]
    exact bot_le

variable [IsLieAbelian L]

/-- For an abelian Lie algebra, filtration order strictly above `k` lies in the
augmentation square exactly when all Lie components above `k` vanish. -/
theorem degreeFiltration_le_augmentation_sq_iff (k : ℕ) :
    (degreeFiltration ℒ d hneg).ideal (k + 1) ≤ J ^ 2 ↔
      ∀ n, (k : ℤ) < d n → ℒ n = ⊥ := by
  constructor
  · intro h n hn
    refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr ?_
    have hxJ := h (ι_mem_degreeFiltration ℒ d hneg hx (by omega))
    apply quotient_ι_injective_of_isLieAbelian R L
    simpa only [map_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr hxJ)
  · intro hb
    simpa using degreeFiltration_le_augmentation_pow_of_bounded ℒ d hneg k hb 2

/-- For an abelian Lie algebra, the degree filtration reaches every augmentation power
if and only if the total degrees of the nonzero Lie components are bounded above.
In particular, nonzero generators in every positive degree preclude cofinality. -/
theorem degreeFiltration_le_augmentation_pow_iff_bounded :
    (∀ j : ℕ, ∃ k : ℕ, (degreeFiltration ℒ d hneg).ideal k ≤ J ^ j) ↔
      ∃ k : ℕ, ∀ n, (k : ℤ) < d n → ℒ n = ⊥ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 2
    exact ⟨k, (degreeFiltration_le_augmentation_sq_iff ℒ d hneg k).mp
      (((degreeFiltration ℒ d hneg).antitone (Nat.le_succ k)).trans hk)⟩
  · rintro ⟨k, hb⟩ j
    exact ⟨_, degreeFiltration_le_augmentation_pow_of_bounded ℒ d hneg k hb j⟩

end TauCeti.UniversalEnvelopingAlgebra
