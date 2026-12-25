/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic

/-!
# Isomorphisms between finite direct sums of graded modules

Over finite index types a degreewise direct sum of internally graded modules has the product of
the underlying modules as its underlying module. A linear equivalence of two such products which
preserves and reflects componentwise degrees is therefore an isomorphism of the graded direct
sums (`TauCeti.GradedModuleCat.directSumIsoMk`). The two index types may be different.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.GradedModuleCat

universe uk uA v w

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {J J' : Type w} [Fintype J] [Fintype J']
  {M : J → GradedModuleCat.{max w v} 𝒜} {N : J' → GradedModuleCat.{max w v} 𝒜}
  (Φ : (∀ j, M j) ≃ₗ[A] ∀ j', N j')
  (hΦ : ∀ p x, (∀ j, x j ∈ (M j).grading.piece p) ↔ ∀ j', Φ x j' ∈ (N j').grading.piece p)

/-- An isomorphism of finite graded direct sums, from a linear equivalence of the products of the
underlying modules which preserves and reflects componentwise degrees. -/
def directSumIsoMk : directSumObj M ≅ directSumObj N :=
  isoMk (((DirectSum.linearEquivFunOnFintype A J fun j ↦ M j).trans Φ).trans
    (DirectSum.linearEquivFunOnFintype A J' fun j ↦ N j).symm) fun p x ↦ by
      rw [InternalGrading.directSum_piece, InternalGrading.directSum_piece,
        InternalGrading.mem_directSumPiece_iff, InternalGrading.mem_directSumPiece_iff]
      refine (hΦ p (DirectSum.linearEquivFunOnFintype A J (fun j ↦ M j) x)).trans
        (forall_congr' fun j' ↦ ?_)
      have h := congrFun ((DirectSum.linearEquivFunOnFintype A J' fun j ↦ N j).apply_symm_apply
        (Φ (DirectSum.linearEquivFunOnFintype A J (fun j ↦ M j) x))) j'
      exact iff_of_eq (congrArg (· ∈ (N j').grading.piece p) h.symm)

@[simp]
theorem directSumIsoMk_hom_apply (x : directSumObj M) (j' : J') :
    (directSumIsoMk Φ hΦ).hom.hom x j' = Φ (fun j ↦ x j) j' := (rfl)

@[simp]
theorem directSumIsoMk_inv_apply (y : directSumObj N) (j : J) :
    (directSumIsoMk Φ hΦ).inv.hom y j = Φ.symm (fun j' ↦ y j') j := (rfl)

end TauCeti.GradedModuleCat
