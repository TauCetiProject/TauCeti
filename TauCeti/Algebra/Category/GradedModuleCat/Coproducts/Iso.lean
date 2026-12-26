/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
import TauCeti.Algebra.DirectSum.Module

/-!
# Isomorphisms between finite direct sums of graded modules

Over finite index types a degreewise direct sum of internally graded modules has the product of
the underlying modules as its underlying module. A linear equivalence of two such products which
preserves and reflects componentwise degrees is therefore an isomorphism of the graded direct
sums (`LinearEquiv.toGradedDirectSumIso`). The two index types may be different.
-/

public section

noncomputable section

open CategoryTheory

namespace LinearEquiv

open TauCeti TauCeti.GradedModuleCat

universe uk uA v w

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {J J' : Type w} [Fintype J] [Fintype J']
  {M : J → GradedModuleCat.{max w v} 𝒜} {N : J' → GradedModuleCat.{max w v} 𝒜}
  (Φ : (∀ j, M j) ≃ₗ[A] ∀ j', N j')
  (hΦ : ∀ p x, (∀ j, x j ∈ (M j).grading.piece p) ↔ ∀ j', Φ x j' ∈ (N j').grading.piece p)

/-- An isomorphism of finite graded direct sums, from a linear equivalence of the products of the
underlying modules which preserves and reflects componentwise degrees. -/
def toGradedDirectSumIso : directSumObj M ≅ directSumObj N := by
  let e := (((DirectSum.linearEquivFunOnFintype A J fun j ↦ M j).trans Φ).trans
    (DirectSum.linearEquivFunOnFintype A J' fun j ↦ N j).symm)
  refine isoMk e fun p x ↦ ?_
  have he (j' : J') : (e x) j' = Φ (fun j ↦ x j) j' := by
    simp only [e, LinearEquiv.trans_apply]
    exact DirectSum.linearEquivFunOnFintype_symm_apply (M := fun j ↦ N j) A J' _ j'
  rw [InternalGrading.directSum_piece, InternalGrading.directSum_piece,
    InternalGrading.mem_directSumPiece_iff, InternalGrading.mem_directSumPiece_iff]
  simpa only [he] using hΦ p (fun j ↦ x j)

@[simp]
theorem toGradedDirectSumIso_hom_apply (x : directSumObj M) (j' : J') :
    (toGradedDirectSumIso Φ hΦ).hom.hom x j' = Φ (fun j ↦ x j) j' := by
  rw [toGradedDirectSumIso, isoMk_hom_hom]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  exact DirectSum.linearEquivFunOnFintype_symm_apply (M := fun j ↦ N j) A J' _ j'

@[simp]
theorem toGradedDirectSumIso_inv_apply (y : directSumObj N) (j : J) :
    (toGradedDirectSumIso Φ hΦ).inv.hom y j = Φ.symm (fun j' ↦ y j') j := by
  rw [toGradedDirectSumIso, isoMk_inv_hom]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]
  exact DirectSum.linearEquivFunOnFintype_symm_apply (M := fun j ↦ M j) A J _ j

end LinearEquiv
