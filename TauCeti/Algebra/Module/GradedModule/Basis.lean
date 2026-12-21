/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.DirectSum.Basis
public import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension

/-!
# Counting homogeneous basis vectors

A homogeneous basis restricts to a basis in each degree. Consequently the dimension of a
homogeneous piece counts basis vectors of that degree, and the graded dimension of a finite
homogeneous basis is the sum of its degree monomials. The same holds for a family of submodules
with a `DirectSum.Decomposition` (`TauCeti.InternalGrading.basisDecompositionPiece`).
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

variable {R M ι α : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (G : InternalGrading R M ι) (b : Module.Basis α R M) (d : α → ι)
  (hb : ∀ a, b a ∈ G.piece (d a))

include hb

/-- Each graded piece is spanned by the basis vectors of that degree. -/
theorem piece_eq_span_basis (p : ι) :
    G.piece p = Submodule.span R (Set.range fun a : {a // d a = p} ↦ b a.val) := by
  classical
  have hr : Set.range (fun a : {a // d a = p} ↦ b a.val) = b '' {a | d a = p} := by
    ext x
    simp
  rw [hr]
  apply le_antisymm
  · intro x hx
    rw [b.mem_span_image]
    intro a ha
    rw [Set.mem_ofPred_eq]
    by_contra h
    have hz := b.repr_decompose_apply_of_mem hb x a
    rw [DirectSum.decompose_of_mem_ne _ hx (Ne.symm h)] at hz
    exact (Finsupp.mem_support_iff.mp ha) (by simpa using hz.symm)
  · apply Submodule.span_le.2
    rintro _ ⟨a, ha, rfl⟩
    exact ha ▸ hb a

/-- The basis vectors of a given degree form a basis of that homogeneous piece. -/
def basisPiece (p : ι) : Module.Basis {a // d a = p} R (G.piece p) :=
  (Module.Basis.span (b.linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (G.piece_eq_span_basis b d hb p).symm)

/-- The restricted homogeneous basis has the same vectors as the original basis. -/
@[simp]
theorem coe_basisPiece_apply (p : ι) (a : {a // d a = p}) :
    (G.basisPiece b d hb p a : M) = b a.val := by
  simp [basisPiece]

/-- The rank of a homogeneous piece counts the basis vectors of that degree. -/
theorem finrank_piece_eq_card_basis [StrongRankCondition R] (p : ι) :
    Module.finrank R (G.piece p) = Nat.card {a // d a = p} :=
  Module.finrank_eq_nat_card_basis (G.basisPiece b d hb p)

end TauCeti.InternalGrading

namespace TauCeti.InternalGrading

variable {R M ι α : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (b : Module.Basis α R M) (d : α → ι)

/-- For a family of submodules with a decomposition, the vectors of a homogeneous basis lying in
a given piece form a basis of that piece. -/
def basisDecompositionPiece (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hb : ∀ a, b a ∈ ℳ (d a)) (p : ι) : Module.Basis {a // d a = p} R (ℳ p) :=
  ((ofDecomposition ℳ).basisPiece b d
    (fun a ↦ by rw [ofDecomposition_piece]; exact hb a) p).map
      (LinearEquiv.ofEq _ _ (congrFun (ofDecomposition_piece ℳ) p))

/-- The restricted homogeneous basis of a decomposition piece has the same vectors as the original
basis. -/
@[simp]
theorem coe_basisDecompositionPiece_apply (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hb : ∀ a, b a ∈ ℳ (d a)) (p : ι) (a : {a // d a = p}) :
    (basisDecompositionPiece b d ℳ hb p a : M) = b a.val := by
  simp [basisDecompositionPiece]

end TauCeti.InternalGrading

namespace TauCeti.InternalGrading

variable {K M α : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
  [Fintype α] (G : InternalGrading K M ℤ) (b : Module.Basis α K M) (d : α → ℤ)
  (hb : ∀ a, b a ∈ G.piece (d a))

include b hb

/-- A finite homogeneous basis computes the Laurent polynomial graded dimension. -/
theorem gradedDimension_eq_sum_basis (h : HasFiniteLaurentSupport K fun p ↦ G.piece p) :
    gradedDimension K (fun p ↦ G.piece p) h = ∑ a, LaurentPolynomial.T (d a) := by
  classical
  ext p
  rw [coeff_gradedDimension, G.finrank_piece_eq_card_basis b d hb]
  simp [LaurentPolynomial.T_apply, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]

end TauCeti.InternalGrading
