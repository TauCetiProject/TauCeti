/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.LinearAlgebra.Basis.Filtration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Realizing filtrations of the standard representation of GLₙ

Over a commutative ring, a basis and integer weights determine a filtration by spans
of basis vectors. This is the weight filtration of a cocharacter. Over a field, an
adapted basis gives such a description of every decreasing, exhaustive, separated
ℤ-filtration.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

attribute [local instance] standardComodule

/-- Given a basis of the standard representation of GLₙ over a commutative ring and
integer weights, some cocharacter has each filtration step spanned by the basis
vectors of at least that weight. -/
theorem _root_.Module.Basis.exists_cocharacter_weightFiltration_eq_span {R : Type u} [CommRing R]
    (b : Module.Basis (Fin n) R (Fin n → R)) (w : Fin n → ℤ) :
    ∃ μ : coordinateHopfAlgebra R n →ₐc[R] LaurentPolynomial R,
      ∀ a, μ.weightFiltration (Fin n → R) a = Submodule.span R (b '' {i | a ≤ w i}) := by
  obtain ⟨g, rfl⟩ := Matrix.GeneralLinearGroup.smul_basisFun_surjective b
  refine ⟨(weightCocharacter w).conjCocharacter (generalLinearToPoint n g), fun a ↦ ?_⟩
  rw [← BialgHom.map_weightFiltration_basePointsRepresentation, weightFiltration_weightCocharacter,
    Submodule.map_span, Set.image_image]
  simp only [basePointsRepresentation_eq_mulVec, pointToGeneralLinear_generalLinearToPoint,
    Matrix.mulVec_single_one, Matrix.GeneralLinearGroup.coe_smul_basisFun]

variable {k : Type u} [Field k]

/-- Every decreasing, exhaustive, separated ℤ-filtration of the standard representation of
GLₙ over a field is the weight filtration of a cocharacter defined over that field. -/
theorem exists_cocharacter_weightFiltration_eq (E : ℤ → Submodule k (Fin n → k))
    (hE : Antitone E) (hex : ⨆ a, E a = ⊤) (hsep : ⨅ a, E a = ⊥) :
    ∃ μ : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k,
      ∀ a, μ.weightFiltration (Fin n → k) a = E a := by
  have hadapted := exists_basis_jump_of_antitone E hE hex hsep
  rw [Module.finrank_pi, Fintype.card_fin] at hadapted
  obtain ⟨b, w, hb⟩ := hadapted
  obtain ⟨μ, hμ⟩ := b.exists_cocharacter_weightFiltration_eq_span w
  refine ⟨μ, fun a ↦ ?_⟩
  rw [hμ]
  ext x
  simp only [b.mem_span_image_iff_repr_eq_zero, Set.mem_ofPred_eq, not_le, hb]

end TauCeti.GeneralLinear
