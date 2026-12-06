/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.BorderedJacobi
public import TauCeti.LinearAlgebra.Matrix.Determinant.RTT.Basic

/-!
# The quantum determinant of the bordered Capelli matrix

The four entries of the bordered Capelli matrix are the unbordered determinant, the two
singly bordered contractions, and the doubly bordered contraction. The shifts in the entries
make its ordered size-two quantum determinant factor as the negative of a product of two
cofactor contractions. This gives the factorization needed to compute the determinant of
transfer operators; it does not require the matrix to satisfy the RTT exchange relation.

This is the bordered determinant formula from L. Alpöge's
`Formalism.FourierDecayAlt.Qr.tV` and `Formalism.FourierDecayAlt.Qr.AlgDet` in
`Formalism/HermitianCurvature/StatementQr.lean` of the formalization announced in
<https://alpo.ge/remark.pdf>. The factorization uses `Matrix.quantumComatrix_bordered_jacobi`.
-/

public section

namespace Matrix

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {n : ℕ}
variable (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
variable (x ξ : Fin (n + 2) → K) (y η : Fin (n + 2) → A)

/-- The two-by-two matrix of Capelli operators with scalar borders `x, ξ` and operator borders
`y, η`. The right column uses the spectral parameter `u - 1`; the three bordered
entries carry minus signs. -/
noncomputable def borderedCapelliMatrix (u : K) : Matrix (Fin 2) (Fin 2) A :=
  !![E.quantumMinor u id id,
    -(∑ d, x d • (∑ i, η i * E.quantumComatrix (u - 1) d i));
    -(∑ s, ξ s • (∑ j, y j * E.quantumComatrix u j s)),
    -(∑ d, ∑ s, (x d * ξ s) •
      (∑ j, ∑ i, η i * y j * E.quantumDoubleCofactor (u - 1) d s j i))]

/-- The upper left entry is the unbordered Capelli determinant. -/
@[simp] theorem borderedCapelliMatrix_zero_zero (u : K) :
    E.borderedCapelliMatrix x ξ y η u 0 0 = E.quantumMinor u id id := (rfl)

/-- The upper right entry is minus the column-border contraction at `u - 1`. -/
@[simp] theorem borderedCapelliMatrix_zero_one (u : K) :
    E.borderedCapelliMatrix x ξ y η u 0 1 =
      -(∑ d, x d • (∑ i, η i * E.quantumComatrix (u - 1) d i)) := (rfl)

/-- The lower left entry is minus the row-border contraction at `u`. -/
@[simp] theorem borderedCapelliMatrix_one_zero (u : K) :
    E.borderedCapelliMatrix x ξ y η u 1 0 =
      -(∑ s, ξ s • (∑ j, y j * E.quantumComatrix u j s)) := (rfl)

/-- The lower right entry is minus the contraction of all four borders against the signed
double cofactors at `u - 1`. -/
@[simp] theorem borderedCapelliMatrix_one_one (u : K) :
    E.borderedCapelliMatrix x ξ y η u 1 1 =
      -(∑ d, ∑ s, (x d * ξ s) •
        (∑ j, ∑ i, η i * y j * E.quantumDoubleCofactor (u - 1) d s j i)) := (rfl)

/-- The ordered quantum determinant of the bordered Capelli matrix is minus the product of
its operator-border and scalar-border cofactor contractions, both at `u`. Only the mixed
vector–covector commutations are needed, and no exchange relation is assumed. -/
theorem quantumDetTwo_borderedCapelliMatrix [HasUniqueDiv A]
    (hE : E.HasMatrixUnitLieRelations) (u : K)
    (hy : ∀ a b c, ⁅E a b, y c⁆ = if a = c then -y b else 0)
    (hη : ∀ a b c, ⁅E a b, η c⁆ = if b = c then η a else 0)
    (hηy : ∀ i j, Commute (η i) (y j)) :
    TauCeti.quantumDetTwo (E.borderedCapelliMatrix x ξ y η) u =
      -((∑ j, ∑ i, η i * y j * E.quantumComatrix u j i) *
        (∑ d, ∑ s, (x d * ξ s) • E.quantumComatrix u d s)) := by
  rw [← E.quantumComatrix_bordered_jacobi hE u x ξ y η hy hη hηy]
  simp only [TauCeti.quantumDetTwo_def, borderedCapelliMatrix_zero_zero,
    borderedCapelliMatrix_one_one, borderedCapelliMatrix_one_zero, borderedCapelliMatrix_zero_one,
    mul_neg, neg_mul, neg_neg]
  abel

end Matrix
