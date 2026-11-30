/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Rectangular
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.TriangularOrbit

/-!
# Joint highest weight lines on rectangular matrices

For the action by substitution `X ↦ gᵀ * X * h`, the joint Borel semi-invariants of a
prescribed partition weight form the line spanned by the corresponding product of leading
minors (`TauCeti.mem_span_rectangularLeadingMinorProd_iff`). Evaluation at the rectangular
identity `Matrix.rectangularIdentity m n K` recovers the coefficient in this basis.

The products of leading minors are the highest weight vectors in R. Howe,
*Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
-/

public section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti

variable {m n : ℕ} {K : Type*}

/-- The span of `rectangularLeadingMinorProd K e` is the joint Borel weight space of weight
`leadingMinorWeight e` in each factor (extended by zeros beyond the common indices).
Both group elements are upper triangular; the first acts through its transpose. -/
theorem mem_span_rectangularLeadingMinorProd_iff [Field K] [Infinite K]
    (e : Fin (min m n) → ℕ) (P : MvPolynomial (Fin m × Fin n) K) :
    P ∈ Submodule.span K {rectangularLeadingMinorProd K e} ↔
    ∀ (g : GL (Fin m) K) (h : GL (Fin n) K),
      let G : Matrix (Fin m) (Fin m) K := g
      let H : Matrix (Fin n) (Fin n) K := h
      let M : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) :=
        Gᵀ.map C * mvPolynomialX (Fin m) (Fin n) K * H.map C
      G.IsUpperTriangular → H.IsUpperTriangular →
        aeval (fun ij ↦ M ij.1 ij.2) P =
          (∏ j, (G (Fin.castLE (min_le_left m n) j) (Fin.castLE (min_le_left m n) j) *
            H (Fin.castLE (min_le_right m n) j) (Fin.castLE (min_le_right m n) j)) ^
              leadingMinorWeight e j) • P := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ g h
    dsimp only
    intro hg hh
    simp only [map_smul, aeval_rectangularLeadingMinorProd_transpose_mul_mul hg hh,
      smul_comm c]
  · intro hP
    let ev : MvPolynomial (Fin m × Fin n) K →ₐ[K] K :=
      aeval (fun ij ↦ rectangularIdentity m n K ij.1 ij.2)
    refine ⟨ev P, MvPolynomial.eq_of_eval_eq_on_triangularOrbit fun L U ↦ ?_⟩
    dsimp only
    intro hL hU
    let A : Matrix (Fin m) (Fin m) K := L
    let B : Matrix (Fin n) (Fin n) K := U
    let g : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero Aᵀ (by
      rw [det_transpose]
      exact (isUnits_det_units L).ne_zero)
    have hG : (g : Matrix (Fin m) (Fin m) K).IsUpperTriangular := hL.transpose
    have h := congrArg ev (hP g U hG hU)
    let M : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) :=
      (g : Matrix (Fin m) (Fin m) K)ᵀ.map C * mvPolynomialX (Fin m) (Fin n) K * B.map C
    have heval (Q : MvPolynomial (Fin m × Fin n) K) :
        ev (aeval (fun ij ↦ M ij.1 ij.2) Q) =
        aeval (fun ij ↦ (A * rectangularIdentity m n K * B) ij.1 ij.2) Q := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext ij
      simp [ev, g, M, GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_apply, Finset.sum_mul]
    have hminor := congrArg ev (aeval_rectangularLeadingMinorProd_transpose_mul_mul hG hU e)
    -- Compute both polynomials at the same orbit point, evaluating the semi-invariance laws at
    -- the rectangular identity.
    simp only [← aeval_eq_eval, map_smul]
    rw [← heval, ← heval, hminor, h]
    simp [ev, smul_eq_mul, mul_comm, -rectangularIdentity_apply]

end TauCeti
