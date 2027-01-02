/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Complex
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The diagonal of Bloch's cycle complex of a field

Let `k` be a field and `z^n(k, •)` Bloch's cycle complex of `Spec k` in codimension `n`, which is
`Chow.simplicialCycleComplex k (Spec k) (-n)` in the grading by dimension. In degree `n` it consists
of zero-cycles on the algebraic `n`-simplex, and its terms in degrees below `n` are zero. So every
zero-cycle has a class in `H_n(z^n(k, •))`, every class is of this form, and the class is zero
exactly when the zero-cycle is the boundary of a cycle of dimension one on the `(n+1)`-simplex.

## Main declarations

* `Chow.diagonalClass`: the class in `H_n(z^n(k, •))` of a zero-cycle on the `n`-simplex, with
  `Chow.diagonalClass_surjective` and `Chow.diagonalClass_eq_zero_iff`.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {k : Type u} [Field k] {n : ℕ}

variable (k n) in
/-- The class in `H_n(z^n(k, •))` of a face-admissible zero-cycle on the algebraic `n`-simplex over
the field `k`. Every zero-cycle is a cycle of Bloch's complex
(`Chow.simplicialCycleComplex_d_eq_zero_of_add_nonpos`). -/
def diagonalClass : simplicialCycles (Spec (.of k)) (-(n : ℤ)) n →+
    (simplicialCycleComplex k (Spec (.of k)) (-(n : ℤ))).homology n :=
  let K := simplicialCycleComplex k (Spec (.of k)) (-(n : ℤ))
  (K.moduleCatHomologyClass rfl (LinearMap.id : K.X n →ₗ[ℤ] K.X n) fun z ↦
    congr(ModuleCat.Hom.hom
      $(simplicialCycleComplex_d_eq_zero_of_add_nonpos k (neg_add_cancel _).le _) z)).toAddMonoidHom

/-- Every class in `H_n(z^n(k, •))` is the class of a zero-cycle. -/
theorem diagonalClass_surjective : Function.Surjective (diagonalClass k n) :=
  HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x _ ↦ ⟨x, rfl⟩

/-- The class of a zero-cycle is zero exactly when it is the boundary of a cycle of dimension
one. -/
theorem diagonalClass_eq_zero_iff {α : simplicialCycles (Spec (.of k)) (-(n : ℤ)) n} :
    diagonalClass k n α = 0 ↔ ∃ C : simplicialCycles (Spec (.of k)) (-(n : ℤ)) (n + 1),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplicialFace k _ i C = α :=
  (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _ (ChainComplex.prev ℕ n) α).trans
    (exists_congr fun C ↦ Eq.congr_left (simplicialCycleComplex_d_apply k C))

end TauCeti.AlgebraicGeometry.Chow
