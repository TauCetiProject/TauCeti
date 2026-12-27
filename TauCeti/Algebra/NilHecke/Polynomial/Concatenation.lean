/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Concatenation.Basic
public import TauCeti.Algebra.NilHecke.Polynomial.Basic

/-!
# The polynomial representation on a block of strands

A nilHecke algebra placed on the `k` consecutive strands starting at `a` by
`TauCeti.NilHeckeAlgebra.blockMap` acts on polynomials in `l` variables. On a product of a
polynomial in the variables of the block and a polynomial in variables outside the block, it acts
through the first factor alone, by the polynomial representation of `k` strands
(`TauCeti.NilHeckeAlgebra.polynomialRepresentation_blockMap_rename_mul_rename`). The two blocks
of `n + m` strands are the special cases
`TauCeti.NilHeckeAlgebra.polynomialRepresentation_blockMap_zero_rename_mul_rename` and
`TauCeti.NilHeckeAlgebra.polynomialRepresentation_blockMap_last_rename_mul_rename`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke polynomial representation.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open _root_.MvPolynomial

variable {R : Type*} [CommRing R]

/-- **A block of strands acts on its own variables.** The nilHecke algebra on the `k` strands
starting at `a` acts on `p(x_a, …, x_{a+k-1}) q`, for a polynomial `q` in variables outside the
block, through its polynomial representation on `p`. -/
theorem polynomialRepresentation_blockMap_rename_mul_rename {a k l : ℕ} (h : a + k ≤ l)
    {τ : Type*} {g : τ → Fin l} (hg : ∀ (i : Fin k) t, g t ≠ Fin.castLE h (Fin.natAdd a i))
    (b : NilHeckeAlgebra R k) (p : MvPolynomial (Fin k) R) (q : MvPolynomial τ R) :
    polynomialRepresentation R l (blockMap a k l h b)
        (rename (Fin.castLE h ∘ Fin.natAdd a) p * rename g q) =
      rename (Fin.castLE h ∘ Fin.natAdd a) (polynomialRepresentation R k b p) *
        rename g q := by
  have hb : b ∈ Algebra.adjoin R (Set.range (x (R := R) (n := k)) ∪ Set.range d) := by
    rw [adjoin_range_x_union_range_d]
    trivial
  induction hb using Algebra.adjoin_induction generalizing p with
  | mem b hb =>
    rcases hb with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · have hi : (⟨a + i, by omega⟩ : Fin l) = Fin.castLE h (Fin.natAdd a i) :=
        Fin.ext rfl
      simp only [blockMap_x, polynomialRepresentation_x, LinearMap.mulLeft_apply, map_mul,
        rename_X, mul_assoc, Function.comp_apply, hi]
    · simpa [demazureSymmetric_apply] using
        demazure_rename_mul_rename (i := (⟨r, by omega⟩ : Fin k)) (j := ⟨r + 1, by omega⟩)
          (Fin.ne_of_val_ne (by simp))
          ((Fin.castLE_injective h).comp (Fin.natAdd_injective k a)) (hg _) (hg _) p q
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add b c _ _ hb hc => simp [hb, hc, add_mul]
  | mul b c _ _ hb hc => simp [hb, hc]

/-- **The first block acts on its own variables.** The nilHecke algebra on the first `n` of
`n + m` strands acts on `p(x₀, …, x_{n-1}) q(x_n, …, x_{n+m-1})` through its polynomial
representation on `p`. -/
theorem polynomialRepresentation_blockMap_zero_rename_mul_rename {n m : ℕ}
    (b : NilHeckeAlgebra R n) (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R) :
    polynomialRepresentation R (n + m) (blockMap 0 n (n + m) (by omega) b)
        (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) (polynomialRepresentation R n b p) * rename (Fin.natAdd n) q := by
  have hl : (Fin.castLE (by omega : 0 + n ≤ n + m) ∘ Fin.natAdd 0 : Fin n → Fin (n + m)) =
      Fin.castAdd m := funext fun _ ↦ Fin.ext (by simp)
  simpa only [hl] using polynomialRepresentation_blockMap_rename_mul_rename (a := 0)
    (by omega : 0 + n ≤ n + m) (g := Fin.natAdd n) (fun i t ↦ Fin.ne_of_val_ne (by simp; omega))
    b p q

/-- **The last block acts on its own variables.** The nilHecke algebra on the last `m` of
`n + m` strands acts on `p(x₀, …, x_{n-1}) q(x_n, …, x_{n+m-1})` through its polynomial
representation on `q`. -/
theorem polynomialRepresentation_blockMap_last_rename_mul_rename {n m : ℕ}
    (b : NilHeckeAlgebra R m) (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R) :
    polynomialRepresentation R (n + m) (blockMap n m (n + m) le_rfl b)
        (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) p * rename (Fin.natAdd n) (polynomialRepresentation R m b q) := by
  have hr : (Fin.castLE (le_refl (n + m)) ∘ Fin.natAdd n : Fin m → Fin (n + m)) =
      Fin.natAdd n := funext fun _ ↦ Fin.ext (by simp)
  have h := polynomialRepresentation_blockMap_rename_mul_rename (a := n) (le_refl (n + m))
    (g := Fin.castAdd m) (fun i t ↦ Fin.ne_of_val_ne (by simp; omega)) b q p
  simp only [hr] at h
  rw [mul_comm, h, mul_comm]

end TauCeti.NilHeckeAlgebra
