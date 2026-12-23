/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Pivot elimination for Cartan diagonalization over a valuation subring

Let `O : ValuationSubring F` be a valuation subring of a field `F`. This file provides two
standalone pivot-elimination lemmas for two-sided `GL n`-diagonalization of square matrices:

1. `ValuationSubring.exists_pivot_dvd`: every nonempty finite matrix `y : Matrix m m F` has an
   entry of maximal valuation, which `O`-divides every entry of `y`.
2. `Matrix.exists_eq_mul_diagonal_mul_of_pivot_dvd`: for any commutative `R`-algebra `A`, if a
   pivot entry `M p p` is an `R`-divisor of every entry of `M : Matrix n n A`, then a two-sided
   `GL _ R`-diagonalization of the Schur-complement block
   `(M - of fun i ↦ algebraMap R A (w i p) • M p).toBlock (· ≠ p) (· ≠ p)` lifts to a two-sided
   `GL n R`-diagonalization of `M` via block-triangular matrices in `GL n R`.

For the full Cartan factorization `y = k * diagonal d * k'` over a valuation subring `O`, see
the separate theorem `ValuationSubring.exists_eq_mul_diagonal_mul` in
`TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair`, which has its own proof via
valuation pairs.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* T. Tamagawa, *On the ζ-functions of a division algebra*, Ann. of Math. **77** (1963), 387–405.
* Adapted from `src/Lib/General/LinearAlgebra/IntegralLattices.lean` in `grh-lean`
  (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

universe u

namespace Matrix

/-- One pivot elimination step over a `CommRing` homomorphism `algebraMap R A`: if every entry
`M i j` is an `R`-multiple `algebraMap R A (w i j) * M p p` of the `(p, p)` entry and the
remaining block diagonalizes over `R`, then `M` diagonalizes over `R`. -/
theorem exists_eq_mul_diagonal_mul_of_pivot_dvd {n : Type u} [Fintype n] [DecidableEq n]
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M : Matrix n n A) {p : n} {w : n → n → R}
    (hw : ∀ i j : n, algebraMap R A (w i j) * M p p = M i j)
    {k l : GL {i : n // i ≠ p} R} {d : {i : n // i ≠ p} → A}
    (h_block : (M - of fun i : n ↦ algebraMap R A (w i p) • M p).toBlock (· ≠ p) (· ≠ p) =
      (GeneralLinearGroup.map (algebraMap R A) k).val * diagonal d *
        (GeneralLinearGroup.map (algebraMap R A) l).val) :
    ∃ (lower upper : GL n R) (D : n → A),
      M = (GeneralLinearGroup.map (algebraMap R A) lower).val * diagonal D *
        (GeneralLinearGroup.map (algebraMap R A) upper).val := by
  let e : {i : n // i = p} ⊕ {i : n // i ≠ p} ≃ n := Equiv.sumCompl (· = p)
  let lower : GL n R :=
    GeneralLinearGroup.mk'' (reindex e e (fromBlocks 1 0 (of fun i j ↦ w i j) k)) (by simp)
  let upper : GL n R :=
    GeneralLinearGroup.mk'' (reindex e e (fromBlocks 1 (of fun i j ↦ w i j) 0 l)) (by simp)
  let D : n → A := Sum.elim (fun _ ↦ M p p) d ∘ e.symm
  have block_entry (i j : {i : n // i ≠ p}) :
      M i j - algebraMap R A (w i p) * M p j =
        ∑ s : {i : n // i ≠ p}, algebraMap R A (k.val i s) * d s * algebraMap R A (l.val s j) := by
    have h := congrFun (congrFun h_block i) j
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, GeneralLinearGroup.map,
      Algebra.smul_def] using h
  have default_val : ((default : {i : n // i = p}) : n) = p := (default : {i : n // i = p}).property
  refine ⟨lower, upper, D, (reindex e.symm e.symm).injective ?_⟩
  suffices M.submatrix e e =
      fromBlocks 1 0 ((of fun i j ↦ w i.val j.val).map (algebraMap R A))
          (GeneralLinearGroup.map (algebraMap R A) k).val *
        diagonal (Sum.elim (fun _ : {i : n // i = p} ↦ M p p) d) *
        fromBlocks 1 ((of fun i j ↦ w i.val j.val).map (algebraMap R A)) 0
          (GeneralLinearGroup.map (algebraMap R A) l).val by
    simp [this, lower, upper, D, ← submatrix_mul_equiv _ _ _ e, fromBlocks_map, submatrix_map,
      Function.comp_assoc, GeneralLinearGroup.map]
  rw [← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply]
  ext (i | i) (j | j)
  · simp [e, Unique.eq_default, default_val]
  · simp [e, mul_comm (M p p), Unique.eq_default i, default_val, hw]
  · simp [e, Unique.eq_default j, default_val, hw]
  · suffices M i j = algebraMap R A (w i p) * M p p * algebraMap R A (w p j) +
        ∑ s : {i : n // i ≠ p}, algebraMap R A (k.val i s) * d s * algebraMap R A (l.val s j) by
      simpa [e, Matrix.mul_apply, Matrix.diagonal_apply, default_val, GeneralLinearGroup.map]
    rw [← block_entry, ← hw p j]
    ring

end Matrix

namespace ValuationSubring

/-- Every nonempty finite matrix over a field `F` has an entry that `O`-divides all other entries
for any valuation subring `O : ValuationSubring F`. -/
theorem exists_pivot_dvd {m : Type u} [Finite m] [Nonempty m] {F : Type*} [Field F]
    (O : ValuationSubring F) (y : Matrix m m F) :
    ∃ ij₀ : m × m, ∀ ij : m × m, ∃ w : O, algebraMap O F w * y ij₀.1 ij₀.2 = y ij.1 ij.2 := by
  classical
  let : Fintype m := Fintype.ofFinite m
  obtain ⟨p⟩ := ‹Nonempty m›
  obtain ⟨ij₀, -, hij₀⟩ := Finset.exists_max_image Finset.univ
    (fun ij : m × m ↦ O.valuation (y ij.1 ij.2)) ⟨(p, p), Finset.mem_univ _⟩
  exact ⟨ij₀, fun ij ↦ (O.valuation_le_iff _ _).1 (hij₀ ij (Finset.mem_univ _))⟩

end ValuationSubring

end
