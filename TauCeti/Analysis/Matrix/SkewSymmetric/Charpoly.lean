/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.SkewSymmetric.NormalForm
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Bipartite
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Spectrum of the real skew-symmetric normal form

Each two-dimensional block of modulus `ε` gives one pair of complex eigenvalues `±iε`.
The characteristic polynomial determines the nonnegative block moduli up to permutation,
so the single-particle energies of a quadratic Majorana Hamiltonian do not depend on the
orthogonal change of generators.

For a bipartite coupling `M` the block moduli are precisely its singular values, including
zeros. The identification uses the characteristic polynomial of the Gram matrix from
`Matrix.charpoly_conjTranspose_mul_self`; it does not require distinct singular values.

## References

* A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*, (11)–(12).
* E. Lieb, T. Schultz and D. Mattis, *Two soluble models of an antiferromagnetic chain*,
  Annals of Physics 16 (1961), Appendix A, (A-8).
-/

public section

open Polynomial

namespace Matrix.IsSkewNormalForm

variable {N : ℕ} {A W : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {ε : Fin N → ℝ}

/-- The characteristic polynomial has one real quadratic factor for each skew block. -/
theorem charpoly (h : A.IsSkewNormalForm W ε) :
    A.charpoly = ∏ i, (X ^ 2 + C (ε i ^ 2)) := by
  rw [h.eq_transpose_mul_mul, ← charpoly_bipartiteSkew_diagonal]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    charpoly_unitary_conj (bipartiteSkew (diagonal ε)) ⟨W, h.orthogonal⟩

/-- The complex eigenvalues, with multiplicity. A zero block contributes two zeros. -/
theorem aroots_charpoly (h : A.IsSkewNormalForm W ε) :
    A.charpoly.aroots ℂ =
      Finset.univ.val.map (fun i ↦ Complex.I * ε i) +
      Finset.univ.val.map (fun i ↦ -(Complex.I * ε i)) := by
  have hfactor (x : ℝ) :
      (X ^ 2 + C (x ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ) =
        (X - C (Complex.I * x)) * (X - C (-(Complex.I * x))) := by
    rw [map_neg, sub_neg_eq_add, mul_comm (X - _), ← sq_sub_sq]
    rw [← C_pow, mul_pow, Complex.I_sq]
    simp
  rw [aroots_def, h.charpoly, Polynomial.map_prod]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, roots_mul, roots_prod_X_sub_C_map, roots_prod_X_sub_C_map]
  exact mul_ne_zero (monic_prod_X_sub_C _ _).ne_zero (monic_prod_X_sub_C _ _).ne_zero

/-- **Uniqueness of the block moduli.** A nonnegative family gives the quadratic factors of
`A.charpoly` exactly when it lists the moduli of the normal form in some order. -/
theorem charpoly_eq_prod_iff (h : A.IsSkewNormalForm W ε) {δ : Fin N → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) :
    A.charpoly = ∏ i, (X ^ 2 + C (δ i ^ 2)) ↔ ∃ σ : Equiv.Perm (Fin N), ∀ i, ε i = δ (σ i) := by
  rw [h.charpoly]
  constructor
  · intro he
    -- Undo the substitution `X ↦ X²` before comparing linear factors.
    have hlin : ∏ i, (X - C (-(δ i ^ 2))) = ∏ i, (X - C (-(ε i ^ 2))) := by
      apply expand_injective (n := 2) (by decide)
      simpa using he.symm
    obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C hlin
    exact ⟨σ, fun i ↦ (sq_eq_sq₀ (h.nonneg i) (hδ (σ i))).mp (neg_inj.mp (hσ i))⟩
  · rintro ⟨σ, hσ⟩
    simp_rw [hσ]
    exact Equiv.prod_comp σ (fun i ↦ X ^ 2 + C (δ i ^ 2))

variable {M : Matrix (Fin N) (Fin N) ℝ}

/-- For a bipartite skew matrix, the Gram matrix of the coupling has the squared block
moduli as its eigenvalues with multiplicity. -/
theorem charpoly_transpose_mul_self (h : (bipartiteSkew M).IsSkewNormalForm W ε) :
    (Mᵀ * M).charpoly = ∏ i, (X - C (ε i ^ 2)) :=
  (charpoly_bipartiteSkew_eq_prod_iff M _).mp h.charpoly

/-- The block moduli of a bipartite skew matrix are the singular values of its coupling
matrix, up to permutation. -/
theorem exists_perm_singularValues (h : (bipartiteSkew M).IsSkewNormalForm W ε) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, ε i = M.toEuclideanLin.singularValues (σ i) := by
  apply (h.charpoly_eq_prod_iff (δ := fun i ↦ M.toEuclideanLin.singularValues i)
    fun _ ↦ LinearMap.singularValues_nonneg _ _).mp
  rw [charpoly_bipartiteSkew_eq_prod_iff, ← (finCongr (Fintype.card_fin N)).prod_comp]
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
    finCongr_apply, Fin.val_cast] using charpoly_conjTranspose_mul_self M

end Matrix.IsSkewNormalForm
