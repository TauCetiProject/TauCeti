/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank.Polynomial
public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.Module
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Generic ranks of restricted powers in linear families

Let `φ : V →ₗ[K] Module.End K M` be a linear family of endomorphisms of a finite-dimensional
space over an infinite field. Given finitely many subspaces `S i` and exponents `k i`, the
ranks of `(φ x) ^ (k i)` restricted to `S i` attain all their individual maxima simultaneously
on a polynomial Zariski open dense subset of `V`. The subspaces need not be invariant.

Taking the subspaces to be graded pieces gives the simultaneous maximization of any finite
table of graded path ranks. Powers reuse the same parameters, so this assertion does not
require independent coefficients in different powers.

For a single linear family `φ : V →ₗ[K] M →ₗ[K] N` of maps between two finite-dimensional spaces,
over any field, the locus where the rank is at least a given number is polynomial Zariski open
(`LinearMap.isOpen_modulePolynomialTopology_le_finrank_range`).

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math.
  Extra Vol. ICM 1998, III, 409–417, §2.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public section

open Module MvPolynomial TauCeti Topology

namespace LinearMap

/-- **Lower semicontinuity of the rank.** In a linear family `φ` of linear maps between
finite-dimensional spaces over any field, the locus where the rank is at least `r` is polynomial
Zariski open. -/
theorem isOpen_modulePolynomialTopology_le_finrank_range {K V M N : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (φ : V →ₗ[K] M →ₗ[K] N) (r : ℕ) :
    IsOpen[modulePolynomialTopology K V] {x | r ≤ finrank K (range (φ x))} := by
  classical
  let := modulePolynomialTopology K V
  let := polynomialTopology (Fin (finrank K V)) K
  let bM := Module.finBasis K M
  let bN := Module.finBasis K N
  obtain ⟨P, hP⟩ := φ.exists_map_eval_eq_toMatrix (Module.finBasis K V) bM bN
  simp_rw [← fun x ↦ (φ x).rank_toMatrix bM bN, ← hP]
  exact (P.isOpen_polynomialTopology_le_rank_map_eval r).preimage
    (Module.finBasis K V).isHomeomorph_equivFun_polynomialTopology.continuous

variable {K V M ι : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Finite ι]

omit [Finite ι] in
private theorem exists_polynomial_rank_locus
    (φ : V →ₗ[K] Module.End K M) (S : ι → Submodule K M) (k : ι → ℕ) :
    ∃ Q : ∀ i, Matrix (Fin (finrank K M)) (Fin (finrank K (S i)))
        (MvPolynomial (Fin (finrank K V)) K),
      (Module.finBasis K V).equivFun ⁻¹'
          {x | ∀ i y, ((Q i).map (eval y)).rank ≤ ((Q i).map (eval x)).rank} =
        {x | ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
          finrank K ((S i).map (φ x ^ k i))} := by
  classical
  let bM := Module.finBasis K M
  let bS := fun i ↦ Module.finBasis K (S i)
  obtain ⟨P, hP⟩ := φ.exists_map_eval_eq_toMatrix (Module.finBasis K V) bM bM
  let Q := fun i ↦ P ^ k i * (toMatrix (bS i) bM (S i).subtype).map C
  have hQ (i : ι) (x : V) :
      ((Q i).map (eval ((Module.finBasis K V).equivFun x))).rank =
        finrank K ((S i).map (φ x ^ k i)) := by
    rw [Matrix.map_mul, Matrix.map_pow, hP]
    have hC : ((toMatrix (bS i) bM (S i).subtype).map C).map
        (eval ((Module.finBasis K V).equivFun x)) = toMatrix (bS i) bM (S i).subtype := by
      ext r c
      simp
    rw [hC, toMatrix_pow, ← toMatrix_comp, rank_toMatrix, range_comp,
      Submodule.range_subtype]
  refine ⟨Q, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro hx i y
    simpa only [hQ] using hx i ((Module.finBasis K V).equivFun y)
  · intro hx i y
    obtain ⟨z, rfl⟩ := (Module.finBasis K V).equivFun.surjective y
    simpa only [hQ] using hx i z

/-- In a linear family of endomorphisms over any field, the simultaneous maximal-rank locus
of finitely many powers restricted to fixed subspaces is polynomial Zariski open. -/
theorem isOpen_modulePolynomialTopology_forall_finrank_map_pow_le
    (φ : V →ₗ[K] Module.End K M) (S : ι → Submodule K M) (k : ι → ℕ) :
    IsOpen[modulePolynomialTopology K V]
      {x | ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
        finrank K ((S i).map (φ x ^ k i))} := by
  let := modulePolynomialTopology K V
  let := polynomialTopology (Fin (finrank K V)) K
  obtain ⟨Q, hQ⟩ := exists_polynomial_rank_locus φ S k
  rw [← hQ]
  exact (Matrix.isOpen_polynomialTopology_forall_forall_rank_map_eval_le Q).preimage
    (Module.finBasis K V).isHomeomorph_equivFun_polynomialTopology.continuous

variable [Infinite K]

/-- In a linear family of endomorphisms over an infinite field, finitely many powers restricted
to fixed subspaces simultaneously attain their individual rank maxima on a polynomial Zariski
dense set. -/
theorem dense_modulePolynomialTopology_forall_finrank_map_pow_le
    (φ : V →ₗ[K] Module.End K M) (S : ι → Submodule K M) (k : ι → ℕ) :
    @Dense V (modulePolynomialTopology K V)
      {x | ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
        finrank K ((S i).map (φ x ^ k i))} := by
  let := modulePolynomialTopology K V
  let := polynomialTopology (Fin (finrank K V)) K
  obtain ⟨Q, hQ⟩ := exists_polynomial_rank_locus φ S k
  rw [← hQ]
  exact (Matrix.dense_polynomialTopology_forall_forall_rank_map_eval_le Q).preimage
    (Module.finBasis K V).isHomeomorph_equivFun_polynomialTopology.isOpenMap

/-- There is a single parameter maximizing every member of a finite table of ranks of
restricted powers of a linear family. -/
theorem exists_forall_finrank_map_pow_le (φ : V →ₗ[K] Module.End K M)
    (S : ι → Submodule K M) (k : ι → ℕ) :
    ∃ x : V, ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
      finrank K ((S i).map (φ x ^ k i)) := by
  let := modulePolynomialTopology K V
  exact (φ.dense_modulePolynomialTopology_forall_finrank_map_pow_le S k).nonempty

end LinearMap
