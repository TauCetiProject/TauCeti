/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank.Polynomial
public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.Module

/-!
# Generic ranks of restricted powers in linear families

Let `φ : V →ₗ[K] Module.End K M` be a linear family of endomorphisms of a finite-dimensional
space over an infinite field. Given finitely many subspaces `S i` and exponents `k i`, the
ranks of `(φ x) ^ (k i)` restricted to `S i` attain all their individual maxima simultaneously
on a polynomial Zariski open dense subset of `V`. The subspaces need not be invariant.

Taking the subspaces to be graded pieces gives the simultaneous maximization of any finite
table of graded path ranks. Powers reuse the same parameters, so this assertion does not
require independent coefficients in different powers.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math.
  Extra Vol. ICM 1998, III, 409–417, §2.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public section

open Module MvPolynomial TauCeti Topology

namespace LinearMap

variable {K V M ι : Type*} [Field K] [Infinite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Finite ι]

/-- In a linear family of endomorphisms, finitely many powers restricted to fixed subspaces
simultaneously attain their individual rank maxima on a polynomial Zariski open dense set. -/
theorem isOpen_dense_modulePolynomialTopology_forall_finrank_map_pow_le
    (φ : V →ₗ[K] Module.End K M) (S : ι → Submodule K M) (k : ι → ℕ) :
    IsOpen[modulePolynomialTopology K V]
        {x | ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
          finrank K ((S i).map (φ x ^ k i))} ∧
      @Dense V (modulePolynomialTopology K V)
        {x | ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
          finrank K ((S i).map (φ x ^ k i))} := by
  classical
  let bV := Module.finBasis K V
  let bM := Module.finBasis K M
  let bS := fun i ↦ Module.finBasis K (S i)
  let P : Matrix (Fin (finrank K M)) (Fin (finrank K M))
      (MvPolynomial (Fin (finrank K V)) K) :=
    Matrix.of fun r c ↦ ∑ j, C (toMatrix bM bM (φ (bV j)) r c) * X j
  have hP (x : V) : P.map (eval (bV.equivFun x)) = toMatrix bM bM (φ x) := by
    have hx : toMatrix bM bM (φ x) =
        ∑ j, bV.equivFun x j • toMatrix bM bM (φ (bV j)) := by
      conv_lhs => rw [← bV.sum_equivFun x]
      simp only [map_sum, map_smul]
    rw [hx]
    ext r c
    simp [P, Matrix.sum_apply, mul_comm]
  let Q := fun i ↦ P ^ k i * (toMatrix (bS i) bM (S i).subtype).map C
  have hQ (i : ι) (x : V) :
      ((Q i).map (eval (bV.equivFun x))).rank = finrank K ((S i).map (φ x ^ k i)) := by
    rw [Matrix.map_mul, Matrix.map_pow, hP]
    have hC : ((toMatrix (bS i) bM (S i).subtype).map C).map
        (eval (bV.equivFun x)) = toMatrix (bS i) bM (S i).subtype := by
      ext r c
      simp
    rw [hC, toMatrix_pow, ← toMatrix_comp, rank_toMatrix, range_comp,
      Submodule.range_subtype]
  let := modulePolynomialTopology K V
  let := polynomialTopology (Fin (finrank K V)) K
  have he : IsHomeomorph bV.equivFun := by
    have h := bV.equivFun.isHomeomorph_modulePolynomialTopology
    rw [modulePolynomialTopology_pi] at h
    exact h
  obtain ⟨ho, hd⟩ := Matrix.isOpen_dense_polynomialTopology_forall_forall_rank_map_eval_le Q
  have hset : bV.equivFun ⁻¹'
      {x | ∀ i y, ((Q i).map (eval y)).rank ≤ ((Q i).map (eval x)).rank} =
      {x | ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
        finrank K ((S i).map (φ x ^ k i))} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hx i y
      simpa only [hQ] using hx i (bV.equivFun y)
    · intro hx i y
      obtain ⟨z, rfl⟩ := bV.equivFun.surjective y
      simpa only [hQ] using hx i z
  exact ⟨hset ▸ ho.preimage he.continuous, hset ▸ hd.preimage he.isOpenMap⟩

/-- There is a single parameter maximizing every member of a finite table of ranks of
restricted powers of a linear family. -/
theorem exists_forall_finrank_map_pow_le (φ : V →ₗ[K] Module.End K M)
    (S : ι → Submodule K M) (k : ι → ℕ) :
    ∃ x : V, ∀ i y, finrank K ((S i).map (φ y ^ k i)) ≤
      finrank K ((S i).map (φ x ^ k i)) := by
  let := modulePolynomialTopology K V
  exact (φ.isOpen_dense_modulePolynomialTopology_forall_finrank_map_pow_le S k).2.nonempty

end LinearMap
