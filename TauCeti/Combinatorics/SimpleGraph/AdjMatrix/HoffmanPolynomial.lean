/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.Polynomial.Star
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Hoffman's criterion and the Hoffman polynomial

Let `G` be a connected graph on `n` vertices with adjacency matrix `A`, and let `J` be the
all-ones matrix. If `G` is `k`-regular, then `J = n ∏_{θ ≠ k} (A - θI)/(k - θ)`, the product
running over the distinct eigenvalues `θ ≠ k` of `A`. This gives an explicit polynomial witness
for one direction of Hoffman's criterion: a connected graph is regular if and only if `J` is a
polynomial in `A` with real coefficients. Connectivity is needed for that direction only: in the
disjoint union of two edges, which is `1`-regular, every polynomial in `A` vanishes between the two
components. Conversely, any finite graph for which `J` is a polynomial in `A` with coefficients in
some commutative semiring of characteristic zero is regular.

## Main results

* `SimpleGraph.Connected.ones_eq_aeval_hoffmanPolynomial`: for a connected `k`-regular graph,
  `J = n • P(A)`, where `P = ∏_{θ ≠ k} (X - θ)/(k - θ)` is a real polynomial.
* `SimpleGraph.isRegular_of_exists_aeval_eq_of_one`: a finite graph for which `J` is a
  polynomial in `A`, with coefficients in a commutative semiring of characteristic zero, is
  regular.
* `SimpleGraph.Connected.isRegular_iff_exists_aeval_eq_of_one`: a connected graph is regular if
  and only if `J` is a polynomial in `A` with real coefficients.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 3.3.2, p. 38.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press (1993), Proposition 3.2 and Corollary 3.3, p. 15.

The statements are those of B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
file `ASGT/GraphSpectra/Index.lean`, where they are not proved.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- **The Hoffman polynomial.** For a connected `k`-regular graph on `n` vertices,
`J = n ∏_{θ ≠ k} (A - θI)/(k - θ)`, the product running over the distinct eigenvalues `θ ≠ k`
of the adjacency matrix `A`. -/
theorem Connected.ones_eq_aeval_hoffmanPolynomial (hG : G.Connected) {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    (Matrix.of fun _ _ ↦ (1 : ℝ)) = (Fintype.card V : ℝ) • aeval (G.adjMatrix ℝ)
      (∏ θ ∈ G.adjSpectrum.toFinset.erase (k : ℝ), C ((k : ℝ) - θ)⁻¹ * (X - C θ)) := by
  have := hG.nonempty
  obtain ⟨x₀⟩ := hG.nonempty
  set A := G.adjMatrix ℝ
  set S := G.adjSpectrum.toFinset
  -- The product is the Lagrange basis polynomial `Q` of the node `k` among the eigenvalues.
  set Q := Lagrange.basis S id (k : ℝ)
  have hQ : ∏ θ ∈ S.erase (k : ℝ), C ((k : ℝ) - θ)⁻¹ * (X - C θ) = Q := by
    simp only [Q, Lagrange.basis, Lagrange.basisDivisor, id]
  have hkS : (k : ℝ) ∈ S := by
    rw [Multiset.mem_toFinset, mem_adjSpectrum_iff]
    exact hk.mem_spectrum_adjMatrix (R := ℝ)
  -- `(k - X) Q` is a constant multiple of `∏_θ (X - θ)`, which annihilates `A`.
  have hkQ : ((k : ℝ[X]) - X) * Q =
      -C (Lagrange.nodalWeight S id (k : ℝ)) * Lagrange.nodal S id := by
    have h := EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero (k : ℝ))
      (Lagrange.X_sub_C_dvd_nodal id hkS)
    rw [C_eq_natCast] at h
    simp only [Q, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hkS, id, C_eq_natCast]
    linear_combination -C (Lagrange.nodalWeight S id (k : ℝ)) * h
  have hann : aeval A (Lagrange.nodal S id) = 0 := by
    simpa [S, Lagrange.nodal_eq, adjSpectrum_eq_roots_charpoly] using
      IsHermitian.aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero (G.isHermitian_adjMatrix ℝ)
  have hLQ : G.lapMatrix ℝ * aeval A Q = 0 := by
    have hL : G.lapMatrix ℝ = aeval A ((k : ℝ[X]) - X) := by
      rw [map_sub, map_natCast, aeval_X, hk.lapMatrix_eq ℝ]
    rw [hL, ← map_mul, hkQ, map_mul, hann, mul_zero]
  -- So the columns of `Q(A)` are constant, and by symmetry its rows are too.
  have hsymm : (aeval A Q).IsSymm :=
    ((G.isHermitian_adjMatrix ℝ).isSelfAdjoint.aeval Q).isHermitian.isSymm
  have hconst (u v : V) := hG.preconnected.eq_of_lapMatrix_mul_eq_zero hsymm hLQ u v x₀ x₀
  -- The row sums of `Q(A)` are `Q(k) = 1`.
  have heval : Q.eval (k : ℝ) = 1 := Lagrange.eval_basis_self (Set.injOn_id _) hkS
  have hsum : (aeval A Q *ᵥ 1) x₀ = (Q.eval (k : ℝ) • (1 : V → ℝ)) x₀ :=
    congrFun (hk.aeval_adjMatrix_mulVec_one Q) x₀
  simp only [mulVec_apply_eq_sum, Pi.one_apply, mul_one,
    hconst, sum_const, card_univ, nsmul_eq_mul, heval, one_smul] at hsum
  ext u v
  simp [hQ, hconst, hsum]

/-- A finite graph for which the all-ones matrix `J` is a polynomial in the adjacency matrix `A`,
with coefficients in a commutative semiring of characteristic zero, is regular. -/
theorem isRegular_of_exists_aeval_eq_of_one {R : Type*} [CommSemiring R] [CharZero R]
    (h : ∃ p : R[X], aeval (G.adjMatrix R) p = Matrix.of fun _ _ ↦ (1 : R)) :
    ∃ k, G.IsRegularOfDegree k := by
  obtain ⟨p, hp⟩ := h
  refine (commute_adjMatrix_of_one_iff (R := R)).1 ?_
  simpa only [aeval_X, hp] using (Commute.all X p).map (aeval (G.adjMatrix R))

/-- **Hoffman's criterion.** A connected graph is regular if and only if the all-ones matrix `J`
is a polynomial with real coefficients in the adjacency matrix `A`. -/
theorem Connected.isRegular_iff_exists_aeval_eq_of_one (hG : G.Connected) :
    (∃ k, G.IsRegularOfDegree k) ↔
      ∃ p : ℝ[X], aeval (G.adjMatrix ℝ) p = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  classical
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, isRegular_of_exists_aeval_eq_of_one⟩
  rw [hG.ones_eq_aeval_hoffmanPolynomial hk, ← map_smul]
  exact ⟨_, rfl⟩

end SimpleGraph
