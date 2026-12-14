/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Hoffman's criterion and the Hoffman polynomial

Let `G` be a connected graph on `n` vertices with adjacency matrix `A`, and let `J` be the
all-ones matrix. If `G` is `k`-regular, then `J = n ∏_{θ ≠ k} (A - θI)/(k - θ)`, the product
running over the distinct eigenvalues `θ ≠ k` of `A`. Consequently a connected graph is regular
if and only if `J` is a polynomial in `A` (Hoffman's criterion). Connectivity is needed for the
forward direction: in the disjoint union of two edges every polynomial in `A` vanishes between
the two components.

The product `P = ∏_{θ ≠ k} (X - θ)/(k - θ)` satisfies `(k - X) P(X) = c ∏_θ (X - θ)` for a
constant `c`, and the right side annihilates the symmetric matrix `A`. For a `k`-regular graph,
`k - A` is the Laplacian `L`, so `L P(A) = P(A) L = 0`; for a connected graph the kernel of `L`
consists of the constant vectors, hence `P(A)` is a constant matrix. Its row sums are `P(k) = 1`,
since `A 𝟙 = k 𝟙`, so `n P(A) = J`.

## Main results

* `SimpleGraph.Connected.ones_eq_aeval_hoffmanPolynomial`: for a connected `k`-regular graph,
  `J = n • P(A)`.
* `SimpleGraph.Connected.isRegular_iff_exists_aeval_eq_of_one`: a connected graph is regular if
  and only if `J` is a polynomial in `A`.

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
  have hne := hG.nonempty
  set A := G.adjMatrix ℝ
  set S := G.adjSpectrum.toFinset
  set Q := ∏ θ ∈ S.erase (k : ℝ), C ((k : ℝ) - θ)⁻¹ * (X - C θ) with hQ
  have hkS : (k : ℝ) ∈ S := by
    rw [Multiset.mem_toFinset, mem_adjSpectrum_iff]
    exact hk.mem_spectrum_adjMatrix (R := ℝ)
  -- `Q (k - X)` is a constant multiple of `∏_θ (X - θ)`, which annihilates `A`.
  have hQk : Q * ((k : ℝ[X]) - X) =
      -C (∏ θ ∈ S.erase (k : ℝ), ((k : ℝ) - θ)⁻¹) * ∏ θ ∈ S, (X - C θ) := by
    rw [hQ, prod_mul_distrib, ← map_prod, ← mul_prod_erase S (fun θ ↦ X - C θ) hkS,
      ← C_eq_natCast]
    ring
  have hann : aeval A (∏ θ ∈ S, (X - C θ)) = 0 := by
    simpa [S, adjSpectrum_eq_roots_charpoly] using
      IsHermitian.aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero (G.isHermitian_adjMatrix ℝ)
  have hL : G.lapMatrix ℝ = aeval A ((k : ℝ[X]) - X) := by
    rw [map_sub, map_natCast, aeval_X, hk.lapMatrix_eq ℝ]
  have hMQ : aeval A Q * G.lapMatrix ℝ = 0 := by
    rw [hL, ← map_mul, hQk, map_mul, hann, mul_zero]
  have hQM : G.lapMatrix ℝ * aeval A Q = 0 := by
    rw [hL, ← map_mul, mul_comm ((k : ℝ[X]) - X), map_mul, ← hL, hMQ]
  have hQMT : G.lapMatrix ℝ * (aeval A Q)ᵀ = 0 := by
    conv_lhs => rw [← (G.isSymm_lapMatrix ℝ).eq]
    rw [← transpose_mul, hMQ, transpose_zero]
  -- Hence `Q(A)` is constant, and its row sums are `Q(k) = 1`.
  obtain ⟨x₀⟩ := hne
  set c := aeval A Q x₀ x₀
  have hconst (u v : V) : aeval A Q u v = c :=
    (hG.apply_eq_of_lapMatrix_mul_eq_zero hQM u x₀ v).trans
      (hG.apply_eq_of_lapMatrix_mul_eq_zero hQMT v x₀ x₀)
  have heval : Q.eval (k : ℝ) = 1 := by
    rw [hQ, eval_prod]
    refine prod_eq_one fun θ hθ ↦ ?_
    simp [inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_mem_erase hθ).symm)]
  have h1 : Matrix.toLinAlgEquiv' A (fun _ ↦ (1 : ℝ)) = (k : ℝ) • fun _ ↦ (1 : ℝ) := by
    funext v
    simpa [A] using adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hk (v := v)
  have hsum := congrFun (Module.End.aeval_apply_of_mem_apply_eq_smul (p := Q) h1) x₀
  rw [aeval_algHom_apply, toLinAlgEquiv'_apply, heval, one_smul] at hsum
  simp only [mulVec, dotProduct, mul_one, hconst, sum_const, card_univ, nsmul_eq_mul] at hsum
  ext u v
  simp [hconst, hsum]

/-- **Hoffman's criterion.** A connected graph is regular if and only if the all-ones matrix `J`
is a polynomial in the adjacency matrix `A`. -/
theorem Connected.isRegular_iff_exists_aeval_eq_of_one (hG : G.Connected) :
    (∃ k, G.IsRegularOfDegree k) ↔
      ∃ p : ℝ[X], aeval (G.adjMatrix ℝ) p = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  classical
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨C (Fintype.card V : ℝ) *
    ∏ θ ∈ G.adjSpectrum.toFinset.erase (k : ℝ), C ((k : ℝ) - θ)⁻¹ * (X - C θ), ?_⟩,
    fun ⟨p, hp⟩ ↦ ?_⟩
  · rw [hG.ones_eq_aeval_hoffmanPolynomial hk, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  -- `J = p(A)` commutes with `A`, so all row sums `d(v)` of `A` equal its column sums `d(w)`.
  have hc := ((Commute.all X p).map (aeval (G.adjMatrix ℝ))).eq
  rw [aeval_X, hp] at hc
  obtain ⟨x₀⟩ := hG.nonempty
  refine ⟨G.degree x₀, fun v ↦ ?_⟩
  have h := congrFun (congrFun hc v) x₀
  simp only [adjMatrix_mul_apply, mul_adjMatrix_apply, of_apply, sum_const, nsmul_eq_mul,
    mul_one, card_neighborFinset_eq_degree] at h
  exact_mod_cast h

end SimpleGraph
