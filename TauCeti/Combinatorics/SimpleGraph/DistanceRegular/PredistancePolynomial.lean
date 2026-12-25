/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.Analysis.OrthogonalPolynomials.KernelPolynomial
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Regular
public import TauCeti.Combinatorics.SimpleGraph.Spectrum.SpectralMeasure
import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.DistinctEigenvalues
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius

/-!
# The predistance polynomials of a graph

Let `A` be the adjacency matrix of a finite simple graph `G` on `n` vertices with `D + 1`
distinct adjacency eigenvalues, and let `G.adjSpectralMeasure` be its adjacency spectral measure
from `TauCeti.Combinatorics.SimpleGraph.Spectrum.SpectralMeasure`, whose
`TauCeti.OrthogonalPolynomials.pairing` is `⟨p, q⟩ = (1 / n) ∑ p(θ) q(θ)`. The monic orthogonal
polynomials of `G.adjSpectralMeasure` are
`r_i = TauCeti.OrthogonalPolynomials.monic G.adjSpectralMeasure i`, and the *predistance
polynomial* `p_i` is the scalar multiple of `r_i` with `⟨p_i, p_i⟩ = p_i(k)`. For a `k`-regular
graph and `i, j ≤ D`, `deg p_i = i`, `⟨p_i, p_j⟩ = δ_(ij) p_i(k)` and `p_i(k) > 0`. For a
connected `k`-regular graph, `∑_(i ≤ D) p_i` equals `SimpleGraph.hoffmanPolynomial G k`, so
`∑_(i ≤ D) p_i(A) = J`.

## Main definitions

* `SimpleGraph.predistancePolynomial`: the predistance polynomial `p_i = (r_i(k) / ⟨r_i, r_i⟩) r_i`.

## Main results

* `SimpleGraph.predistancePolynomial_zero`: `p_0 = 1` on a nonempty graph.
* `SimpleGraph.predistancePolynomial_eq_zero`: `p_i = 0` for `i > D`.
* `SimpleGraph.aeval_predistancePolynomial_apply_eq_zero_of_lt_dist`: `p_i(A)` vanishes at the
  pairs of vertices at distance more than `i`.
* `SimpleGraph.predistancePolynomial_spec`: **the predistance polynomials** of a `k`-regular
  graph.
* `SimpleGraph.sum_predistancePolynomial_eq_kernelPolynomial`: the partial sum of the first
  `n + 1` predistance polynomials equals the `n`-th kernel polynomial of `G.adjSpectralMeasure`.
* `SimpleGraph.sum_predistancePolynomial_eq_of_pairing`: a polynomial `L` of degree at most `D`
  with `⟨L, r_i⟩ = r_i(k)` for all `i ≤ D` equals `p_0 + ⋯ + p_D`.
* `SimpleGraph.sum_predistancePolynomial_eq_hoffmanPolynomial`: **the Hoffman polynomial**,
  `∑_(i ≤ D) p_i = SimpleGraph.hoffmanPolynomial G k` for a connected `k`-regular graph.
* `SimpleGraph.sum_aeval_predistancePolynomial`: `∑_(i ≤ D) p_i(A) = J` for a connected
  `k`-regular graph.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.11,
  p. 184.
* M. A. Fiol and E. Garriga, *From local adjacency polynomials to locally pseudo-distance-regular
  graphs*, J. Combin. Theory Ser. B 71 (1997), 162–183.
-/

public section

open Finset Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials TauCeti.Probability

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Predistance polynomials -/

/-- The `i`-th **predistance polynomial** `p_i` of `G` at `k`, defined as the scalar multiple
`(r_i(k) / ⟨r_i, r_i⟩) r_i` of the `i`-th monic orthogonal polynomial
`r_i = TauCeti.OrthogonalPolynomials.monic G.adjSpectralMeasure i`. -/
noncomputable def predistancePolynomial (k : ℝ) (i : ℕ) : ℝ[X] :=
  let r := monic G.adjSpectralMeasure i
  C (r.eval k / pairing G.adjSpectralMeasure r r) * r

/-- The defining formula of `SimpleGraph.predistancePolynomial`. -/
theorem predistancePolynomial_def (k : ℝ) (i : ℕ) :
    G.predistancePolynomial k i =
      C ((monic G.adjSpectralMeasure i).eval k /
        pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure i)
          (monic G.adjSpectralMeasure i)) *
      monic G.adjSpectralMeasure i := (rfl)

/-- `p_0 = 1` for any nonempty graph and any `k`. -/
@[simp]
theorem predistancePolynomial_zero [Nonempty V] (k : ℝ) : G.predistancePolynomial k 0 = 1 := by
  have h1 : pairing G.adjSpectralMeasure 1 1 = 1 := by
    rw [pairing_adjSpectralMeasure_eq_sum_adjSpectrum]
    simp [G.card_adjSpectrum]
  simp [predistancePolynomial_def, h1]

/-- Evaluation of `p_i` at `k`: `p_i(k) = r_i(k)² / ⟨r_i, r_i⟩`. -/
theorem eval_predistancePolynomial (k : ℝ) (i : ℕ) :
    (G.predistancePolynomial k i).eval k =
      ((monic G.adjSpectralMeasure i).eval k) ^ 2 /
        pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure i)
          (monic G.adjSpectralMeasure i) := by
  simp only [predistancePolynomial_def, eval_mul, eval_C]
  ring

/-- The normalisation identity `⟨p_i, p_i⟩ = p_i(k)`. -/
theorem pairing_predistancePolynomial_self (k : ℝ) (i : ℕ) :
    pairing G.adjSpectralMeasure (G.predistancePolynomial k i) (G.predistancePolynomial k i) =
      (G.predistancePolynomial k i).eval k := by
  rw [predistancePolynomial_def, pairing_C_mul_left, pairing_C_mul_right, eval_mul, eval_C]
  set r := monic G.adjSpectralMeasure i
  set N := pairing G.adjSpectralMeasure r r
  by_cases hN : N = 0
  · simp [hN]
  · field_simp [hN]

/-- Distinct predistance polynomials are orthogonal: `⟨p_i, p_j⟩ = 0` for `i ≠ j`. -/
theorem pairing_predistancePolynomial_eq_zero_of_ne (k : ℝ) {i j : ℕ} (hij : i ≠ j) :
    pairing G.adjSpectralMeasure (G.predistancePolynomial k i) (G.predistancePolynomial k j) =
      0 := by
  simp only [predistancePolynomial_def, pairing_C_mul_left, pairing_C_mul_right,
    (isOrthogonal_monic G.integrable_pow_adjSpectralMeasure).pairing_eq_zero i j hij, mul_zero]

/-- `p_i` has degree at most `i`. -/
theorem natDegree_predistancePolynomial_le (k : ℝ) (i : ℕ) :
    (G.predistancePolynomial k i).natDegree ≤ i := by
  rw [predistancePolynomial_def]
  exact (natDegree_C_mul_le _ _).trans (natDegree_monic G.adjSpectralMeasure i).le

/-- `p_i = 0` for `i` at least the number of distinct eigenvalues, where `⟨r_i, r_i⟩ = 0`. -/
theorem predistancePolynomial_eq_zero (k : ℝ) {i : ℕ} (hi : #G.adjSpectrum.toFinset ≤ i) :
    G.predistancePolynomial k i = 0 := by
  have h := (normSq_monic_eq_zero_iff G.integrable_pow_adjSpectralMeasure (n := i)).2
    (by simpa using hi)
  rw [predistancePolynomial_def, ← normSq_def, h, div_zero, C_0, zero_mul]

/-- The entry of `p_i(A)` at a pair of vertices at distance more than `i` vanishes. -/
theorem aeval_predistancePolynomial_apply_eq_zero_of_lt_dist (k : ℝ) {i : ℕ} {x y : V}
    (h : i < G.dist x y) : aeval (G.adjMatrix ℝ) (G.predistancePolynomial k i) x y = 0 :=
  G.aeval_adjMatrix_apply_eq_zero_of_natDegree_lt_dist
    ((G.natDegree_predistancePolynomial_le k i).trans_lt h)

private theorem pairing_monic_self_pos_adjSpectralMeasure {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) :
    0 < pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure i)
      (monic G.adjSpectralMeasure i) :=
  pairing_monic_self_pos G.integrable_pow_adjSpectralMeasure
    (by simpa using hi)

private theorem eval_monic_adjSpectralMeasure_ne_zero {k : ℝ}
    (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ} (hi : i < #G.adjSpectrum.toFinset) :
    (monic G.adjSpectralMeasure i).eval k ≠ 0 :=
  eval_monic_ne_zero_of_ae_le G.integrable_pow_adjSpectralMeasure
    (by simpa using hi)
    (Or.inl (G.ae_le_adjSpectralMeasure hk))

/-- When every adjacency eigenvalue is at most `k`, `p_i` has exact degree `i` for `i` less
than the number of distinct eigenvalues. -/
theorem natDegree_predistancePolynomial {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) : (G.predistancePolynomial k i).natDegree = i := by
  rw [predistancePolynomial_def, natDegree_C_mul (div_ne_zero
    (G.eval_monic_adjSpectralMeasure_ne_zero hk hi)
    (G.pairing_monic_self_pos_adjSpectralMeasure hi).ne'), natDegree_monic]

/-- When every adjacency eigenvalue is at most `k`, `p_i(k) > 0` for `i` less than the number
of distinct eigenvalues. -/
theorem eval_predistancePolynomial_pos {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) : 0 < (G.predistancePolynomial k i).eval k := by
  rw [eval_predistancePolynomial]
  exact div_pos
    ((sq_nonneg _).lt_of_ne (pow_ne_zero 2 (G.eval_monic_adjSpectralMeasure_ne_zero hk hi)).symm)
    (G.pairing_monic_self_pos_adjSpectralMeasure hi)

/-- **The predistance polynomials.** For a `k`-regular graph with `D + 1` distinct adjacency
eigenvalues and `i, j ≤ D`: `deg p_i = i`, `⟨p_i, p_j⟩ = δ_(ij) p_i(k)` and `p_i(k) > 0`. -/
theorem predistancePolynomial_spec {k : ℕ} (hk : G.IsRegularOfDegree k)
    {i j : ℕ} (hi : i < #G.adjSpectrum.toFinset) :
    (G.predistancePolynomial k i).natDegree = i ∧
      pairing G.adjSpectralMeasure (G.predistancePolynomial k i) (G.predistancePolynomial k j) =
        (if i = j then (G.predistancePolynomial k i).eval (k : ℝ) else 0) ∧
      0 < (G.predistancePolynomial k i).eval (k : ℝ) := by
  have hle : ∀ θ ∈ G.adjSpectrum, θ ≤ k := fun θ hθ ↦
    (le_abs_self θ).trans (hk.abs_le_of_mem_adjSpectrum hθ)
  refine ⟨G.natDegree_predistancePolynomial hle hi, ?_, G.eval_predistancePolynomial_pos hle hi⟩
  split_ifs with hij
  · subst hij
    exact G.pairing_predistancePolynomial_self _ _
  · exact G.pairing_predistancePolynomial_eq_zero_of_ne _ hij

/-- The partial sum of the first `n + 1` predistance polynomials equals the `n`-th kernel
polynomial of `G.adjSpectralMeasure` at `k`. -/
theorem sum_predistancePolynomial_eq_kernelPolynomial (k : ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), G.predistancePolynomial k i =
      kernelPolynomial G.adjSpectralMeasure (monic G.adjSpectralMeasure) k n := by
  simp [predistancePolynomial_def, kernelPolynomial_def, normSq_def]

/-- Let `D + 1` be the number of distinct adjacency eigenvalues. If a polynomial `L` of degree at
most `D` satisfies `⟨L, r_i⟩ = r_i(k)` for every `i ≤ D`, then `L = p_0 + ⋯ + p_D`. -/
theorem sum_predistancePolynomial_eq_of_pairing {k : ℝ} {L : ℝ[X]}
    (hdeg : L.natDegree < #G.adjSpectrum.toFinset)
    (hL : ∀ i < #G.adjSpectrum.toFinset,
      pairing G.adjSpectralMeasure L (monic G.adjSpectralMeasure i) =
        (monic G.adjSpectralMeasure i).eval k) :
    ∑ i ∈ range #G.adjSpectrum.toFinset, G.predistancePolynomial k i = L := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #G.adjSpectrum.toFinset ≠ 0)
  rw [hn, sum_predistancePolynomial_eq_kernelPolynomial]
  exact (eq_kernelPolynomial_of_pairing G.integrable_pow_adjSpectralMeasure
    (isOrthogonal_monic G.integrable_pow_adjSpectralMeasure) (by omega)
    (by simpa using hdeg)
    fun i hi ↦ hL i (by omega)).symm

/-- **The Hoffman polynomial.** For a connected `k`-regular graph with `D + 1` distinct
adjacency eigenvalues, the predistance polynomials sum to the Hoffman polynomial:
`p_0 + ⋯ + p_D = G.hoffmanPolynomial k`. -/
theorem sum_predistancePolynomial_eq_hoffmanPolynomial {k : ℕ} (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) :
    ∑ i ∈ range #G.adjSpectrum.toFinset, G.predistancePolynomial k i =
      G.hoffmanPolynomial k := by
  have : Nonempty V := hc.nonempty
  set S := G.adjSpectrum.toFinset
  have hcount := hk.count_adjSpectrum_eq_one hc
  have hkS : (k : ℝ) ∈ S := Multiset.mem_toFinset.2 (Multiset.count_pos.1 (by omega))
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- `G.hoffmanPolynomial k` has degree `< #S`, equals `n` at `k`, and vanishes elsewhere
  set L := G.hoffmanPolynomial k
  have hLq (q : ℝ[X]) : pairing G.adjSpectralMeasure L q = q.eval (k : ℝ) := by
    rw [pairing_adjSpectralMeasure_eq_sum_adjSpectrum, hk.sum_map_adjSpectrum_eq_of_eq_zero hc
      fun θ hθ hθk ↦ by rw [G.eval_hoffmanPolynomial_of_mem_adjSpectrum hθ hθk, zero_mul],
      G.eval_hoffmanPolynomial_self, mul_div_cancel_left₀ _ hn]
  have hdeg : L.natDegree < #S := by
    rw [G.natDegree_hoffmanPolynomial, Finset.card_erase_of_mem hkS]
    exact Nat.sub_lt (Finset.card_pos.2 ⟨_, hkS⟩) one_pos
  exact G.sum_predistancePolynomial_eq_of_pairing hdeg fun i _ ↦ hLq _

/-- For a connected `k`-regular graph with `D + 1` distinct adjacency eigenvalues,
`p_0(A) + ⋯ + p_D(A) = J`, the all-ones matrix. -/
theorem sum_aeval_predistancePolynomial {k : ℕ} (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) :
    ∑ i ∈ range #G.adjSpectrum.toFinset, aeval (G.adjMatrix ℝ) (G.predistancePolynomial k i) =
      Matrix.of fun _ _ ↦ 1 := by
  rw [← map_sum, G.sum_predistancePolynomial_eq_hoffmanPolynomial hc hk]
  exact (hc.ones_eq_aeval_hoffmanPolynomial hk).symm

end SimpleGraph
