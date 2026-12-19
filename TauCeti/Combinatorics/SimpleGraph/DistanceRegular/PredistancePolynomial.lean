/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Regular
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Polynomial
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# The adjacency spectral measure and the predistance polynomials of a graph

Let `A` be the adjacency matrix of a finite simple graph `G` on `n` vertices with `D + 1`
distinct adjacency eigenvalues. The *adjacency spectral measure* `G.adjSpectralMeasure` is the
empirical finite measure `(1 / n) ∑ δ_θ` over the adjacency eigenvalues with multiplicity; for a
nonempty graph it agrees with `Matrix.spectralMeasure (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ)`.

The `TauCeti.OrthogonalPolynomials.pairing` of `G.adjSpectralMeasure` is
`⟨p, q⟩ = (1 / n) ∑ p(θ) q(θ) = tr ((p q)(A)) / n`. The monic orthogonal polynomials of
`G.adjSpectralMeasure` are `r_i = TauCeti.OrthogonalPolynomials.monic G.adjSpectralMeasure i`, and
the *predistance polynomial* `p_i` is the scalar multiple of `r_i` with `⟨p_i, p_i⟩ = p_i(k)`.
For a `k`-regular graph and `i, j ≤ D`, `deg p_i = i`, `⟨p_i, p_j⟩ = δ_(ij) p_i(k)` and
`p_i(k) > 0`. For a connected `k`-regular graph, `∑_(i ≤ D) p_i` equals
`SimpleGraph.hoffmanPolynomial G k`, so `∑_(i ≤ D) p_i(A) = J`.

## Main definitions

* `SimpleGraph.adjSpectralMeasure`: the empirical spectral measure `(1 / n) ∑ δ_θ` of the
  adjacency matrix of `G`.
* `SimpleGraph.predistancePolynomial`: the predistance polynomial `p_i = (r_i(k) / ⟨r_i, r_i⟩) r_i`.

## Main results

* `SimpleGraph.adjSpectralMeasure_eq_spectralMeasure`: on a nonempty graph,
  `G.adjSpectralMeasure` equals `Matrix.spectralMeasure (G.adjMatrix ℝ) _`.
* `SimpleGraph.pairing_adjSpectralMeasure_eq_sum_adjSpectrum`:
  `⟨p, q⟩ = (1 / n) ∑ p(θ) q(θ)`.
* `SimpleGraph.pairing_adjSpectralMeasure_eq_trace_aeval_mul`:
  `⟨p, q⟩ = tr ((p q)(A)) / n`.
* `SimpleGraph.support_adjSpectralMeasure`: the support of `G.adjSpectralMeasure` is the set of
  distinct adjacency eigenvalues.
* `SimpleGraph.predistancePolynomial_zero`: `p_0 = 1` on a nonempty graph.
* `SimpleGraph.predistancePolynomial_spec`: **the predistance polynomials** of a `k`-regular
  graph.
* `SimpleGraph.sum_predistancePolynomial_eq_of_pairing`: a polynomial `L` of degree at most `D`
  with `⟨L, r_i⟩ = r_i(k)` for all `i ≤ D` equals `p_0 + ⋯ + p_D`.
* `SimpleGraph.sum_aeval_predistancePolynomial`: **the Hoffman polynomial**,
  `∑_(i ≤ D) p_i(A) = J` for a connected regular graph.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.11,
  p. 184.
* M. A. Fiol and E. Garriga, *From local adjacency polynomials to locally pseudo-distance-regular
  graphs*, J. Combin. Theory Ser. B 71 (1997), 162–183.
-/

public section

open Finset Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials TauCeti.Probability
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The adjacency spectral measure -/

/-- The empirical spectral measure `(1 / |V|) ∑ δ_θ` of the adjacency matrix of `G`, with
eigenvalues counted with multiplicity (zero on the empty graph). -/
noncomputable def adjSpectralMeasure : Measure ℝ :=
  (empiricalFiniteMeasure G.adjEigenvalues : Measure ℝ)

/-- On a nonempty graph, `G.adjSpectralMeasure` agrees with the matrix spectral measure
`Matrix.spectralMeasure (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ)`. -/
theorem adjSpectralMeasure_eq_spectralMeasure [Nonempty V] :
    G.adjSpectralMeasure =
      (Matrix.spectralMeasure (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) : Measure ℝ) := by
  rw [adjSpectralMeasure, Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure, adjEigenvalues_def]

/-- Every real-valued function is integrable against `G.adjSpectralMeasure`. -/
theorem integrable_adjSpectralMeasure (f : ℝ → ℝ) : Integrable f G.adjSpectralMeasure :=
  integrable_empiricalFiniteMeasure f

/-- Every monomial is integrable against `G.adjSpectralMeasure`. -/
theorem integrable_pow_adjSpectralMeasure (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) G.adjSpectralMeasure :=
  G.integrable_adjSpectralMeasure _

/-- **The spectral pairing over the spectrum**: `⟨p, q⟩ = (1 / n) ∑ p(θ) q(θ)`, the sum over
the adjacency spectrum with multiplicity. -/
theorem pairing_adjSpectralMeasure_eq_sum_adjSpectrum (p q : ℝ[X]) :
    pairing G.adjSpectralMeasure p q =
      (G.adjSpectrum.map fun θ ↦ p.eval θ * q.eval θ).sum / Fintype.card V := by
  rw [pairing_def, adjSpectralMeasure,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul, inv_mul_eq_div,
    Fintype.card_fin, adjSpectrum_def, Multiset.map_map]
  rfl

/-- **The spectral pairing via trace**: `⟨p, q⟩ = tr ((p q)(A)) / n`. -/
theorem pairing_adjSpectralMeasure_eq_trace_aeval_mul (p q : ℝ[X]) :
    pairing G.adjSpectralMeasure p q = (aeval (G.adjMatrix ℝ) (p * q)).trace / Fintype.card V := by
  rw [pairing_adjSpectralMeasure_eq_sum_adjSpectrum, trace_aeval_adjMatrix]
  simp only [eval_mul]

/-- The topological support of `G.adjSpectralMeasure` is the set of distinct adjacency
eigenvalues. -/
theorem support_adjSpectralMeasure :
    G.adjSpectralMeasure.support = (G.adjSpectrum.toFinset : Set ℝ) := by
  rw [adjSpectralMeasure, empiricalFiniteMeasure_toMeasure, Measure.support_finset_sum]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Finset.mem_coe,
    Multiset.mem_toFinset, adjSpectrum_def, Multiset.mem_map, Finset.mem_val]
  have hc : (((Fintype.card (Fin (Fintype.card V)) : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 := by
    simp
  constructor
  · rintro ⟨i, hi⟩
    rw [Measure.support_smul_measure _ _ hc, Measure.support_dirac, closure_singleton] at hi
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, by
      rw [Measure.support_smul_measure _ _ hc, Measure.support_dirac, closure_singleton]
      rfl⟩

/-- The cardinality of the support of `G.adjSpectralMeasure` is the number of distinct adjacency
eigenvalues. -/
theorem encard_support_adjSpectralMeasure :
    G.adjSpectralMeasure.support.encard = (#G.adjSpectrum.toFinset : ℕ∞) := by
  rw [support_adjSpectralMeasure, Set.encard_coe_eq_coe_finsetCard]

/-- If every adjacency eigenvalue is at most `k`, then `G.adjSpectralMeasure` is concentrated on
`(-∞, k]`. -/
theorem ae_le_adjSpectralMeasure {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) :
    ∀ᵐ x ∂G.adjSpectralMeasure, x ≤ k := by
  filter_upwards [Measure.support_mem_ae] with x hx
  rw [support_adjSpectralMeasure, Finset.mem_coe, Multiset.mem_toFinset] at hx
  exact hk x hx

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
  simp only [predistancePolynomial_def, pairing_C_mul_left, pairing_C_mul_right]
  have horth : pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure i)
      (monic G.adjSpectralMeasure j) = 0 := by
    rcases hij.lt_or_gt with h | h
    · rw [pairing_comm]
      exact pairing_monic_monic_eq_zero G.integrable_pow_adjSpectralMeasure h
    · exact pairing_monic_monic_eq_zero G.integrable_pow_adjSpectralMeasure h
  rw [horth, mul_zero, mul_zero]

/-- `p_i` has degree at most `i`. -/
theorem natDegree_predistancePolynomial_le (k : ℝ) (i : ℕ) :
    (G.predistancePolynomial k i).natDegree ≤ i := by
  rw [predistancePolynomial_def]
  exact (natDegree_C_mul_le _ _).trans (natDegree_monic G.adjSpectralMeasure i).le

/-- When every adjacency eigenvalue is at most `k`, `p_i` has exact degree `i` for `i` less
than the number of distinct eigenvalues. -/
theorem natDegree_predistancePolynomial {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) : (G.predistancePolynomial k i).natDegree = i := by
  have hi' : (i : ℕ∞) < G.adjSpectralMeasure.support.encard := by
    rw [encard_support_adjSpectralMeasure]
    exact_mod_cast hi
  have hne : (monic G.adjSpectralMeasure i).eval k ≠ 0 :=
    eval_monic_ne_zero_of_ae_le G.integrable_pow_adjSpectralMeasure hi'
      (Or.inl (G.ae_le_adjSpectralMeasure hk))
  have hpos : 0 < pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure i)
      (monic G.adjSpectralMeasure i) :=
    pairing_monic_self_pos G.integrable_pow_adjSpectralMeasure hi'
  rw [predistancePolynomial_def, natDegree_C_mul (div_ne_zero hne hpos.ne'), natDegree_monic]

/-- When every adjacency eigenvalue is at most `k`, `p_i(k) > 0` for `i` less than the number
of distinct eigenvalues. -/
theorem eval_predistancePolynomial_pos {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) : 0 < (G.predistancePolynomial k i).eval k := by
  have hi' : (i : ℕ∞) < G.adjSpectralMeasure.support.encard := by
    rw [encard_support_adjSpectralMeasure]
    exact_mod_cast hi
  have hne : (monic G.adjSpectralMeasure i).eval k ≠ 0 :=
    eval_monic_ne_zero_of_ae_le G.integrable_pow_adjSpectralMeasure hi'
      (Or.inl (G.ae_le_adjSpectralMeasure hk))
  have hpos : 0 < pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure i)
      (monic G.adjSpectralMeasure i) :=
    pairing_monic_self_pos G.integrable_pow_adjSpectralMeasure hi'
  rw [eval_predistancePolynomial]
  exact div_pos ((sq_nonneg _).lt_of_ne (pow_ne_zero 2 hne).symm) hpos

/-- **The predistance polynomials.** For a `k`-regular graph with `D + 1` distinct adjacency
eigenvalues and `i, j ≤ D`: `deg p_i = i`, `⟨p_i, p_j⟩ = δ_(ij) p_i(k)` and `p_i(k) > 0`. -/
theorem predistancePolynomial_spec {k : ℕ} (hk : G.IsRegularOfDegree k)
    {i j : ℕ} (hi : i < #G.adjSpectrum.toFinset) :
    (G.predistancePolynomial k i).natDegree = i ∧
      pairing G.adjSpectralMeasure (G.predistancePolynomial k i) (G.predistancePolynomial k j) =
        (if i = j then (G.predistancePolynomial k i).eval (k : ℝ) else 0) ∧
      0 < (G.predistancePolynomial k i).eval (k : ℝ) := by
  have hle : ∀ θ ∈ G.adjSpectrum, θ ≤ k := fun θ hθ ↦ hk.le_of_mem_adjSpectrum hθ
  refine ⟨G.natDegree_predistancePolynomial hle hi, ?_, G.eval_predistancePolynomial_pos hle hi⟩
  split_ifs with hij
  · subst hij
    exact G.pairing_predistancePolynomial_self _ _
  · exact G.pairing_predistancePolynomial_eq_zero_of_ne _ hij

/-- Let `D + 1` be the number of distinct adjacency eigenvalues. If a polynomial `L` of degree at
most `D` satisfies `⟨L, r_i⟩ = r_i(k)` for every `i ≤ D`, then `L = p_0 + ⋯ + p_D`. -/
theorem sum_predistancePolynomial_eq_of_pairing {k : ℝ} {L : ℝ[X]}
    (hdeg : L.natDegree < #G.adjSpectrum.toFinset)
    (hL : ∀ i < #G.adjSpectrum.toFinset,
      pairing G.adjSpectralMeasure L (monic G.adjSpectralMeasure i) =
        (monic G.adjSpectralMeasure i).eval k) :
    ∑ i ∈ range #G.adjSpectrum.toFinset, G.predistancePolynomial k i = L := by
  set m := #G.adjSpectrum.toFinset
  have hsum_deg : (∑ i ∈ range m, G.predistancePolynomial k i).natDegree < m := by
    by_cases hm : m = 0
    · omega
    · exact (natDegree_sum_le_of_forall_le (range m) (G.predistancePolynomial k) (m - 1) fun i hi ↦
        Nat.le_pred_of_lt ((G.natDegree_predistancePolynomial_le k i).trans_lt
          (Finset.mem_range.1 hi))).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hm) one_pos)
  have hdiff_deg : (∑ i ∈ range m, G.predistancePolynomial k i - L).natDegree < m :=
    (natDegree_sub_le _ _).trans_lt (max_lt hsum_deg hdeg)
  have hm_encard : (m : ℕ∞) ≤ G.adjSpectralMeasure.support.encard := by
    rw [encard_support_adjSpectralMeasure]
  refine sub_eq_zero.1 (eq_zero_of_natDegree_lt_of_pairing_monic_eq_zero
    G.integrable_pow_adjSpectralMeasure hm_encard hdiff_deg fun d hd ↦ ?_)
  rw [pairing_sub_right G.integrable_pow_adjSpectralMeasure,
    pairing_sum_right G.integrable_pow_adjSpectralMeasure, pairing_comm G.adjSpectralMeasure _ L,
    hL d hd, sub_eq_zero]
  have hd' : (d : ℕ∞) < G.adjSpectralMeasure.support.encard := by
    rw [encard_support_adjSpectralMeasure]
    exact_mod_cast hd
  have hN : pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure d)
      (monic G.adjSpectralMeasure d) ≠ 0 :=
    (pairing_monic_self_pos G.integrable_pow_adjSpectralMeasure hd').ne'
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.2 hd) fun i hi hid ↦ by
    rw [predistancePolynomial_def, pairing_C_mul_right]
    have horth : pairing G.adjSpectralMeasure (monic G.adjSpectralMeasure d)
        (monic G.adjSpectralMeasure i) = 0 := by
      rcases hid.lt_or_gt with h | h
      · exact pairing_monic_monic_eq_zero G.integrable_pow_adjSpectralMeasure h
      · rw [pairing_comm]
        exact pairing_monic_monic_eq_zero G.integrable_pow_adjSpectralMeasure h
    rw [horth, mul_zero]]
  simp [predistancePolynomial_def, pairing_C_mul_right, hN]

/-- **The Hoffman polynomial.** For a connected `k`-regular graph with `D + 1` distinct
adjacency eigenvalues, `p_0(A) + ⋯ + p_D(A) = J`, the all-ones matrix. -/
theorem sum_aeval_predistancePolynomial {k : ℕ} (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) :
    ∑ i ∈ range #G.adjSpectrum.toFinset, aeval (G.adjMatrix ℝ) (G.predistancePolynomial k i) =
      Matrix.of fun _ _ ↦ 1 := by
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
  rw [← map_sum, G.sum_predistancePolynomial_eq_of_pairing hdeg fun i _ ↦ hLq _]
  exact (hc.ones_eq_aeval_hoffmanPolynomial hk).symm

end SimpleGraph
