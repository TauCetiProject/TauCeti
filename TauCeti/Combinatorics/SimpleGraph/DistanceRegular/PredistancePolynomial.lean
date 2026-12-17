/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Polynomial

/-!
# The spectral pairing and the predistance polynomials of a graph

Let `A` be the adjacency matrix of a finite simple graph on `n` vertices with `D + 1` distinct
adjacency eigenvalues. The *spectral pairing* `⟨p, q⟩ = tr (p(A) q(A)) / n` is a symmetric
bilinear form on the real polynomials. It equals `(1/n) ∑ p(θ) q(θ)` over the adjacency spectrum
with multiplicity, so it is positive semidefinite, positive definite on the polynomials of degree
at most `D`, and multiplication by `X` (indeed by any polynomial) is self-adjoint for it. It is the
pairing `TauCeti.OrthogonalPolynomials.pairing` of the measure `(1/n) ∑ δ_θ`, whose support is
finite; this file works with the trace form, which is what the Hoffman polynomial needs.

The *monic orthogonal polynomials* `r_0, r_1, …` are defined by the three-term recurrence
`r_0 = 1`, `r_1 = X - ⟨X, 1⟩/⟨1, 1⟩` and `r_(i+2) = (X - α_(i+1)) r_(i+1) - β_(i+1) r_i`, with
`α_j = ⟨X r_j, r_j⟩/⟨r_j, r_j⟩` and `β_j = ⟨r_j, r_j⟩/⟨r_(j-1), r_(j-1)⟩`. Each `r_i` is monic of
degree `i`, and for `i ≤ D + 1` it is orthogonal to every polynomial of degree less than `i`. The
*predistance polynomial* `p_i` is the multiple of `r_i` with `⟨p_i, p_i⟩ = p_i(k)`. For a
`k`-regular graph and `i, j ≤ D`, `deg p_i = i`, `⟨p_i, p_j⟩ = δ_(ij) p_i(k)` and `p_i(k) > 0`;
for a connected `k`-regular graph their sum is the Hoffman polynomial, `∑_(i ≤ D) p_i(A) = J`.
The predistance polynomials are the polynomials of the spectral excess theorem for
distance-regular graphs.

## Main definitions

* `SimpleGraph.spectralPairing`: the pairing `⟨p, q⟩ = tr (p(A) q(A)) / n`.
* `SimpleGraph.monicOrthogonalPair`: the pair `(r_i, r_(i+1))` of consecutive monic orthogonal
  polynomials, by the three-term recurrence.
* `SimpleGraph.predistancePolynomial`: the predistance polynomial `p_i = (r_i(k)/⟨r_i, r_i⟩) r_i`.

## Main results

* `SimpleGraph.spectralPairing_eq_sum_adjSpectrum`: `⟨p, q⟩ = (1/n) ∑ p(θ) q(θ)`.
* `SimpleGraph.spectralPairing_mul_left_eq_mul_right`: `⟨r p, q⟩ = ⟨p, r q⟩`.
* `SimpleGraph.spectralPairing_self_pos`: `⟨p, p⟩ > 0` for nonzero `p` of degree at most `D`.
* `SimpleGraph.spectralPairing_monicOrthogonalPair_fst_eq_zero_of_degree_lt`: for `i ≤ D + 1`,
  `r_i` is orthogonal to the polynomials of degree less than `i`.
* `SimpleGraph.eval_monicOrthogonalPair_fst_ne_zero`: `r_i(k) ≠ 0` for `i ≤ D` when every
  adjacency eigenvalue is at most `k`.
* `SimpleGraph.predistancePolynomial_zero`: `p_0 = 1`.
* `SimpleGraph.predistancePolynomial_spec`: **the predistance polynomials** of a `k`-regular
  graph.
* `SimpleGraph.sum_predistancePolynomial_eq_of_spectralPairing`: a polynomial `L` of degree at
  most `D` with `⟨L, r_i⟩ = r_i(k)` for all `i ≤ D` is `p_0 + ⋯ + p_D`.
* `SimpleGraph.sum_aeval_predistancePolynomial`: **the Hoffman polynomial**,
  `∑_(i ≤ D) p_i(A) = J` for a connected regular graph.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.11,
  p. 184.
* M. A. Fiol and E. Garriga, *From local adjacency polynomials to locally pseudo-distance-regular
  graphs*, J. Combin. Theory Ser. B 71 (1997), 162–183.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The spectral pairing -/

/-- The **spectral pairing** `⟨p, q⟩ = tr (p(A) q(A)) / n` on real polynomials, where `A` is the
adjacency matrix of a graph on `n` vertices. -/
noncomputable def spectralPairing (p q : ℝ[X]) : ℝ :=
  (aeval (G.adjMatrix ℝ) p * aeval (G.adjMatrix ℝ) q).trace / Fintype.card V

/-- The defining formula of `SimpleGraph.spectralPairing`. -/
theorem spectralPairing_def (p q : ℝ[X]) :
    G.spectralPairing p q =
      (aeval (G.adjMatrix ℝ) p * aeval (G.adjMatrix ℝ) q).trace / Fintype.card V := (rfl)

/-- The spectral pairing is the normalised trace of the product polynomial:
`⟨p, q⟩ = tr ((p q)(A)) / n`. -/
theorem spectralPairing_eq_trace_aeval_mul (p q : ℝ[X]) :
    G.spectralPairing p q = (aeval (G.adjMatrix ℝ) (p * q)).trace / Fintype.card V := by
  rw [spectralPairing_def, map_mul]

/-- **The spectral pairing over the spectrum**: `⟨p, q⟩ = (1/n) ∑ p(θ) q(θ)`, the sum over the
adjacency spectrum with multiplicity. -/
theorem spectralPairing_eq_sum_adjSpectrum (p q : ℝ[X]) :
    G.spectralPairing p q =
      (G.adjSpectrum.map fun θ ↦ p.eval θ * q.eval θ).sum / Fintype.card V := by
  rw [spectralPairing_eq_trace_aeval_mul, trace_aeval_adjMatrix]
  simp only [eval_mul]

/-- The spectral pairing is symmetric. -/
theorem spectralPairing_comm (p q : ℝ[X]) : G.spectralPairing p q = G.spectralPairing q p := by
  rw [spectralPairing_eq_trace_aeval_mul, spectralPairing_eq_trace_aeval_mul, mul_comm]

/-- Multiplication by a polynomial is self-adjoint for the spectral pairing:
`⟨r p, q⟩ = ⟨p, r q⟩`. For `r = X` this is `⟨X p, q⟩ = ⟨p, X q⟩`. -/
theorem spectralPairing_mul_left_eq_mul_right (r p q : ℝ[X]) :
    G.spectralPairing (r * p) q = G.spectralPairing p (r * q) := by
  rw [spectralPairing_eq_trace_aeval_mul, spectralPairing_eq_trace_aeval_mul, mul_assoc,
    mul_left_comm]

/-- `⟨0, q⟩ = 0`. -/
@[simp]
theorem spectralPairing_zero_left (q : ℝ[X]) : G.spectralPairing 0 q = 0 := by
  simp [spectralPairing_def]

/-- `⟨p, 0⟩ = 0`. -/
@[simp]
theorem spectralPairing_zero_right (p : ℝ[X]) : G.spectralPairing p 0 = 0 := by
  simp [spectralPairing_def]

/-- The spectral pairing is additive in its first argument. -/
theorem spectralPairing_add_left (p₁ p₂ q : ℝ[X]) :
    G.spectralPairing (p₁ + p₂) q = G.spectralPairing p₁ q + G.spectralPairing p₂ q := by
  simp only [spectralPairing_def, map_add, add_mul, trace_add, add_div]

/-- The spectral pairing is additive in its second argument. -/
theorem spectralPairing_add_right (p q₁ q₂ : ℝ[X]) :
    G.spectralPairing p (q₁ + q₂) = G.spectralPairing p q₁ + G.spectralPairing p q₂ := by
  simp only [spectralPairing_def, map_add, mul_add, trace_add, add_div]

/-- `⟨c • p, q⟩ = c ⟨p, q⟩`. -/
theorem spectralPairing_smul_left (c : ℝ) (p q : ℝ[X]) :
    G.spectralPairing (c • p) q = c * G.spectralPairing p q := by
  simp only [spectralPairing_def, map_smul, smul_mul_assoc, trace_smul, smul_eq_mul, mul_div_assoc]

/-- `⟨p, c • q⟩ = c ⟨p, q⟩`. -/
theorem spectralPairing_smul_right (c : ℝ) (p q : ℝ[X]) :
    G.spectralPairing p (c • q) = c * G.spectralPairing p q := by
  rw [spectralPairing_comm, spectralPairing_smul_left, spectralPairing_comm]

/-- `⟨C c * p, q⟩ = c ⟨p, q⟩`. -/
theorem spectralPairing_C_mul_left (c : ℝ) (p q : ℝ[X]) :
    G.spectralPairing (C c * p) q = c * G.spectralPairing p q := by
  rw [← smul_eq_C_mul, spectralPairing_smul_left]

/-- `⟨p, C c * q⟩ = c ⟨p, q⟩`. -/
theorem spectralPairing_C_mul_right (c : ℝ) (p q : ℝ[X]) :
    G.spectralPairing p (C c * q) = c * G.spectralPairing p q := by
  rw [← smul_eq_C_mul, spectralPairing_smul_right]

/-- `⟨C c, q⟩ = c ⟨1, q⟩`. -/
theorem spectralPairing_C_left (c : ℝ) (q : ℝ[X]) :
    G.spectralPairing (C c) q = c * G.spectralPairing 1 q := by
  rw [← mul_one (C c), spectralPairing_C_mul_left]

/-- `⟨p, C c⟩ = c ⟨p, 1⟩`. -/
theorem spectralPairing_C_right (c : ℝ) (p : ℝ[X]) :
    G.spectralPairing p (C c) = c * G.spectralPairing p 1 := by
  rw [← mul_one (C c), spectralPairing_C_mul_right]

/-- `⟨-p, q⟩ = -⟨p, q⟩`. -/
@[simp]
theorem spectralPairing_neg_left (p q : ℝ[X]) :
    G.spectralPairing (-p) q = -G.spectralPairing p q := by
  simp [spectralPairing_def, neg_div]

/-- `⟨p, -q⟩ = -⟨p, q⟩`. -/
@[simp]
theorem spectralPairing_neg_right (p q : ℝ[X]) :
    G.spectralPairing p (-q) = -G.spectralPairing p q := by
  simp [spectralPairing_def, neg_div]

/-- `⟨p₁ - p₂, q⟩ = ⟨p₁, q⟩ - ⟨p₂, q⟩`. -/
theorem spectralPairing_sub_left (p₁ p₂ q : ℝ[X]) :
    G.spectralPairing (p₁ - p₂) q = G.spectralPairing p₁ q - G.spectralPairing p₂ q := by
  rw [sub_eq_add_neg, spectralPairing_add_left, spectralPairing_neg_left, sub_eq_add_neg]

/-- `⟨p, q₁ - q₂⟩ = ⟨p, q₁⟩ - ⟨p, q₂⟩`. -/
theorem spectralPairing_sub_right (p q₁ q₂ : ℝ[X]) :
    G.spectralPairing p (q₁ - q₂) = G.spectralPairing p q₁ - G.spectralPairing p q₂ := by
  rw [sub_eq_add_neg, spectralPairing_add_right, spectralPairing_neg_right, sub_eq_add_neg]

/-- The spectral pairing with a finite sum in the second argument is the sum of the pairings. -/
theorem spectralPairing_sum_right {ι : Type*} (s : Finset ι) (p : ℝ[X]) (q : ι → ℝ[X]) :
    G.spectralPairing p (∑ i ∈ s, q i) = ∑ i ∈ s, G.spectralPairing p (q i) := by
  simp only [spectralPairing_def, map_sum, Finset.mul_sum, trace_sum, Finset.sum_div]

/-- The spectral pairing with a finite sum in the first argument is the sum of the pairings. -/
theorem spectralPairing_sum_left {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (q : ℝ[X]) :
    G.spectralPairing (∑ i ∈ s, p i) q = ∑ i ∈ s, G.spectralPairing (p i) q := by
  simp only [spectralPairing_def, map_sum, Finset.sum_mul, trace_sum, Finset.sum_div]

/-- On a nonempty vertex type, `⟨1, 1⟩ = 1`. -/
@[simp]
theorem spectralPairing_one_one [Nonempty V] : G.spectralPairing 1 1 = 1 := by
  simp [spectralPairing_def, Fintype.card_ne_zero]

/-- If `w` is nonnegative on the adjacency spectrum, then so is every summand `(w p)(θ) p(θ)` of
`⟨w p, p⟩`. -/
private theorem nonneg_of_mem_map_eval_mul_self {w : ℝ[X]}
    (hw : ∀ θ ∈ G.adjSpectrum, 0 ≤ w.eval θ) (p : ℝ[X]) {x : ℝ}
    (hx : x ∈ G.adjSpectrum.map fun θ ↦ (w * p).eval θ * p.eval θ) : 0 ≤ x := by
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hx
  rw [eval_mul, mul_assoc]
  exact mul_nonneg (hw θ hθ) (mul_self_nonneg _)

/-- If `w` is nonnegative on the adjacency spectrum, then `0 ≤ ⟨w p, p⟩`. -/
theorem spectralPairing_mul_self_nonneg {w : ℝ[X]} (hw : ∀ θ ∈ G.adjSpectrum, 0 ≤ w.eval θ)
    (p : ℝ[X]) : 0 ≤ G.spectralPairing (w * p) p := by
  rw [spectralPairing_eq_sum_adjSpectrum]
  exact div_nonneg (Multiset.sum_nonneg fun _ ↦ G.nonneg_of_mem_map_eval_mul_self hw p)
    (Nat.cast_nonneg _)

/-- If `w` is nonnegative on the adjacency spectrum, then `⟨w p, p⟩ = 0` exactly when at each
eigenvalue `w` or `p` vanishes. -/
theorem spectralPairing_mul_self_eq_zero_iff {w : ℝ[X]}
    (hw : ∀ θ ∈ G.adjSpectrum, 0 ≤ w.eval θ) (p : ℝ[X]) :
    G.spectralPairing (w * p) p = 0 ↔ ∀ θ ∈ G.adjSpectrum, w.eval θ = 0 ∨ p.eval θ = 0 := by
  rw [spectralPairing_eq_sum_adjSpectrum]
  constructor
  · intro h θ hθ
    rcases div_eq_zero_iff.1 h with h | h
    · have h0 := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
        (fun _ ↦ G.nonneg_of_mem_map_eval_mul_self hw p) h _ (Multiset.mem_map_of_mem _ hθ)
      simpa [or_assoc] using h0
    · have hcard : Multiset.card G.adjSpectrum = 0 := by
        rw [card_adjSpectrum]
        exact_mod_cast h
      simp [Multiset.card_eq_zero.1 hcard] at hθ
  · intro h
    rw [Multiset.sum_eq_zero fun x hx ↦ ?_, zero_div]
    obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hx
    rcases h θ hθ with h | h <;> simp [h]

/-- The spectral pairing is positive semidefinite: `0 ≤ ⟨p, p⟩`. -/
theorem spectralPairing_self_nonneg (p : ℝ[X]) : 0 ≤ G.spectralPairing p p := by
  simpa using G.spectralPairing_mul_self_nonneg (w := 1) (by simp) p

/-- `⟨p, p⟩ = 0` exactly when `p` vanishes at every adjacency eigenvalue. -/
theorem spectralPairing_self_eq_zero_iff (p : ℝ[X]) :
    G.spectralPairing p p = 0 ↔ ∀ θ ∈ G.adjSpectrum, p.eval θ = 0 := by
  simpa using G.spectralPairing_mul_self_eq_zero_iff (w := 1) (by simp) p

/-- The spectral pairing is positive definite on the polynomials of degree less than the number
of distinct adjacency eigenvalues. -/
theorem spectralPairing_self_pos {p : ℝ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree < #G.adjSpectrum.toFinset) : 0 < G.spectralPairing p p :=
  (G.spectralPairing_self_nonneg p).lt_of_ne' fun h ↦
    hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p _
      (fun θ hθ ↦ (G.spectralPairing_self_eq_zero_iff p).1 h θ (Multiset.mem_toFinset.1 hθ)) hdeg)

/-- If `r` is orthogonal to every polynomial of degree less than `d` and `s` is monic of degree
`d`, the pairing of `r` with a polynomial `q` of degree at most `d` is the coefficient of `X ^ d`
in `q` times `⟨r, s⟩`. -/
private theorem spectralPairing_eq_coeff_mul {r s : ℝ[X]} {d : ℕ}
    (hr : ∀ q : ℝ[X], q.degree < d → G.spectralPairing r q = 0) (hs : s.Monic)
    (hsd : s.natDegree = d) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    G.spectralPairing r q = q.coeff d * G.spectralPairing r s := by
  have hdeg : (q - C (q.coeff d) * s).degree < d := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm ↦ ?_
    rcases hm.eq_or_lt with rfl | hm
    · simp [← hsd, hs.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hm),
        coeff_eq_zero_of_natDegree_lt (hsd.trans_lt hm)]
  have h := hr _ hdeg
  rw [spectralPairing_sub_right, spectralPairing_C_mul_right] at h
  linarith

/-! ### The monic orthogonal polynomials -/

/-- The pair `(r_i, r_(i+1))` of consecutive monic orthogonal polynomials for the spectral
pairing, by the three-term recurrence `r_0 = 1`, `r_1 = X - ⟨X, 1⟩/⟨1, 1⟩` and
`r_(i+2) = (X - α_(i+1)) r_(i+1) - β_(i+1) r_i`, where `α_j = ⟨X r_j, r_j⟩/⟨r_j, r_j⟩` and
`β_j = ⟨r_j, r_j⟩/⟨r_(j-1), r_(j-1)⟩`. The polynomial `r_i` is the first component of the `i`-th
pair. For `i` at least the number of distinct eigenvalues the pairing `⟨r_i, r_i⟩` may vanish,
and the recurrence then divides by `0`. -/
noncomputable def monicOrthogonalPair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, X - C (G.spectralPairing X 1 / G.spectralPairing 1 1))
  | i + 1 =>
    let r := monicOrthogonalPair i
    (r.2, (X - C (G.spectralPairing (X * r.2) r.2 / G.spectralPairing r.2 r.2)) * r.2 -
      C (G.spectralPairing r.2 r.2 / G.spectralPairing r.1 r.1) * r.1)

/-- `r_0 = 1`. -/
@[simp]
theorem monicOrthogonalPair_zero_fst : (G.monicOrthogonalPair 0).fst = 1 := by
  rw [monicOrthogonalPair]

/-- The second component of the `i`-th pair is `r_(i+1)`. -/
@[simp]
theorem monicOrthogonalPair_snd (i : ℕ) :
    (G.monicOrthogonalPair i).snd = (G.monicOrthogonalPair (i + 1)).fst := by
  rw [monicOrthogonalPair.eq_2]

/-- `r_1 = X - ⟨X, 1⟩/⟨1, 1⟩`. -/
theorem monicOrthogonalPair_one_fst :
    (G.monicOrthogonalPair 1).fst = X - C (G.spectralPairing X 1 / G.spectralPairing 1 1) := by
  rw [← monicOrthogonalPair_snd, monicOrthogonalPair]

/-- The three-term recurrence `r_(i+2) = (X - α_(i+1)) r_(i+1) - β_(i+1) r_i`. -/
theorem monicOrthogonalPair_add_two_fst (i : ℕ) :
    (G.monicOrthogonalPair (i + 2)).fst =
      (X - C (G.spectralPairing (X * (G.monicOrthogonalPair (i + 1)).fst)
          (G.monicOrthogonalPair (i + 1)).fst /
        G.spectralPairing (G.monicOrthogonalPair (i + 1)).fst
          (G.monicOrthogonalPair (i + 1)).fst)) * (G.monicOrthogonalPair (i + 1)).fst -
      C (G.spectralPairing (G.monicOrthogonalPair (i + 1)).fst
          (G.monicOrthogonalPair (i + 1)).fst /
        G.spectralPairing (G.monicOrthogonalPair i).fst (G.monicOrthogonalPair i).fst) *
        (G.monicOrthogonalPair i).fst := by
  rw [← monicOrthogonalPair_snd, monicOrthogonalPair.eq_2]

/-- `r_i` is monic of degree `i`. -/
private theorem monic_and_natDegree_monicOrthogonalPair_fst (i : ℕ) :
    (G.monicOrthogonalPair i).fst.Monic ∧ (G.monicOrthogonalPair i).fst.natDegree = i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => exact G.monicOrthogonalPair_one_fst ▸ ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more i h₀ h₁ =>
    -- the recurrence subtracts a polynomial of degree at most `i` from a monic one of degree
    -- `i + 2`, whatever the two coefficients are
    have key (a b : ℝ) (r r' : ℝ[X]) (hr : r.natDegree = i) (hr' : r'.Monic)
        (hd' : r'.natDegree = i + 1) :
        ((X - C a) * r' - C b * r).Monic ∧ ((X - C a) * r' - C b * r).natDegree = i + 2 := by
      have hd := (monic_X_sub_C a).natDegree_mul hr'
      rw [natDegree_X_sub_C, hd'] at hd
      have hlt : (C b * r).natDegree < ((X - C a) * r').natDegree :=
        (natDegree_C_mul_le _ _).trans_lt (by rw [hr, hd]; omega)
      exact ⟨((monic_X_sub_C a).mul hr').sub_of_left (degree_lt_degree hlt),
        (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (by rw [hd]; omega)⟩
    rw [monicOrthogonalPair_add_two_fst]
    exact key _ _ _ _ h₀.2 h₁.1 h₁.2

/-- The polynomial `r_i` is monic. -/
theorem monic_monicOrthogonalPair_fst (i : ℕ) : (G.monicOrthogonalPair i).fst.Monic :=
  (G.monic_and_natDegree_monicOrthogonalPair_fst i).1

/-- The polynomial `r_i` has degree `i`. -/
@[simp]
theorem natDegree_monicOrthogonalPair_fst (i : ℕ) :
    (G.monicOrthogonalPair i).fst.natDegree = i :=
  (G.monic_and_natDegree_monicOrthogonalPair_fst i).2

/-- For `i` less than the number of distinct eigenvalues, `0 < ⟨r_i, r_i⟩`. -/
theorem spectralPairing_monicOrthogonalPair_fst_self_pos {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) :
    0 < G.spectralPairing (G.monicOrthogonalPair i).fst (G.monicOrthogonalPair i).fst :=
  G.spectralPairing_self_pos (G.monic_monicOrthogonalPair_fst i).ne_zero (by simpa using hi)

/-- The inductive step of the three-term recurrence: if `r` and `r'` are monic of degrees `i` and
`i + 1` with nonzero norms, `r` is orthogonal to the polynomials of degree less than `i` and `r'`
to those of degree less than `i + 1`, then `(X - α) r' - β r` with `α = ⟨X r', r'⟩/⟨r', r'⟩` and
`β = ⟨r', r'⟩/⟨r, r⟩` is orthogonal to the polynomials of degree less than `i + 2`. -/
private theorem spectralPairing_threeTerm_of_degree_lt {r r' : ℝ[X]} {i : ℕ} (hm : r.Monic)
    (hm' : r'.Monic) (hd : r.natDegree = i) (hd' : r'.natDegree = i + 1)
    (hN : G.spectralPairing r r ≠ 0) (hN' : G.spectralPairing r' r' ≠ 0)
    (h₀ : ∀ p : ℝ[X], p.degree < i → G.spectralPairing r p = 0)
    (h₁ : ∀ p : ℝ[X], p.degree < (i + 1 : ℕ) → G.spectralPairing r' p = 0) {q : ℝ[X]}
    (hq : q.degree < (i + 2 : ℕ)) :
    G.spectralPairing ((X - C (G.spectralPairing (X * r') r' / G.spectralPairing r' r')) * r' -
      C (G.spectralPairing r' r' / G.spectralPairing r r) * r) q = 0 := by
  set a := G.spectralPairing (X * r') r' / G.spectralPairing r' r' with ha
  set b := G.spectralPairing r' r' / G.spectralPairing r r with hb
  have hci : r.coeff i = 1 := (congrArg r.coeff hd.symm).trans hm.coeff_natDegree
  have hle (d : ℕ) (p : ℝ[X]) (hp : p.degree < (d + 1 : ℕ)) : p.natDegree ≤ d :=
    natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ (by exact_mod_cast hp))
  have hrr' : G.spectralPairing r' r = 0 :=
    h₁ r ((natDegree_lt_iff_degree_lt hm.ne_zero).1 (by omega))
  -- the recurrence, paired with `p`, using `⟨X r', p⟩ = ⟨r', X p⟩`
  have hexp (p : ℝ[X]) : G.spectralPairing ((X - C a) * r' - C b * r) p =
      G.spectralPairing r' (X * p) - a * G.spectralPairing r' p - b * G.spectralPairing r p := by
    rw [spectralPairing_sub_left, sub_mul, spectralPairing_sub_left, spectralPairing_C_mul_left,
      spectralPairing_C_mul_left, spectralPairing_mul_left_eq_mul_right]
  -- the combination is orthogonal to the polynomials of degree less than `i`,
  have h1 (p : ℝ[X]) (hp : p.degree < i) :
      G.spectralPairing ((X - C a) * r' - C b * r) p = 0 := by
    have hXp : (X * p).degree < ((i + 1 : ℕ) : WithBot ℕ) := by
      rw [mul_comm, degree_mul_X]
      exact_mod_cast WithBot.add_lt_add_right WithBot.one_ne_bot hp
    simp [hexp, h₀ p hp, h₁ p (hp.trans (by exact_mod_cast i.lt_succ_self)), h₁ _ hXp]
  -- to `r`, since `⟨r', X r⟩ = ⟨r', r'⟩ = β ⟨r, r⟩`,
  have h2 : G.spectralPairing ((X - C a) * r' - C b * r) r = 0 := by
    rw [hexp, hrr', G.spectralPairing_eq_coeff_mul h₁ hm' hd' (q := X * r)
      (by rw [natDegree_X_mul hm.ne_zero, hd]), coeff_X_mul, hci, hb]
    field_simp
    ring
  -- hence to the polynomials of degree less than `i + 1`,
  have h3 (p : ℝ[X]) (hp : p.degree < (i + 1 : ℕ)) :
      G.spectralPairing ((X - C a) * r' - C b * r) p = 0 := by
    rw [G.spectralPairing_eq_coeff_mul h1 hm hd (hle i p hp), h2, mul_zero]
  -- and to `r'`, by the choice of `α`.
  have h4 : G.spectralPairing ((X - C a) * r' - C b * r) r' = 0 := by
    rw [hexp, G.spectralPairing_comm r r', hrr', G.spectralPairing_comm r' (X * r'), ha]
    field_simp
    ring
  rw [G.spectralPairing_eq_coeff_mul h3 hm' hd' (hle (i + 1) q hq), h4, mul_zero]

/-- **Orthogonality of the monic family.** For `i` at most the number of distinct eigenvalues,
`r_i` is orthogonal to every polynomial of degree less than `i`. -/
theorem spectralPairing_monicOrthogonalPair_fst_eq_zero_of_degree_lt {i : ℕ}
    (hi : i ≤ #G.adjSpectrum.toFinset) {q : ℝ[X]} (hq : q.degree < i) :
    G.spectralPairing (G.monicOrthogonalPair i).fst q = 0 := by
  induction i using Nat.twoStepInduction generalizing q with
  | zero =>
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hq
    rw [hq, spectralPairing_zero_right]
  | one =>
    have h11 := (G.spectralPairing_self_pos one_ne_zero (by simpa using hi)).ne'
    rw [Nat.cast_one, Nat.WithBot.lt_one_iff_le_zero] at hq
    rw [eq_C_of_degree_le_zero hq, monicOrthogonalPair_one_fst]
    simp only [spectralPairing_sub_left, spectralPairing_C_left, spectralPairing_C_right]
    field_simp
    ring
  | more i h₀ h₁ =>
    rw [monicOrthogonalPair_add_two_fst]
    exact G.spectralPairing_threeTerm_of_degree_lt (G.monic_monicOrthogonalPair_fst i)
      (G.monic_monicOrthogonalPair_fst (i + 1)) (G.natDegree_monicOrthogonalPair_fst i)
      (G.natDegree_monicOrthogonalPair_fst (i + 1))
      (G.spectralPairing_monicOrthogonalPair_fst_self_pos (i := i) (by omega)).ne'
      (G.spectralPairing_monicOrthogonalPair_fst_self_pos (i := i + 1) (by omega)).ne'
      (fun p hp ↦ h₀ (by omega) hp) (fun p hp ↦ h₁ (by omega) hp) hq

/-- For `i` at most the number of distinct eigenvalues and `q` of degree at most `i`, the
pairing `⟨r_i, q⟩` is the coefficient of `X ^ i` in `q` times `⟨r_i, r_i⟩`. -/
theorem spectralPairing_monicOrthogonalPair_fst_of_natDegree_le {i : ℕ}
    (hi : i ≤ #G.adjSpectrum.toFinset) {q : ℝ[X]} (hq : q.natDegree ≤ i) :
    G.spectralPairing (G.monicOrthogonalPair i).fst q =
      q.coeff i * G.spectralPairing (G.monicOrthogonalPair i).fst (G.monicOrthogonalPair i).fst :=
  G.spectralPairing_eq_coeff_mul
    (fun _ h ↦ G.spectralPairing_monicOrthogonalPair_fst_eq_zero_of_degree_lt hi h)
    (G.monic_monicOrthogonalPair_fst i) (G.natDegree_monicOrthogonalPair_fst i) hq

/-- For distinct `i` and `j` at most the number of distinct eigenvalues, `⟨r_i, r_j⟩ = 0`. -/
theorem spectralPairing_monicOrthogonalPair_fst_eq_zero_of_ne {i j : ℕ}
    (hi : i ≤ #G.adjSpectrum.toFinset) (hj : j ≤ #G.adjSpectrum.toFinset) (hij : i ≠ j) :
    G.spectralPairing (G.monicOrthogonalPair i).fst (G.monicOrthogonalPair j).fst = 0 := by
  wlog h : j < i generalizing i j
  · rw [spectralPairing_comm]
    exact this hj hi hij.symm (by omega)
  exact G.spectralPairing_monicOrthogonalPair_fst_eq_zero_of_degree_lt hi
    ((natDegree_lt_iff_degree_lt (G.monic_monicOrthogonalPair_fst j).ne_zero).1 (by simpa using h))

/-- A polynomial `q` of degree `d` less than the number of distinct eigenvalues that is orthogonal
to `r_d` is zero. -/
theorem eq_zero_of_natDegree_lt_of_spectralPairing_monicOrthogonalPair_fst_eq_zero {q : ℝ[X]}
    (hq : q.natDegree < #G.adjSpectrum.toFinset)
    (h : G.spectralPairing (G.monicOrthogonalPair q.natDegree).fst q = 0) : q = 0 := by
  rw [G.spectralPairing_monicOrthogonalPair_fst_of_natDegree_le hq.le le_rfl, mul_eq_zero,
    coeff_natDegree, leadingCoeff_eq_zero] at h
  exact h.resolve_right (G.spectralPairing_monicOrthogonalPair_fst_self_pos hq).ne'

/-! ### The predistance polynomials -/

/-- The **predistance polynomial** `p_i = (r_i(k) / ⟨r_i, r_i⟩) r_i`, the multiple of the monic
orthogonal polynomial `r_i` with `⟨p_i, p_i⟩ = p_i(k)`. -/
noncomputable def predistancePolynomial (k : ℝ) (i : ℕ) : ℝ[X] :=
  let r := (G.monicOrthogonalPair i).1
  C (r.eval k / G.spectralPairing r r) * r

/-- The defining formula of `SimpleGraph.predistancePolynomial`. -/
theorem predistancePolynomial_def (k : ℝ) (i : ℕ) :
    G.predistancePolynomial k i =
      C ((G.monicOrthogonalPair i).fst.eval k /
        G.spectralPairing (G.monicOrthogonalPair i).fst (G.monicOrthogonalPair i).fst) *
        (G.monicOrthogonalPair i).fst := (rfl)

/-- `p_i(k) = r_i(k)² / ⟨r_i, r_i⟩`. -/
theorem eval_predistancePolynomial (k : ℝ) (i : ℕ) :
    (G.predistancePolynomial k i).eval k =
      (G.monicOrthogonalPair i).fst.eval k ^ 2 /
        G.spectralPairing (G.monicOrthogonalPair i).fst (G.monicOrthogonalPair i).fst := by
  rw [predistancePolynomial_def, eval_mul, eval_C]
  ring

/-- `p_0 = 1`. -/
@[simp]
theorem predistancePolynomial_zero [Nonempty V] (k : ℝ) : G.predistancePolynomial k 0 = 1 := by
  simp [predistancePolynomial_def]

/-- The normalisation of the predistance polynomials: `⟨p_i, p_i⟩ = p_i(k)`. -/
theorem spectralPairing_predistancePolynomial_self (k : ℝ) (i : ℕ) :
    G.spectralPairing (G.predistancePolynomial k i) (G.predistancePolynomial k i) =
      (G.predistancePolynomial k i).eval k := by
  rw [eval_predistancePolynomial, predistancePolynomial_def, spectralPairing_C_mul_left,
    spectralPairing_C_mul_right]
  rcases eq_or_ne (G.spectralPairing (G.monicOrthogonalPair i).fst
    (G.monicOrthogonalPair i).fst) 0 with h | h
  · simp [h]
  · field_simp

/-- For distinct `i` and `j` at most the number of distinct eigenvalues, `⟨p_i, p_j⟩ = 0`. -/
theorem spectralPairing_predistancePolynomial_eq_zero_of_ne (k : ℝ) {i j : ℕ}
    (hi : i ≤ #G.adjSpectrum.toFinset) (hj : j ≤ #G.adjSpectrum.toFinset) (hij : i ≠ j) :
    G.spectralPairing (G.predistancePolynomial k i) (G.predistancePolynomial k j) = 0 := by
  rw [predistancePolynomial_def, predistancePolynomial_def, spectralPairing_C_mul_left,
    spectralPairing_C_mul_right, G.spectralPairing_monicOrthogonalPair_fst_eq_zero_of_ne hi hj hij,
    mul_zero, mul_zero]

/-- If every adjacency eigenvalue is at most `k`, then `r_i(k) ≠ 0` for `i` less than the
number of distinct eigenvalues. -/
theorem eval_monicOrthogonalPair_fst_ne_zero {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) : (G.monicOrthogonalPair i).fst.eval k ≠ 0 := by
  intro h0
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.2 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    exact (G.monic_monicOrthogonalPair_fst i).ne_zero hs
  have hdeg : s.natDegree + 1 = i := by
    rw [← G.natDegree_monicOrthogonalPair_fst i, hs, natDegree_mul (X_sub_C_ne_zero k) hs0,
      natDegree_X_sub_C, add_comm]
  -- `⟨(k - X) s, s⟩ = -⟨r_i, s⟩ = 0` and `k - X ≥ 0` on the spectrum, so `s` vanishes at every
  -- eigenvalue other than `k`; these are more than `deg s` points
  have hw : ∀ θ ∈ G.adjSpectrum, 0 ≤ (C k - X).eval θ := fun θ hθ ↦ by simpa using hk θ hθ
  have hzero : G.spectralPairing ((C k - X) * s) s = 0 := by
    have h : (C k - X) * s = -(G.monicOrthogonalPair i).fst := by rw [hs]; ring
    rw [h, spectralPairing_neg_left,
      G.spectralPairing_monicOrthogonalPair_fst_eq_zero_of_degree_lt hi.le
        ((natDegree_lt_iff_degree_lt hs0).1 (by omega)), neg_zero]
  have hvan := (G.spectralPairing_mul_self_eq_zero_iff hw s).1 hzero
  refine hs0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' s (G.adjSpectrum.toFinset.erase k)
    (fun θ hθ ↦ ?_) ?_)
  · obtain ⟨hθk, hθ⟩ := Finset.mem_erase.1 hθ
    refine (hvan θ (Multiset.mem_toFinset.1 hθ)).resolve_left ?_
    simpa [sub_eq_zero] using hθk.symm
  · have := Finset.pred_card_le_card_erase (s := G.adjSpectrum.toFinset) (a := k)
    omega

/-- If every adjacency eigenvalue is at most `k`, then `p_i` has degree `i` for `i` less than
the number of distinct eigenvalues. -/
theorem natDegree_predistancePolynomial {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) : (G.predistancePolynomial k i).natDegree = i := by
  rw [predistancePolynomial_def, natDegree_C_mul (div_ne_zero
    (G.eval_monicOrthogonalPair_fst_ne_zero hk hi)
    (G.spectralPairing_monicOrthogonalPair_fst_self_pos hi).ne'),
    natDegree_monicOrthogonalPair_fst]

/-- If every adjacency eigenvalue is at most `k`, then `0 < p_i(k)` for `i` less than the number
of distinct eigenvalues. -/
theorem eval_predistancePolynomial_pos {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) {i : ℕ}
    (hi : i < #G.adjSpectrum.toFinset) : 0 < (G.predistancePolynomial k i).eval k := by
  rw [eval_predistancePolynomial]
  exact div_pos ((sq_nonneg _).lt_of_ne
    (pow_ne_zero 2 (G.eval_monicOrthogonalPair_fst_ne_zero hk hi)).symm)
    (G.spectralPairing_monicOrthogonalPair_fst_self_pos hi)

/-- **The predistance polynomials.** For a `k`-regular graph with `D + 1` distinct adjacency
eigenvalues and `i, j ≤ D`: `deg p_i = i`, `⟨p_i, p_j⟩ = δ_(ij) p_i(k)` and `p_i(k) > 0`. -/
theorem predistancePolynomial_spec {k : ℕ} (hk : G.IsRegularOfDegree k)
    {i j : ℕ} (hi : i < #G.adjSpectrum.toFinset) (hj : j < #G.adjSpectrum.toFinset) :
    (G.predistancePolynomial k i).natDegree = i ∧
      G.spectralPairing (G.predistancePolynomial k i) (G.predistancePolynomial k j) =
        (if i = j then (G.predistancePolynomial k i).eval (k : ℝ) else 0) ∧
      0 < (G.predistancePolynomial k i).eval (k : ℝ) := by
  have hle : ∀ θ ∈ G.adjSpectrum, θ ≤ k := fun θ hθ ↦ hk.le_of_mem_adjSpectrum hθ
  refine ⟨G.natDegree_predistancePolynomial hle hi, ?_, G.eval_predistancePolynomial_pos hle hi⟩
  split_ifs with hij
  · subst hij
    exact G.spectralPairing_predistancePolynomial_self _ _
  · exact G.spectralPairing_predistancePolynomial_eq_zero_of_ne _ hi.le hj.le hij

/-- `p_i` has degree at most `i`. -/
theorem natDegree_predistancePolynomial_le (k : ℝ) (i : ℕ) :
    (G.predistancePolynomial k i).natDegree ≤ i := by
  rw [predistancePolynomial_def]
  exact (natDegree_C_mul_le _ _).trans (G.natDegree_monicOrthogonalPair_fst i).le

/-- Let `D + 1` be the number of distinct adjacency eigenvalues. If a polynomial `L` of degree at
most `D` satisfies `⟨L, r_i⟩ = r_i(k)` for every `i ≤ D`, then `L = p_0 + ⋯ + p_D`. -/
theorem sum_predistancePolynomial_eq_of_spectralPairing {k : ℝ} {L : ℝ[X]}
    (hdeg : L.natDegree < #G.adjSpectrum.toFinset)
    (hL : ∀ i < #G.adjSpectrum.toFinset,
      G.spectralPairing L (G.monicOrthogonalPair i).fst = (G.monicOrthogonalPair i).fst.eval k) :
    ∑ i ∈ range #G.adjSpectrum.toFinset, G.predistancePolynomial k i = L := by
  set S := G.adjSpectrum.toFinset
  rw [← sub_eq_zero]
  -- `H - L` has degree `< #S` and is orthogonal to `r_d`, `d = deg (H - L)`, since
  -- `⟨r_d, H⟩ = r_d(k) = ⟨r_d, L⟩`
  have hdeg' : (∑ i ∈ range #S, G.predistancePolynomial k i - L).natDegree < #S := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ hdeg)
    refine (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_).trans_lt
      (Nat.sub_lt (by omega) one_pos)
    have := Finset.mem_range.1 hi
    exact (G.natDegree_predistancePolynomial_le k i).trans (by omega)
  refine G.eq_zero_of_natDegree_lt_of_spectralPairing_monicOrthogonalPair_fst_eq_zero hdeg' ?_
  set d := (∑ i ∈ range #S, G.predistancePolynomial k i - L).natDegree
  have hd : d < #S := hdeg'
  have hN := (G.spectralPairing_monicOrthogonalPair_fst_self_pos hd).ne'
  rw [spectralPairing_sub_right, spectralPairing_sum_right, G.spectralPairing_comm _ L, hL d hd,
    Finset.sum_eq_single_of_mem d (Finset.mem_range.2 hd) fun i hi hid ↦ by
      simp [predistancePolynomial_def, spectralPairing_C_mul_right,
        G.spectralPairing_monicOrthogonalPair_fst_eq_zero_of_ne hd.le (Finset.mem_range.1 hi).le
          (Ne.symm hid)]]
  simp [predistancePolynomial_def, spectralPairing_C_mul_right, hN]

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
  -- the polynomial `L` of degree `< #S` with `L(k) = n` that vanishes at the other eigenvalues
  set L := C (Fintype.card V : ℝ) * Lagrange.basis S id (k : ℝ) with hL
  have hLθ (θ : ℝ) (hθ : θ ∈ G.adjSpectrum) (hθk : θ ≠ k) : L.eval θ = 0 := by
    have h := Lagrange.eval_basis_of_ne (v := id) (Ne.symm hθk) (Multiset.mem_toFinset.2 hθ)
    rw [id] at h
    rw [hL, eval_mul, h, mul_zero]
  have hLk : L.eval (k : ℝ) = Fintype.card V := by
    have h := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hkS
    rw [id] at h
    rw [hL, eval_mul, h, eval_C, mul_one]
  -- `⟨L, q⟩ = q(k)` for every `q`, since `k` is a simple eigenvalue, so `L` is the sum of the `p_i`
  have hLq (q : ℝ[X]) : G.spectralPairing L q = q.eval (k : ℝ) := by
    rw [spectralPairing_eq_sum_adjSpectrum, hk.sum_map_adjSpectrum_eq_of_eq_zero hc
      fun θ hθ hθk ↦ by rw [hLθ θ hθ hθk, zero_mul], hLk, mul_div_cancel_left₀ _ hn]
  have hdeg : L.natDegree < #S := by
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hkS]
    have : 0 < #S := Finset.card_pos.2 ⟨_, hkS⟩
    omega
  rw [← map_sum, G.sum_predistancePolynomial_eq_of_spectralPairing hdeg fun i _ ↦ hLq _]
  exact hk.aeval_adjMatrix_eq_of_eval hc hLk hLθ

end SimpleGraph
