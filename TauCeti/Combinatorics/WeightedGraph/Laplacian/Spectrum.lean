/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.WeightedGraph.Laplacian.Kernel

/-!
# The spectrum of the normalized Laplacian

For a weighted graph `W` (a symmetric matrix with nonnegative entries) with degrees `dᵢ`, the
matrix `D + W` has the quadratic form `fᵀ (D + W) f = ½ ∑ᵢ ∑ⱼ Wᵢⱼ (fᵢ + fⱼ)²`, so it is positive
semidefinite. Conjugating by `D^{-1/2}` gives `2 - 𝓛`, up to a diagonal correction at the vertices
of degree `0`, so `2 - 𝓛` is positive semidefinite as well. Hence every eigenvalue of the
normalized Laplacian `𝓛` lies in `[0, 2]`.

When every degree is positive and `W` has no loops, `2 - 𝓛 = D^{-1/2} (D + W) D^{-1/2}`, and
`(D + W) f = 0` exactly when `fᵢ + fⱼ = 0` along every edge of the graph of positive weights. Such a
nonzero `f` exists exactly when some connected component of that graph is bipartite, so `2` is an
eigenvalue of `𝓛` exactly in that case.

## Main results

* `TauCeti.WeightedGraph.dotProduct_diagonal_degree_add_mulVec_self`: the quadratic form of
  `D + W`; `TauCeti.WeightedGraph.posSemidef_diagonal_degree_add`: `D + W` is positive
  semidefinite.
* `TauCeti.WeightedGraph.diagonal_degree_add_mulVec_eq_zero_iff`: without loops, the kernel of
  `D + W` consists of the functions whose values add to zero along every edge.
* `TauCeti.WeightedGraph.two_sub_normalizedLaplacian`: `2 - 𝓛` as a congruence of `D + W`, with a
  diagonal correction at the vertices of degree `0`, and its vector form
  `TauCeti.WeightedGraph.two_smul_sub_normalizedLaplacian_mulVec`;
  `TauCeti.WeightedGraph.posSemidef_two_sub_normalizedLaplacian`: `2 - 𝓛` is positive
  semidefinite.
* `TauCeti.WeightedGraph.mem_Icc_of_hasEigenvalue_normalizedLaplacian`: every eigenvalue of `𝓛`
  lies in `[0, 2]`.
* `TauCeti.WeightedGraph.hasEigenvalue_two_normalizedLaplacian_iff`: with positive degrees and
  without loops, `2` is an eigenvalue of `𝓛` exactly when some connected component of the graph
  of positive weights is bipartite.
* `TauCeti.WeightedGraph.spectrum_normalizedLaplacian`: both statements together.
* `TauCeti.WeightedGraph.card_div_le_iSup_eigenvalues_normalizedLaplacian`: for a symmetric
  matrix without loops and with positive degrees, the largest eigenvalue is at least
  `n / (n - 1)`.

The proofs are adapted from `ASGT/StandIns/KernelsAndSpectralMethods.lean`
(`spectrum_normalizedLaplacian` and its helpers `dotProduct_mulVec_degree_add`,
`posSemidef_degree_add`, `degree_add_mulVec_eq_zero_iff` and `sub_normalizedLaplacian_eq`) of the
project `lean-ASGT` (https://github.com/bjbraams/lean-ASGT).

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, Lemma 1.7(ii), (v), pp. 6–7.
* A. Grigor'yan, *Introduction to Analysis on Graphs*, University Lecture Series 71, American
  Mathematical Society, 2018, Theorem 2.7, p. 32.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}

/-- For a symmetric weight matrix, the quadratic form of `D + W` is half the weighted sum of the
squared sums, `fᵀ (D + W) f = ½ ∑ᵢ ∑ⱼ Wᵢⱼ (fᵢ + fⱼ)²`. -/
theorem dotProduct_diagonal_degree_add_mulVec_self (hW : W.IsSymm) (f : V → ℝ) :
    f ⬝ᵥ ((diagonal (degree W) + W) *ᵥ f) = (∑ i, ∑ j, W i j * (f i + f j) ^ 2) / 2 := by
  have hD : f ⬝ᵥ (diagonal (degree W) *ᵥ f) = ∑ i, ∑ j, W i j * f i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, degree_def, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hA : f ⬝ᵥ (W *ᵥ f) = ∑ i, ∑ j, W i j * (f i * f j) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  -- Exchanging the two summation variables turns `Wᵢⱼ fⱼ²` into `Wᵢⱼ fᵢ²`.
  have hswap : ∑ i, ∑ j, W i j * f j ^ 2 = ∑ i, ∑ j, W i j * f i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hW.apply i j]
  have hsplit : ∑ i, ∑ j, W i j * (f i + f j) ^ 2 = ∑ i, ∑ j, W i j * f i ^ 2 +
      ∑ i, ∑ j, W i j * f j ^ 2 + 2 * ∑ i, ∑ j, W i j * (f i * f j) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [add_mulVec, dotProduct_add, hD, hA, hsplit, hswap]
  ring

/-- For symmetric weights, `∑ᵢⱼ Wᵢⱼ (gᵢ + gⱼ)² = 4 ∑ᵢ dᵢ gᵢ² - 2 gᵀ L g`: the quadratic forms of
`D + W` and of the Laplacian `D - W` add up to twice that of `D`. -/
theorem sum_sum_mul_add_sq (hW : W.IsSymm) (g : V → ℝ) :
    ∑ i, ∑ j, W i j * (g i + g j) ^ 2 =
      4 * ∑ i, degree W i * g i ^ 2 - 2 * (g ⬝ᵥ (laplacian W *ᵥ g)) := by
  have hD : g ⬝ᵥ (diagonal (degree W) *ᵥ g) = ∑ i, degree W i * g i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ ↦ by ring
  have h := dotProduct_diagonal_degree_add_mulVec_self hW g
  rw [add_mulVec, dotProduct_add, hD] at h
  rw [laplacian_def, sub_mulVec, dotProduct_sub, hD]
  linarith

/-- For a weighted graph, the matrix `D + W` is positive semidefinite. -/
theorem posSemidef_diagonal_degree_add (hW : IsWeightedGraph W) :
    (diagonal (degree W) + W).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun f ↦ ?_
  · exact isHermitian_iff_isSymm.2 ((isSymm_diagonal _).add hW.symm)
  rw [star_trivial, dotProduct_diagonal_degree_add_mulVec_self hW.symm]
  exact div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (hW.nonneg i j) (sq_nonneg _)) zero_le_two

/-- For a weighted graph without loops, `(D + W) f = 0` exactly when `fᵢ + fⱼ = 0` along every
edge of the graph of positive weights. -/
theorem diagonal_degree_add_mulVec_eq_zero_iff (hW : IsWeightedGraph W) (hloop : ∀ i, W i i = 0)
    (f : V → ℝ) :
    (diagonal (degree W) + W) *ᵥ f = 0 ↔
      ∀ ⦃i j⦄, (positiveGraph W).Adj i j → f i + f j = 0 := by
  rw [← (posSemidef_diagonal_degree_add hW).dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_diagonal_degree_add_mulVec_self hW.symm, div_eq_zero_iff, or_iff_left two_ne_zero]
  have hnonneg (i j : V) : 0 ≤ W i j * (f i + f j) ^ 2 :=
    mul_nonneg (hW.nonneg i j) (sq_nonneg _)
  -- The double sum of nonnegative terms vanishes iff every term does.
  rw [sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hnonneg i j]
  simp only [sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg _ j, mem_univ, forall_const,
    mul_eq_zero, pow_eq_zero_iff two_ne_zero, positiveGraph_adj_of_isSymm hW.symm]
  refine ⟨fun h i j hij ↦ (h i j).resolve_left hij.2.ne', fun h i j ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · exact Or.inl (hloop i)
  rcases (hW.nonneg i j).eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  · exact Or.inr (h ⟨hij, h0⟩)

/-- **`2 - 𝓛` as a congruence of `D + W`.** For every weight matrix,
`2 - 𝓛 = D^{-1/2} (D + W) D^{-1/2} + E`, where `D^{-1/2}` is read with `(√d)⁻¹ = 0` for `d ≤ 0`
and `E` is the diagonal matrix with entry `2` at the vertices of nonpositive degree and `0`
elsewhere. -/
theorem two_sub_normalizedLaplacian (W : Matrix V V ℝ) :
    2 - normalizedLaplacian W =
      diagonal (fun i ↦ (√(degree W i))⁻¹) * (diagonal (degree W) + W) *
          diagonal (fun i ↦ (√(degree W i))⁻¹) +
        diagonal (fun i ↦ if 0 < degree W i then 0 else 2) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, normalizedLaplacian_apply, mul_diagonal,
    diagonal_mul, laplacian_def, diagonal_apply, ofNat_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [ite_true, Nat.cast_ofNat]
    split_ifs with hd
    · have h := Real.mul_self_sqrt hd.le
      have h0 : √(degree W i) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
      field_simp
      linear_combination 2 * h
    · simp [Real.sqrt_eq_zero'.2 (not_lt.1 hd)]
  · simp [hij]

/-- **`2 - 𝓛` applied to a vector.** For every weight matrix and `g : V → ℝ`,
`2 g - 𝓛 g = D^{-1/2} (D + W) D^{-1/2} g + E g`, with `D^{-1/2}` and `E` as in
`two_sub_normalizedLaplacian`. -/
theorem two_smul_sub_normalizedLaplacian_mulVec (W : Matrix V V ℝ) (g : V → ℝ) :
    (2 : ℝ) • g - normalizedLaplacian W *ᵥ g =
      diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ ((diagonal (degree W) + W) *ᵥ
          (diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ g)) +
        diagonal (fun i ↦ if 0 < degree W i then 0 else 2) *ᵥ g := by
  rw [← ofNat_mulVec, ← sub_mulVec, two_sub_normalizedLaplacian, add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]

/-- For a weighted graph, `2 - 𝓛` is positive semidefinite. -/
theorem posSemidef_two_sub_normalizedLaplacian (hW : IsWeightedGraph W) :
    (2 - normalizedLaplacian W).PosSemidef := by
  rw [two_sub_normalizedLaplacian]
  refine .add ?_ (posSemidef_diagonal_iff.2 fun i ↦ ?_)
  · simpa using (posSemidef_diagonal_degree_add hW).conjTranspose_mul_mul_same
      (diagonal fun i ↦ (√(degree W i))⁻¹)
  · split_ifs <;> norm_num

/-- **The spectrum of the normalized Laplacian lies in `[0, 2]`.** For a weighted graph, every
eigenvalue of the normalized Laplacian `𝓛` lies in `[0, 2]`; vertices of degree `0` are
allowed. -/
theorem mem_Icc_of_hasEigenvalue_normalizedLaplacian (hW : IsWeightedGraph W) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) μ) :
    μ ∈ Set.Icc 0 2 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, toLin'_apply', spectrum_mulVecLin] at hμ
  have h2 : 2 - μ ∈ spectrum ℝ (2 - normalizedLaplacian W) := by
    rw [← map_ofNat (algebraMap ℝ (Matrix V V ℝ)) 2, ← spectrum.singleton_sub_eq]
    exact Set.sub_mem_sub rfl hμ
  have hN := posSemidef_iff_isHermitian_and_spectrum_nonneg.1 (posSemidef_normalizedLaplacian hW)
  have h2N := posSemidef_iff_isHermitian_and_spectrum_nonneg.1
    (posSemidef_two_sub_normalizedLaplacian hW)
  exact ⟨hN.2 hμ, sub_nonneg.1 (h2N.2 h2)⟩

/-- **The eigenvalue `2` of the normalized Laplacian.** For a weighted graph with positive degrees
and without loops, `2` is an eigenvalue of the normalized Laplacian `𝓛` exactly when some
connected component of the graph of positive weights is bipartite. -/
theorem hasEigenvalue_two_normalizedLaplacian_iff (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) (hloop : ∀ i, W i i = 0) :
    Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) 2 ↔
      ∃ c : (positiveGraph W).ConnectedComponent,
        ((positiveGraph W).induce c.supp).IsBipartite := by
  set s : V → ℝ := fun i ↦ (√(degree W i))⁻¹
  have hs (i : V) : s i ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (hdeg i)).ne'
  have hS {v : V → ℝ} : diagonal s *ᵥ v = 0 ↔ v = 0 := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
    simpa [mulVec_diagonal, hs i] using congrFun h i
  -- An eigenvector `g` for `2` corresponds to the null vector `D^{-1/2} g` of `D + W`.
  have key (g : V → ℝ) : normalizedLaplacian W *ᵥ g = (2 : ℝ) • g ↔
      (diagonal (degree W) + W) *ᵥ (diagonal s *ᵥ g) = 0 := by
    have h2 : (2 : ℝ) • g - normalizedLaplacian W *ᵥ g =
        diagonal s *ᵥ ((diagonal (degree W) + W) *ᵥ (diagonal s *ᵥ g)) := by
      rw [two_smul_sub_normalizedLaplacian_mulVec]
      simp only [hdeg, ite_true, diagonal_zero, zero_mulVec, add_zero, s]
    rw [eq_comm, ← sub_eq_zero, h2, hS]
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
    ← (positiveGraph W).exists_ne_zero_forall_adj_add_eq_zero_iff (R := ℝ)]
  simp only [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply, key,
    diagonal_degree_add_mulVec_eq_zero_iff hW hloop]
  constructor
  · rintro ⟨g, hg, hg0⟩
    exact ⟨diagonal s *ᵥ g, fun h ↦ hg0 (hS.1 h), hg⟩
  · rintro ⟨u, hu0, hu⟩
    refine ⟨diagonal s⁻¹ *ᵥ u, by simpa [mulVec_diagonal, hs] using hu,
      fun h ↦ hu0 (funext fun i ↦ ?_)⟩
    simpa [mulVec_diagonal, hs] using congrFun h i

/-- **The spectrum of the normalized Laplacian.** For a weighted graph with positive degrees,
every eigenvalue of the normalized Laplacian `𝓛` lies in `[0, 2]`; if moreover `W` has no
loops, `2` is an eigenvalue exactly when some connected component of the graph of positive
weights is bipartite. The first statement holds without positive degrees
(`mem_Icc_of_hasEigenvalue_normalizedLaplacian`). -/
theorem spectrum_normalizedLaplacian (hW : IsWeightedGraph W) (hdeg : ∀ i, 0 < degree W i) :
    (∀ μ, Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) μ →
      0 ≤ μ ∧ μ ≤ 2) ∧
    ((∀ i, W i i = 0) →
      (Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) 2 ↔
        ∃ c : (positiveGraph W).ConnectedComponent,
          ((positiveGraph W).induce c.supp).IsBipartite)) :=
  ⟨fun _ hμ ↦ mem_Icc_of_hasEigenvalue_normalizedLaplacian hW hμ,
    hasEigenvalue_two_normalizedLaplacian_iff hW hdeg⟩

/-- **The largest eigenvalue of the normalized Laplacian.** For a symmetric real matrix `W`
without loops and with positive degrees on `n` vertices, the largest eigenvalue of `𝓛` is at
least `n / (n - 1)` (Chung, Lemma 1.7(ii)); the weights need not be nonnegative. The hypotheses
exclude `n = 1`, and for `n = 0` both sides are `0`. -/
theorem card_div_le_iSup_eigenvalues_normalizedLaplacian {W : Matrix V V ℝ}
    (hW : W.IsSymm) (hdeg : ∀ i, 0 < degree W i) (hloop : ∀ i, W i i = 0) :
    (Fintype.card V : ℝ) / (Fintype.card V - 1) ≤
      ⨆ i, (isHermitian_normalizedLaplacian hW).eigenvalues i := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v⟩⟩
  · simp
  have hV : 2 ≤ Fintype.card V := by
    by_contra hlt
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hv := hdeg v
    rw [degree_def, Fintype.sum_subsingleton _ v, hloop] at hv
    exact lt_irrefl _ hv
  set hA := isHermitian_normalizedLaplacian hW
  set c := ⨆ i, hA.eigenvalues i
  -- `𝓛` kills the vector `(√dᵢ)ᵢ`, so `0` is an eigenvalue.
  obtain ⟨j, hj⟩ : ∃ j, hA.eigenvalues j = 0 := by
    have hdet := exists_mulVec_eq_zero_iff.1
      ⟨_, fun h0 ↦ (Real.sqrt_pos.2 (hdeg v)).ne' (congrFun h0 v),
        normalizedLaplacian_mulVec_sqrt_degree hdeg⟩
    rw [hA.det_eq_prod_eigenvalues] at hdet
    simpa [prod_eq_zero_iff] using hdet
  have hn : (0 : ℝ) < Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  have hsum : ∑ i, hA.eigenvalues i = Fintype.card V := by
    simpa [trace_normalizedLaplacian_eq_card hdeg hloop] using hA.trace_eq_sum_eigenvalues.symm
  rw [div_le_iff₀ hn]
  calc (Fintype.card V : ℝ) = ∑ i, hA.eigenvalues i := hsum.symm
    _ ≤ ∑ i, (c - if i = j then c else 0) := sum_le_sum fun i _ ↦ by
      by_cases hi : i = j
      · simp [hi, hj]
      · simpa [hi] using le_ciSup (Set.finite_range hA.eigenvalues).bddAbove i
    _ = c * (Fintype.card V - 1) := by
      simp [sum_sub_distrib, sub_mul, mul_comm]

end TauCeti.WeightedGraph
