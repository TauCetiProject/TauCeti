/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Kernel
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The spectral gap of a weighted graph and the normalized cut

For a weighted graph `W` (a symmetric matrix with nonnegative entries) with degrees `dᵢ`, the
spectral gap `TauCeti.WeightedGraph.fiedlerValue W` is the infimum of the Rayleigh quotient
`gᵀ L g / ∑ᵢ dᵢ gᵢ²` of the Laplacian `L = D - W` over the nonzero `g` with `∑ᵢ dᵢ gᵢ = 0`. When
every degree is positive, the substitution `u = D^{1/2} g` turns this quotient into the Rayleigh
quotient `uᵀ 𝓛 u / uᵀu` of the normalized Laplacian `𝓛 = D^{-1/2} L D^{-1/2}`, and the constraint
into `u ⊥ √d`, where `√d` lies in the kernel of `𝓛`. So the spectral gap is the second smallest
eigenvalue of `𝓛`.

For a set `S` of vertices, `TauCeti.WeightedGraph.graphVolume W S = ∑_{i ∈ S} dᵢ` is its volume,
`TauCeti.WeightedGraph.cutWeight W S = ∑_{i ∈ S} ∑_{j ∉ S} Wᵢⱼ` the weight of the edges leaving it,
and `TauCeti.WeightedGraph.normalizedCut W S = cut(S) (1 / vol S + 1 / vol Sᶜ)` its normalized cut.
The two-valued function `1 / vol S` on `S` and `-1 / vol Sᶜ` off `S` is admissible, with Rayleigh
quotient the normalized cut, so the spectral gap is at most every normalized cut: this is the
spectral relaxation of the normalized cut problem.

## Main definitions

* `TauCeti.WeightedGraph.fiedlerValue W`: the spectral gap of `W`.
* `TauCeti.WeightedGraph.graphVolume W S`, `TauCeti.WeightedGraph.cutWeight W S` and
  `TauCeti.WeightedGraph.normalizedCut W S`: the volume, cut weight and normalized cut of `S`.

## Main results

* `TauCeti.WeightedGraph.cutWeight_eq_dotProduct_laplacian_mulVec`: the cut weight of `S` is the
  Laplacian quadratic form of the indicator of `S`.
* `TauCeti.WeightedGraph.fiedlerValue_eq_eigenvalues₀`: with positive degrees and at least two
  vertices, the spectral gap is the second smallest eigenvalue of `𝓛`.
* `TauCeti.WeightedGraph.fiedlerValue_le_normalizedCut`: the spectral gap of a weighted graph is
  at most the normalized cut of every nonempty proper set of vertices.
* `TauCeti.WeightedGraph.hasEigenvalue_fiedlerValue`,
  `TauCeti.WeightedGraph.eq_zero_of_hasEigenvalue_of_lt_fiedlerValue`,
  `TauCeti.WeightedGraph.fiedlerValue_pos_iff` and `TauCeti.WeightedGraph.fiedlerValue_le_card_div`:
  with positive degrees on `n` vertices, every eigenvalue of `𝓛` below the spectral gap is `0`
  and the spectral gap is at most `n / (n - 1)`; for `n ≥ 2` it is moreover an eigenvalue of
  `𝓛`, positive exactly when the graph of positive weights is connected.
* `TauCeti.WeightedGraph.fiedlerValue_spec`: these five statements together.
* `TauCeti.WeightedGraph.trace_normalizedLaplacian_eq_card`,
  `TauCeti.WeightedGraph.card_div_le_iSup_eigenvalues_normalizedLaplacian`: without loops and
  with positive degrees, `tr 𝓛 = n` and the largest eigenvalue of `𝓛` is at least `n / (n - 1)`.
* `TauCeti.WeightedGraph.fiedlerValue_le_one`: two distinct vertices joined by no edge bound the
  spectral gap by `1`.

Connectivity enters through
`TauCeti.WeightedGraph.rank_normalizedLaplacian_add_card_connectedComponent`: the rank of `𝓛` and
the number of connected components add up to `n`. The bound `n / (n - 1)`
comes from the trace, `tr 𝓛 = ∑ᵢ (1 - Wᵢᵢ / dᵢ) ≤ n`
(`TauCeti.WeightedGraph.trace_normalizedLaplacian_le`), since the `n - 1` eigenvalues other than
the smallest, `0`, are at least the spectral gap.

The definitions and the statement of `TauCeti.WeightedGraph.fiedlerValue_spec` follow
B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/StandIns/KernelsAndSpectralMethods.lean`; the proofs are rewritten for the Tau Ceti API,
with AI assistance (Claude).

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, (1.2), Lemma 1.7 and Lemma 2.1.
* U. von Luxburg, *A tutorial on spectral clustering*, Statistics and Computing 17 (2007),
  395–416, §5.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V]

/-! ### Volume, cut weight and normalized cut -/

/-- The volume `vol S = ∑_{i ∈ S} dᵢ` of a set of vertices. -/
def graphVolume (W : Matrix V V ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, degree W i

/-- The defining formula of the volume. -/
theorem graphVolume_def (W : Matrix V V ℝ) (S : Finset V) :
    graphVolume W S = ∑ i ∈ S, degree W i := (rfl)

/-- The empty set has volume `0`. -/
@[simp] theorem graphVolume_empty (W : Matrix V V ℝ) : graphVolume W ∅ = 0 := by
  simp [graphVolume_def]

/-- The volume of all vertices is the sum of their degrees. -/
@[simp] theorem graphVolume_univ (W : Matrix V V ℝ) :
    graphVolume W univ = ∑ i, degree W i := by
  simp [graphVolume_def]

variable [DecidableEq V]

/-- The volumes of a set and its complement sum to the total degree. -/
theorem graphVolume_add_graphVolume_compl (W : Matrix V V ℝ) (S : Finset V) :
    graphVolume W S + graphVolume W Sᶜ = ∑ i, degree W i := by
  rw [graphVolume_def, graphVolume_def, sum_add_sum_compl]

omit [DecidableEq V] in
/-- Nonnegative weights give nonnegative volume. -/
theorem graphVolume_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    0 ≤ graphVolume W S :=
  sum_nonneg fun i _ ↦ degree_nonneg (hW i)

/-- The weight `cut(S) = ∑_{i ∈ S} ∑_{j ∉ S} Wᵢⱼ` of the cut between `S` and its complement. -/
def cutWeight (W : Matrix V V ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j

/-- The defining formula of the cut weight. -/
theorem cutWeight_def (W : Matrix V V ℝ) (S : Finset V) :
    cutWeight W S = ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j := (rfl)

/-- The empty set cuts no edge. -/
@[simp] theorem cutWeight_empty (W : Matrix V V ℝ) : cutWeight W ∅ = 0 := by
  simp [cutWeight_def]

/-- The set of all vertices cuts no edge. -/
@[simp] theorem cutWeight_univ (W : Matrix V V ℝ) : cutWeight W univ = 0 := by
  simp [cutWeight_def]

/-- For symmetric weights, a set and its complement have the same cut weight. -/
theorem cutWeight_compl {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    cutWeight W Sᶜ = cutWeight W S := by
  rw [cutWeight_def, cutWeight_def, compl_compl]
  exact sum_comm.trans (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hW.apply i j)

/-- The cut weight of `S` is the Laplacian quadratic form of the indicator of `S`. -/
theorem cutWeight_eq_dotProduct_laplacian_mulVec (W : Matrix V V ℝ) (S : Finset V) :
    cutWeight W S = (fun i ↦ if i ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ if i ∈ S then (1 : ℝ) else 0) := by
  have h (i : V) : (if i ∈ S then (1 : ℝ) else 0) *
      (laplacian W *ᵥ fun i ↦ if i ∈ S then (1 : ℝ) else 0) i =
      if i ∈ S then ∑ j, if j ∈ Sᶜ then W i j else 0 else 0 := by
    split_ifs with hi
    · rw [one_mul, laplacian_mulVec_apply]
      exact sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hi, hj]
    · rw [zero_mul]
  simp only [cutWeight_def, dotProduct, h, sum_ite_mem, univ_inter]

/-- For nonnegative weights the cut weight is nonnegative. -/
theorem cutWeight_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    0 ≤ cutWeight W S :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hW i j

/-- For nonnegative weights the cut weight of a set is at most its volume. -/
theorem cutWeight_le_graphVolume {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    cutWeight W S ≤ graphVolume W S :=
  sum_le_sum fun i _ ↦ (degree_def W i).symm ▸ sum_le_univ_sum_of_nonneg fun j ↦ hW i j

/-- The normalized cut `cut(S) (1 / vol S + 1 / vol Sᶜ)` of a set of vertices. -/
noncomputable def normalizedCut (W : Matrix V V ℝ) (S : Finset V) : ℝ :=
  cutWeight W S * ((graphVolume W S)⁻¹ + (graphVolume W Sᶜ)⁻¹)

/-- The defining formula of the normalized cut. -/
theorem normalizedCut_def (W : Matrix V V ℝ) (S : Finset V) :
    normalizedCut W S = cutWeight W S * ((graphVolume W S)⁻¹ + (graphVolume W Sᶜ)⁻¹) := (rfl)

/-- The normalized cut of the empty set is `0`. -/
@[simp] theorem normalizedCut_empty (W : Matrix V V ℝ) : normalizedCut W ∅ = 0 := by
  simp [normalizedCut_def]

/-- The normalized cut of the set of all vertices is `0`. -/
@[simp] theorem normalizedCut_univ (W : Matrix V V ℝ) : normalizedCut W univ = 0 := by
  simp [normalizedCut_def]

/-- For symmetric weights, a set and its complement have the same normalized cut. -/
theorem normalizedCut_compl {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    normalizedCut W Sᶜ = normalizedCut W S := by
  rw [normalizedCut_def, normalizedCut_def, cutWeight_compl hW, compl_compl, add_comm]

/-- The normalized cut is nonnegative for nonnegative weights. -/
theorem normalizedCut_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    0 ≤ normalizedCut W S :=
  mul_nonneg (cutWeight_nonneg hW S)
    (add_nonneg (inv_nonneg.2 (graphVolume_nonneg hW S))
      (inv_nonneg.2 (graphVolume_nonneg hW Sᶜ)))

/-! ### The spectral gap -/

/-- The spectral gap of a weighted graph: the infimum of the Rayleigh quotient
`gᵀ L g / ∑ᵢ dᵢ gᵢ²` over the nonzero `g` with `∑ᵢ dᵢ gᵢ = 0`. For a weighted graph the quotient
is nonnegative, so the infimum is bounded below; an empty index set gives the value `0`. -/
noncomputable def fiedlerValue (W : Matrix V V ℝ) : ℝ :=
  ⨅ g : {g : V → ℝ // g ≠ 0 ∧ ∑ i, degree W i * g i = 0},
    (g.val ⬝ᵥ (laplacian W *ᵥ g.val)) / ∑ i, degree W i * g.val i ^ 2

/-- The defining formula of the spectral gap. -/
theorem fiedlerValue_def (W : Matrix V V ℝ) :
    fiedlerValue W = ⨅ g : {g : V → ℝ // g ≠ 0 ∧ ∑ i, degree W i * g i = 0},
      (g.val ⬝ᵥ (laplacian W *ᵥ g.val)) / ∑ i, degree W i * g.val i ^ 2 := (rfl)

/-- The spectral gap of the zero matrix is `0`. -/
@[simp] theorem fiedlerValue_zero : fiedlerValue (0 : Matrix V V ℝ) = 0 := by
  simp [fiedlerValue_def]

/-- For a weighted graph, every Rayleigh quotient in the definition of the spectral gap is
nonnegative. -/
private theorem rayleigh_nonneg {W : Matrix V V ℝ} (hW : IsWeightedGraph W) (g : V → ℝ) :
    0 ≤ (g ⬝ᵥ (laplacian W *ᵥ g)) / ∑ i, degree W i * g i ^ 2 :=
  div_nonneg (by simpa using (posSemidef_laplacian hW).dotProduct_mulVec_nonneg g)
    (sum_nonneg fun i _ ↦ mul_nonneg (degree_nonneg (hW.nonneg i)) (sq_nonneg _))

/-- The spectral gap of a weighted graph is nonnegative. -/
theorem fiedlerValue_nonneg {W : Matrix V V ℝ} (hW : IsWeightedGraph W) : 0 ≤ fiedlerValue W :=
  Real.iInf_nonneg fun g ↦ rayleigh_nonneg hW g.val

/-- An admissible function bounds the spectral gap of a weighted graph by its Rayleigh
quotient. -/
theorem fiedlerValue_le {W : Matrix V V ℝ} (hW : IsWeightedGraph W) {g : V → ℝ} (hg : g ≠ 0)
    (hgd : ∑ i, degree W i * g i = 0) :
    fiedlerValue W ≤ (g ⬝ᵥ (laplacian W *ᵥ g)) / ∑ i, degree W i * g i ^ 2 := by
  rw [fiedlerValue_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.2
    fun g : {g : V → ℝ // g ≠ 0 ∧ ∑ i, degree W i * g i = 0} ↦ rayleigh_nonneg hW g.val⟩
    ⟨g, hg, hgd⟩

/-- A common lower bound for all admissible Rayleigh quotients bounds the spectral gap below,
provided at least one admissible function exists. -/
theorem le_fiedlerValue {W : Matrix V V ℝ} {c : ℝ} {g : V → ℝ} (hg : g ≠ 0)
    (hgd : ∑ i, degree W i * g i = 0)
    (h : ∀ g : V → ℝ, g ≠ 0 → ∑ i, degree W i * g i = 0 →
      c ≤ (g ⬝ᵥ (laplacian W *ᵥ g)) / ∑ i, degree W i * g i ^ 2) :
    c ≤ fiedlerValue W := by
  have : Nonempty {g : V → ℝ // g ≠ 0 ∧ ∑ i, degree W i * g i = 0} := ⟨⟨g, hg, hgd⟩⟩
  rw [fiedlerValue_def]
  exact le_ciInf fun g ↦ h g.val g.property.1 g.property.2

/-- The spectral relaxation of the normalized cut for a set `S` such that `S` and its complement
have positive volume. The test function is `1 / vol S` on `S` and `-1 / vol Sᶜ` off `S`. -/
private theorem fiedlerValue_le_normalizedCut_of_pos {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    {S : Finset V}
    (hS : 0 < graphVolume W S) (hSc : 0 < graphVolume W Sᶜ) :
    fiedlerValue W ≤ normalizedCut W S := by
  set a := (graphVolume W S)⁻¹
  set b := (graphVolume W Sᶜ)⁻¹
  have ha : a * graphVolume W S = 1 := inv_mul_cancel₀ hS.ne'
  have hb : b * graphVolume W Sᶜ = 1 := inv_mul_cancel₀ hSc.ne'
  have hab : 0 < a + b := add_pos (inv_pos.2 hS) (inv_pos.2 hSc)
  set f : V → ℝ := fun i ↦ if i ∈ S then 1 else 0
  set g : V → ℝ := fun i ↦ (a + b) * f i - b
  -- The degree-weighted sums of `f` and of the constant `1`.
  have hfS : ∑ i, degree W i * f i = graphVolume W S := by
    simp only [f, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, graphVolume_def]
  have h1 := (graphVolume_add_graphVolume_compl W S).symm
  have hlin (c e : ℝ) : ∑ i, degree W i * (c * f i + e) =
      c * graphVolume W S + e * (graphVolume W S + graphVolume W Sᶜ) := by
    rw [← h1, ← hfS, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hsum : ∑ i, degree W i * g i = 0 := by
    simp only [g, sub_eq_add_neg, hlin]
    linear_combination ha - hb
  have hsq : ∑ i, degree W i * g i ^ 2 = a + b := by
    have h (i : V) : g i ^ 2 = (a ^ 2 - b ^ 2) * f i + b ^ 2 := by
      by_cases hi : i ∈ S <;> simp [g, f, hi]
    simp only [h, hlin]
    linear_combination a * ha + b * hb
  have hnum : g ⬝ᵥ (laplacian W *ᵥ g) = (a + b) ^ 2 * cutWeight W S := by
    rw [cutWeight_eq_dotProduct_laplacian_mulVec, dotProduct_laplacian_mulVec_self hW.symm,
      dotProduct_laplacian_mulVec_self hW.symm, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by simp only [g, f]; ring
  have hg : g ≠ 0 := by
    intro hg0
    have h := hsq
    simp only [hg0, Pi.zero_apply, zero_pow two_ne_zero, mul_zero, sum_const_zero] at h
    linarith
  refine (fiedlerValue_le hW hg hsum).trans_eq ?_
  rw [hnum, hsq, normalizedCut_def, pow_two, mul_assoc, mul_div_cancel_left₀ _ hab.ne', mul_comm]

/-- A nonempty set of volume `0` cuts no edge, and its indicator shows that the spectral gap is
at most `0`. -/
private theorem fiedlerValue_le_zero_of_graphVolume_eq_zero {W : Matrix V V ℝ}
    (hW : IsWeightedGraph W) {S : Finset V} (hS : S.Nonempty) (h0 : graphVolume W S = 0) :
    cutWeight W S = 0 ∧ fiedlerValue W ≤ 0 := by
  have hcut : cutWeight W S = 0 :=
    le_antisymm (h0 ▸ cutWeight_le_graphVolume hW.nonneg S) (cutWeight_nonneg hW.nonneg S)
  refine ⟨hcut, ?_⟩
  obtain ⟨k, hk⟩ := hS
  have hg : (fun i ↦ if i ∈ S then (1 : ℝ) else 0) ≠ 0 := fun h ↦ by
    simpa [hk] using congrFun h k
  have hgd : ∑ i, degree W i * (if i ∈ S then (1 : ℝ) else 0) = 0 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, ← graphVolume_def, h0]
  refine (fiedlerValue_le hW hg hgd).trans_eq ?_
  rw [← cutWeight_eq_dotProduct_laplacian_mulVec, hcut, zero_div]

/-- **The spectral relaxation of the normalized cut.** The spectral gap of a weighted graph is
at most the normalized cut of every nonempty proper set of vertices. When `S` and its
complement have positive volume, the test function is `1 / vol S` on `S` and `-1 / vol Sᶜ` off
`S`; when one of them has volume `0`, the cut is empty and its indicator is a test function of
Rayleigh quotient `0`. -/
theorem fiedlerValue_le_normalizedCut {W : Matrix V V ℝ} (hW : IsWeightedGraph W) {S : Finset V}
    (hS : S.Nonempty) (hSu : S ≠ univ) : fiedlerValue W ≤ normalizedCut W S := by
  have hSc : Sᶜ.Nonempty := (compl_ne_univ_iff_nonempty Sᶜ).1 (by rwa [compl_compl])
  rcases (graphVolume_nonneg hW.nonneg S).eq_or_lt with h0 | hpos
  · obtain ⟨hcut, hle⟩ := fiedlerValue_le_zero_of_graphVolume_eq_zero hW hS h0.symm
    rwa [normalizedCut_def, hcut, zero_mul]
  rcases (graphVolume_nonneg hW.nonneg Sᶜ).eq_or_lt with h0 | hpos'
  · obtain ⟨hcut, hle⟩ := fiedlerValue_le_zero_of_graphVolume_eq_zero hW hSc h0.symm
    rwa [← normalizedCut_compl hW.symm, normalizedCut_def, hcut, zero_mul]
  exact fiedlerValue_le_normalizedCut_of_pos hW hpos hpos'

/-- With positive degrees, the substitution `u = D^{1/2} g` carries the Laplacian quadratic form
to that of the normalized Laplacian: `uᵀ 𝓛 u = gᵀ L g`. -/
theorem dotProduct_normalizedLaplacian_mulVec_sqrt_mul {W : Matrix V V ℝ}
    (hdeg : ∀ i, 0 < degree W i) (g : V → ℝ) :
    (fun i ↦ √(degree W i) * g i) ⬝ᵥ
      (normalizedLaplacian W *ᵥ fun i ↦ √(degree W i) * g i) =
      g ⬝ᵥ (laplacian W *ᵥ g) := by
  have hs (i : V) : √(degree W i) ≠ 0 := (Real.sqrt_pos.2 (hdeg i)).ne'
  have hD : diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ (fun i ↦ √(degree W i) * g i) = g := by
    ext i
    rw [mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (hs i), one_mul]
  rw [normalizedLaplacian_def, ← mulVec_mulVec, ← mulVec_mulVec, hD, dotProduct_mulVec]
  congr 1
  ext i
  rw [vecMul_diagonal]
  field_simp [hs i]

/-- **The spectral gap is the second smallest eigenvalue of the normalized Laplacian.** For a
weighted graph with positive degrees on at least two vertices, the spectral gap is the
eigenvalue `λ_{n-2}` of `𝓛` in the decreasing enumeration, the second smallest. -/
theorem fiedlerValue_eq_eigenvalues₀ {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) (hV : 2 ≤ Fintype.card V) :
    fiedlerValue W = (posSemidef_normalizedLaplacian hW).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 2, by omega⟩ := by
  have hP := posSemidef_normalizedLaplacian hW
  have hs (i : V) : 0 < √(degree W i) := Real.sqrt_pos.2 (hdeg i)
  have hss (i : V) : √(degree W i) * √(degree W i) = degree W i :=
    Real.mul_self_sqrt (hdeg i).le
  -- `√d` is a nonzero vector in the kernel of `𝓛`.
  have hker : normalizedLaplacian W *ᵥ (fun i ↦ √(degree W i)) = 0 := by
    classical
    exact ((finrank_ker_normalizedLaplacian hW).1 _).2 fun i j _ ↦ by
      rw [div_self (hs i).ne', div_self (hs j).ne']
  have hs0 : (fun i ↦ √(degree W i)) ≠ 0 := fun h ↦ by
    obtain ⟨i⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact (hs i).ne' (congrFun h i)
  have hscale (g : V → ℝ) : (fun i ↦ √(degree W i) * g i) = 0 ↔ g = 0 := by
    simp only [funext_iff, Pi.zero_apply, mul_eq_zero, (hs _).ne', false_or]
  -- The substitution `u = D^{1/2} g` in the denominator and in the constraint.
  have hden (g : V → ℝ) : (fun i ↦ √(degree W i) * g i) ⬝ᵥ (fun i ↦ √(degree W i) * g i) =
      ∑ i, degree W i * g i ^ 2 :=
    sum_congr rfl fun i _ ↦ by rw [← hss]; ring
  have horth (g : V → ℝ) : (fun i ↦ √(degree W i) * g i) ⬝ᵥ (fun i ↦ √(degree W i)) =
      ∑ i, degree W i * g i :=
    sum_congr rfl fun i _ ↦ by rw [← hss]; ring
  obtain ⟨u, hu0, hus, hle⟩ :=
    hP.isHermitian.exists_dotProduct_mulVec_le_eigenvalues₀_mul hV fun i ↦ √(degree W i)
  simp only [star_trivial, RCLike.re_to_real] at hus hle
  have hu : (fun i ↦ √(degree W i) * (u i / √(degree W i))) = u :=
    funext fun i ↦ mul_div_cancel₀ _ (hs i).ne'
  have hg0 : (fun i ↦ u i / √(degree W i)) ≠ 0 := by
    exact (hscale _).not.mp (by rwa [hu])
  have hgd : ∑ i, degree W i * (u i / √(degree W i)) = 0 := by rw [← horth, hu, hus]
  apply le_antisymm
  · refine (fiedlerValue_le hW hg0 hgd).trans ?_
    rw [← dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg, ← hden, hu]
    exact div_le_of_le_mul₀ (by simpa using dotProduct_self_star_nonneg u)
      (hP.eigenvalues₀_nonneg _) hle
  · refine le_fiedlerValue hg0 hgd fun g hg hgd ↦ ?_
    have hgu := mt (hscale g).mp hg
    have hpos : 0 < ∑ i, degree W i * g i ^ 2 := by
      rw [← hden]
      simpa using dotProduct_self_star_pos_iff.2 hgu
    rw [le_div_iff₀ hpos, ← dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg, ← hden]
    simpa only [star_trivial, RCLike.re_to_real] using
      hP.eigenvalues₀_mul_dotProduct_self_le_of_mulVec_eq_zero hV hs0 hker
        (x := fun i ↦ √(degree W i) * g i)
        (by simpa only [star_trivial] using (horth g).trans hgd)

/-- With positive degrees and at least two vertices, the spectral gap is an eigenvalue of the
normalized Laplacian. -/
theorem hasEigenvalue_fiedlerValue {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) (hV : 2 ≤ Fintype.card V) :
    Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) (fiedlerValue W) := by
  rw [fiedlerValue_eq_eigenvalues₀ hW hdeg hV,
    (posSemidef_normalizedLaplacian hW).isHermitian.hasEigenvalue_toLin'_iff]
  exact ⟨_, rfl⟩

/-- On at most one vertex the Laplacian vanishes, so the spectral gap is `0`. -/
theorem fiedlerValue_eq_zero_of_card_lt_two {W : Matrix V V ℝ}
    (hV : Fintype.card V < 2) : fiedlerValue W = 0 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  have hL : laplacian W = 0 := by
    ext i j
    rw [Subsingleton.elim j i, laplacian_apply_self, degree_def, Fintype.sum_subsingleton _ i,
      sub_self, Matrix.zero_apply]
  simp [fiedlerValue_def, hL]

/-- With positive degrees, every eigenvalue of the normalized Laplacian below the spectral gap
is `0`. -/
theorem eq_zero_of_hasEigenvalue_of_lt_fiedlerValue {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) μ)
    (hlt : μ < fiedlerValue W) : μ = 0 := by
  have hP := posSemidef_normalizedLaplacian hW
  obtain ⟨i, rfl⟩ := hP.isHermitian.hasEigenvalue_toLin'_iff.1 hμ
  by_cases hV : 2 ≤ Fintype.card V
  · rw [fiedlerValue_eq_eigenvalues₀ hW hdeg hV] at hlt
    by_cases hi : (i : ℕ) ≤ Fintype.card V - 2
    · exact absurd (hP.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.2 hi)) (not_le.2 hlt)
    · exact eigenvalues₀_normalizedLaplacian_eq_zero hW i (by omega)
  · rw [fiedlerValue_eq_zero_of_card_lt_two (by omega)] at hlt
    exact absurd (hP.eigenvalues₀_nonneg i) (not_le.2 hlt)

/-- With positive degrees and at least two vertices, the spectral gap is positive exactly when
the graph of positive weights is connected. -/
theorem fiedlerValue_pos_iff {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) (hV : 2 ≤ Fintype.card V) :
    0 < fiedlerValue W ↔ (positiveGraph W).Connected := by
  classical
  have hrk := rank_normalizedLaplacian_add_card_connectedComponent hW
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcc : 0 < Fintype.card (positiveGraph W).ConnectedComponent := Fintype.card_pos
  rw [fiedlerValue_eq_eigenvalues₀ hW hdeg hV,
    (posSemidef_normalizedLaplacian hW).eigenvalues₀_pos_iff,
    ← SimpleGraph.card_connectedComponent_eq_one_iff, Nat.card_eq_fintype_card, Fin.val_mk]
  constructor <;> intro h <;> omega

/-- The trace `∑ᵢ (1 - Wᵢᵢ / dᵢ)` of the normalized Laplacian of a weighted graph is at most the
number of vertices; a vertex of degree `0` contributes `0`. -/
theorem trace_normalizedLaplacian_le {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    (normalizedLaplacian W).trace ≤ Fintype.card V := by
  rw [trace]
  refine (sum_le_sum fun i _ ↦ (?_ : diag (normalizedLaplacian W) i ≤ 1)).trans_eq (by simp)
  rcases (degree_nonneg (hW.nonneg i)).eq_or_lt with hd | hd
  · simp [← hd]
  have h2 : (√(degree W i))⁻¹ * (√(degree W i))⁻¹ = (degree W i)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd.le]
  rw [diag_apply, normalizedLaplacian_apply, laplacian_apply_self, mul_right_comm, h2,
    inv_mul_le_iff₀ hd, mul_one]
  linarith [hW.nonneg i i]

/-- With positive degrees on `n` vertices, the spectral gap is at most `n / (n - 1)`: for
`n ≥ 2` the `n - 1` eigenvalues of `𝓛` other than the smallest are at least the spectral gap,
and their sum is the trace, at most `n`; for `n ≤ 1` both sides are `0`. -/
theorem fiedlerValue_le_card_div {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) :
    fiedlerValue W ≤ (Fintype.card V : ℝ) / (Fintype.card V - 1) := by
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · rw [fiedlerValue_eq_zero_of_card_lt_two hV]
    interval_cases Fintype.card V <;> norm_num
  have hP := posSemidef_normalizedLaplacian hW
  set c := hP.isHermitian.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  let l : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have h (i : Fin (Fintype.card V)) :
      c - (if i = l then c else 0) ≤ hP.isHermitian.eigenvalues₀ i := by
    by_cases hi : i = l
    · simp only [hi, ↓reduceIte, sub_self]
      exact hP.eigenvalues₀_nonneg l
    · simp only [hi, ↓reduceIte, sub_zero]
      refine hP.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.2 ?_)
      simp only [l, Fin.ext_iff] at hi
      omega
  have hgap : ((Fintype.card V : ℝ) - 1) * c ≤ (normalizedLaplacian W).trace := by
    rw [← RCLike.re_to_real (x := trace _), ← hP.isHermitian.sum_eigenvalues₀_eq_re_trace]
    refine le_of_eq_of_le ?_ (sum_le_sum fun i _ ↦ h i)
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hn : (0 : ℝ) < Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  rw [fiedlerValue_eq_eigenvalues₀ hW hdeg hV, le_div_iff₀ hn, mul_comm]
  exact hgap.trans (trace_normalizedLaplacian_le hW)

/-- Without loops and with positive degrees, every diagonal entry of the normalized Laplacian is
`1`, so its trace is the number of vertices. -/
theorem trace_normalizedLaplacian_eq_card {W : Matrix V V ℝ} (hdeg : ∀ i, 0 < degree W i)
    (hloop : ∀ i, W i i = 0) : (normalizedLaplacian W).trace = Fintype.card V := by
  rw [trace]
  refine (sum_congr rfl fun i _ ↦ (?_ : diag (normalizedLaplacian W) i = 1)).trans (by simp)
  have h2 : (√(degree W i))⁻¹ * (√(degree W i))⁻¹ = (degree W i)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hdeg i).le]
  rw [diag_apply, normalizedLaplacian_apply, laplacian_apply_self, hloop, sub_zero,
    mul_right_comm, h2, inv_mul_cancel₀ (hdeg i).ne']

/-- **A missing edge bounds the spectral gap by `1`.** If two distinct vertices `s`, `t` of a
weighted graph have `W s t = 0`, then the spectral gap is at most `1`: when both degrees are
positive, the test function `e_s / d_s - e_t / d_t` has Rayleigh quotient at most `1`, and a
vertex of degree `0` gives the bound `0`. -/
theorem fiedlerValue_le_one {W : Matrix V V ℝ} (hW : IsWeightedGraph W) {s t : V} (hst : s ≠ t)
    (h : W s t = 0) : fiedlerValue W ≤ 1 := by
  rcases (degree_nonneg (hW.nonneg s)).eq_or_lt with hs | hs
  · exact (fiedlerValue_le_zero_of_graphVolume_eq_zero hW (singleton_nonempty s)
      (by rw [graphVolume_def, sum_singleton, ← hs])).2.trans zero_le_one
  rcases (degree_nonneg (hW.nonneg t)).eq_or_lt with ht | ht
  · exact (fiedlerValue_le_zero_of_graphVolume_eq_zero hW (singleton_nonempty t)
      (by rw [graphVolume_def, sum_singleton, ← ht])).2.trans zero_le_one
  set a := (degree W s)⁻¹
  set b := (degree W t)⁻¹
  have ha : degree W s * a = 1 := mul_inv_cancel₀ hs.ne'
  have hb : degree W t * b = 1 := mul_inv_cancel₀ ht.ne'
  set g : V → ℝ := Pi.single s a - Pi.single t b
  have hgs : g s = a := by simp [g, hst]
  have hg : g ≠ 0 := fun h0 ↦ (inv_pos.2 hs).ne' (hgs.symm.trans (congrFun h0 s))
  have hgd : ∑ i, degree W i * g i = 0 := by
    simp only [g, Pi.sub_apply, mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, ha, hb, sub_self]
  have hsq : ∑ i, degree W i * g i ^ 2 = a + b := by
    have hgi (i : V) :
        g i ^ 2 = (Pi.single s (a ^ 2) : V → ℝ) i + (Pi.single t (b ^ 2) : V → ℝ) i := by
      by_cases his : i = s
      · simp [g, his, hst]
      · by_cases hit : i = t
        · simp [g, hit, hst.symm]
        · simp [g, his, hit]
    simp only [hgi, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ↓reduceIte]
    linear_combination a * ha + b * hb
  have hnum : g ⬝ᵥ (laplacian W *ᵥ g) =
      a ^ 2 * (degree W s - W s s) + b ^ 2 * (degree W t - W t t) := by
    simp only [g, sub_dotProduct, mulVec_sub, dotProduct_sub, single_dotProduct, mulVec_single,
      Pi.smul_apply, op_smul_eq_mul, col_apply, laplacian_apply_self,
      laplacian_apply_of_ne W hst, laplacian_apply_of_ne W hst.symm, hW.symm.apply s t, h]
    ring
  have hpos : 0 < a + b := add_pos (inv_pos.2 hs) (inv_pos.2 ht)
  refine (fiedlerValue_le hW hg hgd).trans ?_
  rw [hnum, hsq, div_le_one hpos]
  have h1 : a ^ 2 * degree W s = a := by linear_combination a * ha
  have h2 : b ^ 2 * degree W t = b := by linear_combination b * hb
  linarith [mul_nonneg (sq_nonneg a) (hW.nonneg s s), mul_nonneg (sq_nonneg b) (hW.nonneg t t)]

/-- **The largest eigenvalue of the normalized Laplacian.** For a weighted graph without loops
and with positive degrees on `n` vertices, the largest eigenvalue of `𝓛` is at least
`n / (n - 1)`: the smallest eigenvalue is `0`, and the other `n - 1` sum to the trace `n`. The
hypotheses exclude `n = 1`, and for `n = 0` both sides are `0`. -/
theorem card_div_le_iSup_eigenvalues_normalizedLaplacian {W : Matrix V V ℝ}
    (hW : IsWeightedGraph W) (hdeg : ∀ i, 0 < degree W i) (hloop : ∀ i, W i i = 0) :
    (Fintype.card V : ℝ) / (Fintype.card V - 1) ≤
      ⨆ i, (isHermitian_normalizedLaplacian hW.symm).eigenvalues i := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v⟩⟩
  · simp
  have hV : 2 ≤ Fintype.card V := by
    by_contra hlt
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hv := hdeg v
    rw [degree_def, Fintype.sum_subsingleton _ v, hloop] at hv
    exact lt_irrefl _ hv
  have hP := posSemidef_normalizedLaplacian hW
  set c := ⨆ i, (isHermitian_normalizedLaplacian hW.symm).eigenvalues i
  let l : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have h (i : Fin (Fintype.card V)) :
      hP.isHermitian.eigenvalues₀ i ≤ c - (if i = l then c else 0) := by
    by_cases hi : i = l
    · simp only [hi, ↓reduceIte, sub_self]
      exact (eigenvalues₀_normalizedLaplacian_eq_zero hW l (by simp only [l]; omega)).le
    · simp only [hi, ↓reduceIte, sub_zero]
      -- `eigenvalues` is `eigenvalues₀` reindexed along an equivalence `Fin n ≃ V`.
      have he : hP.isHermitian.eigenvalues₀ i = hP.isHermitian.eigenvalues
          (Fintype.equivOfCardEq (Fintype.card_fin _) i) := by
        simp [IsHermitian.eigenvalues]
      rw [he]
      exact le_ciSup (Set.finite_range hP.isHermitian.eigenvalues).bddAbove _
  have hn : (0 : ℝ) < Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  have hsum : ∑ i, hP.isHermitian.eigenvalues₀ i = Fintype.card V := by
    rw [hP.isHermitian.sum_eigenvalues₀_eq_re_trace, RCLike.re_to_real,
      trace_normalizedLaplacian_eq_card hdeg hloop]
  rw [div_le_iff₀ hn]
  calc (Fintype.card V : ℝ) = ∑ i, hP.isHermitian.eigenvalues₀ i := hsum.symm
    _ ≤ ∑ i : Fin (Fintype.card V), (c - (if i = l then c else 0)) := sum_le_sum fun i _ ↦ h i
    _ = c * (Fintype.card V - 1) := by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_ite_eq', mem_univ, ↓reduceIte]
      ring

/-- **The spectral gap of a weighted graph.** For a weighted graph with positive degrees on
`n ≥ 2` vertices, the spectral gap is an eigenvalue of the normalized Laplacian `𝓛`, and every
smaller eigenvalue is `0`; it is positive exactly when the graph of positive weights is
connected; it is at most `n / (n - 1)`; and it is at most the normalized cut of every nonempty
proper set of vertices. -/
theorem fiedlerValue_spec {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) (hV : 2 ≤ Fintype.card V) :
    Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) (fiedlerValue W) ∧
    (∀ μ, Module.End.HasEigenvalue (Matrix.toLin' (normalizedLaplacian W)) μ →
      μ < fiedlerValue W → μ = 0) ∧
    (0 < fiedlerValue W ↔ (positiveGraph W).Connected) ∧
    fiedlerValue W ≤ (Fintype.card V : ℝ) / (Fintype.card V - 1) ∧
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → fiedlerValue W ≤ normalizedCut W S :=
  ⟨hasEigenvalue_fiedlerValue hW hdeg hV,
    fun _ ↦ eq_zero_of_hasEigenvalue_of_lt_fiedlerValue hW hdeg,
    fiedlerValue_pos_iff hW hdeg hV, fiedlerValue_le_card_div hW hdeg,
    fun _ ↦ fiedlerValue_le_normalizedCut hW⟩

end TauCeti.WeightedGraph
