/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.WeightedGraph.Laplacian
import Mathlib.Algebra.Order.Star.Real

/-!
# The quadratic form and the kernels of the weighted Laplacians

For a weighted graph `W` (a symmetric matrix with nonnegative entries), the combinatorial
Laplacian `L = D - W` has the quadratic form `fᵀ L f = ½ ∑ᵢ ∑ⱼ Wᵢⱼ (fᵢ - fⱼ)²`, so `L` and the
normalized Laplacian `𝓛 = D^{-1/2} L D^{-1/2}` are positive semidefinite. Consequently `L f = 0`
exactly when `f` is constant along every path of the graph of positive weights, and the
dimension of the kernel of `L` is the number of connected components of that graph. Off the
vertices of degree `0`, whose rows and columns of `L` vanish, the diagonal matrices `D^{-1/2}` and
`D⁻¹` are invertible; so `𝓛 g = 0` exactly when `g / √d` is constant on components, and the
kernels of `𝓛` and of the random-walk Laplacian `L_rw = D⁻¹ L` have the same dimension.

## Main results

* `TauCeti.WeightedGraph.laplacian_quadForm`: the quadratic form of `L`, and the positive
  semidefiniteness of `L` and of `𝓛`; `TauCeti.WeightedGraph.posSemidef_normalizedLaplacian`
  restates the latter.
* `TauCeti.WeightedGraph.isHermitian_normalizedLaplacian`: `𝓛` is symmetric when `W` is.
* `TauCeti.WeightedGraph.laplacian_mulVec_eq_zero_iff_forall_reachable` and
  `TauCeti.WeightedGraph.finrank_ker_laplacian`: the kernel of `L` consists of the functions
  constant on connected components, and its dimension is the number of components.
* `TauCeti.WeightedGraph.finrank_ker_normalizedLaplacian`: the kernel of `𝓛` is described by
  `g / √d`, and the kernels of `𝓛` and `L_rw` both have the number of components as dimension.
* `TauCeti.WeightedGraph.normalizedLaplacian_eq_diagonal_mul_laplacian_mul_diagonal`: `𝓛` is
  `diag(s) L diag(s)` for any `s` agreeing with `(√d)⁻¹` at the vertices of nonzero degree.

The proofs are adapted from the weighted-graph stand-in
`ASGT/StandIns/KernelsAndSpectralMethods.lean` of lean-ASGT
(<https://github.com/bjbraams/lean-ASGT>), with AI assistance (Claude); the dimension count
reduces to Mathlib's `SimpleGraph.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix`.

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, Lemma 1.7.
* M. Fiedler, *Matrices and Graphs in Geometry*, Encyclopedia of Mathematics and its
  Applications 139, Cambridge University Press, 2011, §6.1.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}

/-- **The quadratic form of the Laplacian.** For a weighted graph,
`fᵀ L f = ½ ∑ᵢ ∑ⱼ Wᵢⱼ (fᵢ - fⱼ)²`, and both the Laplacian `L` and the normalized Laplacian
`𝓛 = D^{-1/2} L D^{-1/2}`, a congruence of `L` by a diagonal matrix, are positive semidefinite. -/
theorem laplacian_quadForm (hW : IsWeightedGraph W) (f : V → ℝ) :
    f ⬝ᵥ (laplacian W *ᵥ f) = (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (f i - f j) ^ 2 ∧
      (laplacian W).PosSemidef ∧ (normalizedLaplacian W).PosSemidef := by
  -- By Green's identity the quadratic form is half the weighted sum of squared differences.
  have hL : (laplacian W).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.2 (isSymm_laplacian hW.symm)) fun g ↦ ?_
    rw [star_trivial, dotProduct_laplacian_mulVec hW.symm]
    exact div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by
      rw [mul_assoc]; exact mul_nonneg (hW.nonneg i j) (mul_self_nonneg _)) zero_le_two
  refine ⟨?_, hL, ?_⟩
  · rw [dotProduct_laplacian_mulVec hW.symm, one_div_mul_eq_div]
    simp only [mul_assoc, sq]
  · simpa [normalizedLaplacian_def] using hL.conjTranspose_mul_mul_same
      (diagonal fun i ↦ (√(degree W i))⁻¹)

/-- The normalized Laplacian of a weighted graph is positive semidefinite. -/
theorem posSemidef_normalizedLaplacian (hW : IsWeightedGraph W) :
    (normalizedLaplacian W).PosSemidef :=
  (laplacian_quadForm hW 0).2.2

/-- The normalized Laplacian of a symmetric weight matrix is symmetric. -/
theorem isHermitian_normalizedLaplacian (hW : W.IsSymm) :
    (normalizedLaplacian W).IsHermitian := by
  simpa [normalizedLaplacian_def] using isHermitian_conjTranspose_mul_mul
    (diagonal fun i ↦ (√(degree W i))⁻¹) (isHermitian_iff_isSymm.2 (isSymm_laplacian hW))

/-- The kernel of the Laplacian of a weighted graph consists of the functions that are constant
along every path of the graph of positive weights. -/
theorem laplacian_mulVec_eq_zero_iff_forall_reachable (hW : IsWeightedGraph W) (f : V → ℝ) :
    laplacian W *ᵥ f = 0 ↔ ∀ i j, (positiveGraph W).Reachable i j → f i = f j := by
  rw [← (laplacian_quadForm hW f).2.1.dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_laplacian_mulVec hW.symm, div_eq_zero_iff, or_iff_left two_ne_zero]
  simp only [mul_assoc]
  have hnonneg (i j : V) : 0 ≤ W i j * ((f i - f j) * (f i - f j)) :=
    mul_nonneg (hW.nonneg i j) (mul_self_nonneg _)
  -- The double sum of nonnegative terms vanishes iff every term does.
  rw [sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hnonneg i j]
  simp only [sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg _ j, mem_univ, forall_const,
    mul_eq_zero, sub_eq_zero, or_self]
  constructor
  · rintro h i j ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      rw [positiveGraph_adj_of_isSymm hW.symm] at hadj
      exact ((h _ _).resolve_left hadj.2.ne').trans ih
  · intro h i j
    by_cases hij : i ≠ j ∧ 0 < W i j
    · exact Or.inr (h i j ((positiveGraph_adj_of_isSymm hW.symm).2 hij).reachable)
    · rw [not_and_or, not_ne_iff, not_lt] at hij
      rcases hij with rfl | hij
      · exact Or.inr rfl
      · exact Or.inl (hij.antisymm (hW.nonneg i j))

/-- **The kernel of the Laplacian.** For a weighted graph, `L f = 0` exactly when `f` is constant
along every path of the graph of positive weights, and the dimension of the kernel of `L` is the
number of connected components of that graph. -/
theorem finrank_ker_laplacian [Fintype (positiveGraph W).ConnectedComponent]
    (hW : IsWeightedGraph W) :
    (∀ f : V → ℝ, laplacian W *ᵥ f = 0 ↔
      ∀ i j, (positiveGraph W).Reachable i j → f i = f j) ∧
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (laplacian W))) =
      Fintype.card (positiveGraph W).ConnectedComponent := by
  classical
  refine ⟨laplacian_mulVec_eq_zero_iff_forall_reachable hW, ?_⟩
  have hK : LinearMap.ker (laplacian W).mulVecLin =
      LinearMap.ker ((positiveGraph W).lapMatrix ℝ).mulVecLin := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
      laplacian_mulVec_eq_zero_iff_forall_reachable hW,
      SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  rw [toLin'_apply', hK, ← SimpleGraph.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix]
  simp only [Fintype.card_eq_nat_card]

/-- A vertex of degree `0` whose weights are nonnegative gives a zero row of the Laplacian. -/
theorem laplacian_apply_of_degree_eq_zero_left {i : V} (hW : ∀ k, 0 ≤ W i k)
    (h : degree W i = 0) (j : V) : laplacian W i j = 0 := by
  rw [degree_def] at h
  have hW0 : ∀ k, W i k = 0 := fun k ↦ (sum_eq_zero_iff_of_nonneg fun k _ ↦ hW k).1 h k (mem_univ k)
  rcases eq_or_ne i j with rfl | hij
  · simp [degree_def, hW0]
  · simp [hij, hW0]

/-- For a symmetric weight matrix, a vertex of degree `0` whose weights are nonnegative gives a
zero column of the Laplacian. -/
theorem laplacian_apply_of_degree_eq_zero_right (hW : W.IsSymm) {j : V} (hW' : ∀ k, 0 ≤ W j k)
    (h : degree W j = 0) (i : V) : laplacian W i j = 0 := by
  rw [(isSymm_laplacian hW).apply j i]
  exact laplacian_apply_of_degree_eq_zero_left hW' h i

/-- For a weighted graph, the normalized Laplacian is `diag(s) L diag(s)` for every scaling `s`
with `s i = (√dᵢ)⁻¹` at the vertices of nonzero degree: the rows and columns of `L` at the
vertices of degree `0` vanish, so the values of `s` there do not matter. -/
theorem normalizedLaplacian_eq_diagonal_mul_laplacian_mul_diagonal (hW : IsWeightedGraph W)
    {s : V → ℝ} (hs : ∀ i, degree W i ≠ 0 → s i = (√(degree W i))⁻¹) :
    normalizedLaplacian W = diagonal s * laplacian W * diagonal s := by
  ext i j
  rw [normalizedLaplacian_apply, mul_diagonal, diagonal_mul]
  by_cases hi : degree W i = 0
  · simp [laplacian_apply_of_degree_eq_zero_left (hW.nonneg i) hi]
  by_cases hj : degree W j = 0
  · simp [laplacian_apply_of_degree_eq_zero_right hW.symm (hW.nonneg j) hj]
  rw [hs i hi, hs j hj]

/-- **The kernels of the normalized Laplacians.** For a weighted graph, `𝓛 g = 0` exactly when
`g / √d` is constant along every path of the graph of positive weights, and the kernels of the
normalized Laplacian `𝓛` and of the random-walk Laplacian `L_rw` both have the number of
connected components of that graph as dimension. Vertices of degree `0` are allowed: they are
isolated, and the conventions `(√0)⁻¹ = 0` and `0⁻¹ = 0` give zero rows (and columns). -/
theorem finrank_ker_normalizedLaplacian [Fintype (positiveGraph W).ConnectedComponent]
    (hW : IsWeightedGraph W) :
    (∀ g : V → ℝ, normalizedLaplacian W *ᵥ g = 0 ↔
      ∀ i j, (positiveGraph W).Reachable i j →
        g i / Real.sqrt (degree W i) = g j / Real.sqrt (degree W j)) ∧
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalizedLaplacian W))) =
      Fintype.card (positiveGraph W).ConnectedComponent ∧
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (randomWalkLaplacian W))) =
      Fintype.card (positiveGraph W).ConnectedComponent := by
  have hd (i : V) (hi : degree W i ≠ 0) : 0 < √(degree W i) :=
    Real.sqrt_pos.2 ((degree_nonneg (hW.nonneg i)).lt_of_ne' hi)
  -- A diagonal factor that is nonzero at the vertices of nonzero degree keeps the kernel of `L`,
  -- since the rows of `L` at the vertices of degree `0` vanish.
  have hleft {s : V → ℝ} (hs : ∀ i, degree W i ≠ 0 → s i ≠ 0) (f : V → ℝ) :
      diagonal s *ᵥ (laplacian W *ᵥ f) = 0 ↔ laplacian W *ᵥ f = 0 := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
    by_cases hi : degree W i = 0
    · simp [mulVec, dotProduct, laplacian_apply_of_degree_eq_zero_left (hW.nonneg i) hi]
    · simpa [mulVec_diagonal, hs i hi] using congrFun h i
  have hker {s : V → ℝ} (hs : ∀ i, degree W i ≠ 0 → s i ≠ 0) :
      LinearMap.ker (diagonal s * laplacian W).mulVecLin =
        LinearMap.ker (laplacian W).mulVecLin := by
    ext f
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
    exact hleft hs f
  have hdim := (finrank_ker_laplacian hW).2
  rw [toLin'_apply'] at hdim
  refine ⟨fun g ↦ ?_, ?_, ?_⟩
  · rw [normalizedLaplacian_def, ← mulVec_mulVec, ← mulVec_mulVec,
      hleft fun i hi ↦ inv_ne_zero (hd i hi).ne', laplacian_mulVec_eq_zero_iff_forall_reachable hW]
    simp only [mulVec_diagonal, div_eq_inv_mul]
  · -- With the invertible scaling `t`, `𝓛 = T L T`, and right multiplication by `T` pulls the
    -- kernel back along a linear automorphism.
    set t : V → ℝ := fun i ↦ if degree W i = 0 then 1 else (√(degree W i))⁻¹
    have ht (i : V) : t i ≠ 0 := by
      by_cases hi : degree W i = 0
      · simp [t, hi]
      · simpa [t, hi] using (hd i hi).ne'
    have hT : Function.Injective (diagonal t).mulVecLin := by
      rw [coe_mulVecLin]
      exact mulVec_injective_of_isUnit (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ (ht i).isUnit))
    let e := LinearEquiv.ofInjectiveEndo (diagonal t).mulVecLin hT
    have he : (e : (V → ℝ) →ₗ[ℝ] V → ℝ) = (diagonal t).mulVecLin := rfl
    rw [toLin'_apply', normalizedLaplacian_eq_diagonal_mul_laplacian_mul_diagonal hW
      (s := t) fun i hi ↦ by simp [t, hi], Matrix.mul_assoc, mulVecLin_mul,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hT), mulVecLin_mul,
      LinearMap.ker_comp, ← he, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
      hdim]
  · rw [toLin'_apply', randomWalkLaplacian_def, hker fun i hi ↦ inv_ne_zero hi, hdim]

end TauCeti.WeightedGraph
