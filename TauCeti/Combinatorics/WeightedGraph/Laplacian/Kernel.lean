/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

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

* `TauCeti.WeightedGraph.rank_normalizedLaplacian_add_card_connectedComponent`: the rank of
  `𝓛` and the number of connected components sum to the number of vertices.
* `TauCeti.WeightedGraph.eigenvalues₀_normalizedLaplacian_eq_zero`: the smallest sorted
  eigenvalue of `𝓛` vanishes.

* `TauCeti.WeightedGraph.laplacian_quadForm`: the quadratic form of `L`, and the positive
  semidefiniteness of `L` and of `𝓛`; `TauCeti.WeightedGraph.posSemidef_normalizedLaplacian`
  restates the latter.
* `TauCeti.WeightedGraph.laplacian_mulVec_eq_zero_iff_forall_reachable` and
  `TauCeti.WeightedGraph.finrank_ker_laplacian`: the kernel of `L` consists of the functions
  constant on connected components, and its dimension is the number of components.
* `TauCeti.WeightedGraph.finrank_ker_normalizedLaplacian`: the kernel of `𝓛` is described by
  `g / √d`, and the kernels of `𝓛` and `L_rw` both have the number of components as dimension.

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

/-- The normalized Laplacian of a weighted graph is positive semidefinite. -/
theorem posSemidef_normalizedLaplacian (hW : IsWeightedGraph W) :
    (normalizedLaplacian W).PosSemidef := by
  simpa [normalizedLaplacian_def] using (posSemidef_laplacian hW).conjTranspose_mul_mul_same
    (diagonal fun i ↦ (√(degree W i))⁻¹)

/-- **The quadratic form of the Laplacian.** For a weighted graph,
`fᵀ L f = ½ ∑ᵢ ∑ⱼ Wᵢⱼ (fᵢ - fⱼ)²`, and both the Laplacian `L` and the normalized Laplacian
`𝓛 = D^{-1/2} L D^{-1/2}`, a congruence of `L` by a diagonal matrix, are positive semidefinite. -/
theorem laplacian_quadForm (hW : IsWeightedGraph W) (f : V → ℝ) :
    f ⬝ᵥ (laplacian W *ᵥ f) = (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (f i - f j) ^ 2 ∧
      (laplacian W).PosSemidef ∧ (normalizedLaplacian W).PosSemidef := by
  refine ⟨?_, posSemidef_laplacian hW, posSemidef_normalizedLaplacian hW⟩
  rw [dotProduct_laplacian_mulVec_self hW.symm, one_div_mul_eq_div]

/-- The kernel of the Laplacian of a weighted graph consists of the functions that are constant
along every path of the graph of positive weights. -/
theorem laplacian_mulVec_eq_zero_iff_forall_reachable (hW : IsWeightedGraph W) (f : V → ℝ) :
    laplacian W *ᵥ f = 0 ↔ ∀ i j, (positiveGraph W).Reachable i j → f i = f j := by
  rw [← (posSemidef_laplacian hW).dotProduct_mulVec_zero_iff, star_trivial,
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

/-- Left diagonal scaling preserves the Laplacian kernel if the scaling is nonzero at every
vertex of nonzero degree. Only nonnegativity of the weights is required. -/
theorem ker_mulVecLin_diagonal_mul_laplacian (hW : ∀ i j, 0 ≤ W i j) {s : V → ℝ}
    (hs : ∀ i, degree W i ≠ 0 → s i ≠ 0) :
    LinearMap.ker (diagonal s * laplacian W).mulVecLin =
      LinearMap.ker (laplacian W).mulVecLin := by
  ext f
  simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
  by_cases hi : degree W i = 0
  · simp [mulVec, dotProduct, laplacian_apply_of_degree_eq_zero_left (hW i) hi]
  · simpa [mulVec_diagonal, hs i hi] using congrFun h i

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
  have hdim := (finrank_ker_laplacian hW).2
  rw [toLin'_apply'] at hdim
  refine ⟨fun g ↦ ?_, ?_, ?_⟩
  · have hk := SetLike.ext_iff.mp (ker_mulVecLin_diagonal_mul_laplacian hW.nonneg
      (fun i hi ↦ inv_ne_zero (hd i hi).ne'))
      (diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ g)
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hk
    rw [normalizedLaplacian_def, ← mulVec_mulVec, hk,
      laplacian_mulVec_eq_zero_iff_forall_reachable hW]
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
    have he : (e : (V → ℝ) →ₗ[ℝ] V → ℝ) = (diagonal t).mulVecLin := by
      exact LinearMap.ext fun f ↦ congrFun (LinearEquiv.coe_ofInjectiveEndo _ hT) f
    have hk : LinearMap.ker (normalizedLaplacian W).mulVecLin =
        (LinearMap.ker (laplacian W).mulVecLin).comap (e : (V → ℝ) →ₗ[ℝ] V → ℝ) := by
      rw [normalizedLaplacian_eq_diagonal_mul_laplacian_mul_diagonal hW
        (s := t) fun i hi ↦ by simp [t, hi], mulVecLin_mul, LinearMap.ker_comp,
        ker_mulVecLin_diagonal_mul_laplacian hW.nonneg (fun i _ ↦ ht i), he]
    rw [toLin'_apply', hk, Submodule.comap_equiv_eq_map_symm]
    exact (e.symm.finrank_map_eq _).trans hdim
  · rw [toLin'_apply', randomWalkLaplacian_def,
      ker_mulVecLin_diagonal_mul_laplacian hW.nonneg (fun i hi ↦ inv_ne_zero hi), hdim]

/-- The rank of the normalized Laplacian of a weighted graph and the number of connected
components of its graph of positive weights add up to the number of vertices. -/
theorem rank_normalizedLaplacian_add_card_connectedComponent {W : Matrix V V ℝ}
    [Fintype (positiveGraph W).ConnectedComponent] (hW : IsWeightedGraph W) :
    (normalizedLaplacian W).rank + Fintype.card (positiveGraph W).ConnectedComponent =
      Fintype.card V := by
  have hk := (finrank_ker_normalizedLaplacian hW).2.1
  rw [toLin'_apply'] at hk
  have h := LinearMap.finrank_range_add_finrank_ker (normalizedLaplacian W).mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card, hk, finrank_range_mulVecLin] at h

/-- The sorted eigenvalues of the normalized Laplacian vanish from the index `n - 1` on: the
smallest eigenvalue is `0`. -/
theorem eigenvalues₀_normalizedLaplacian_eq_zero {W : Matrix V V ℝ}
    (hW : IsWeightedGraph W) (i : Fin (Fintype.card V)) (hi : Fintype.card V - 2 < i) :
    (posSemidef_normalizedLaplacian hW).isHermitian.eigenvalues₀ i = 0 := by
  classical
  have hrk := rank_normalizedLaplacian_add_card_connectedComponent hW
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  have hcc : 0 < Fintype.card (positiveGraph W).ConnectedComponent := Fintype.card_pos
  exact ((posSemidef_normalizedLaplacian hW).eigenvalues₀_eq_zero_iff i).2 (by omega)

end TauCeti.WeightedGraph
