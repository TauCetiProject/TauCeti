/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

/-!
# Spanning, integrality and norm bounds for Weyl evaluations

The squared Gram norm of a Weyl evaluation vector is a product of Gram determinants of
initial segments of the columns of the evaluation matrix. Hadamard's inequality bounds it
in terms of the column lengths, with total degree equal to twice the number of boxes.
Evaluating at matrices of roots of unity and applying an invertible frame and a unit scalar
gives spanning vectors over `ℂ`. Separately, a framed evaluation has a norm bound under any
ring map into an `RCLike` field when the image of the frame has entrywise norm at most `C`
and that of the input has entrywise norm at most one. For integrality it suffices that the
corrected frame (the product of the local change of coordinates with the frame), the input
array and the scalar have entries in the coefficient subring.

This is the coefficient estimate for the short delta forms in
`New.weylNormSq_det_smul_weylRep_mulVec_weylEval_le` and `New.span_isShort_eq_top` of
[lsernau/grh-lean, `ShortColumns.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open Matrix WithLp

namespace TauCeti.DualWeylModule

/-- The Hermitian Gram pairing of a Weyl evaluation vector with itself is the product of the
Gram determinants of the initial columns indexed by the column heights of the diagram. -/
theorem star_evalVector_dotProduct_gramMatrix_mulVec {𝕜 : Type*} [RCLike 𝕜] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (x : Matrix (Fin N) (Fin n) 𝕜) :
    star (evalVector μ hμ x) ⬝ᵥ (gramMatrix 𝕜 N μ *ᵥ evalVector μ hμ x) =
      ∏ j : Fin (μ.rowLen 0), (gram 𝕜 fun i : Fin (μ.colLen j) ↦ toLp 2
        (fun a : Fin N ↦
          x a (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ) i))).det := by
  have hstar : star (evalVector μ hμ x) = evalVector μ hμ (x.map (starRingEnd 𝕜)) := by
    rw [evalVector_map]
    -- Star on a function is pointwise application of `starRingEnd`.
    rfl
  rw [hstar, ← weylKernel_eq_dotProduct_gramMatrix_mulVec, weylKernel_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← det_transpose]
  apply congrArg Matrix.det
  ext i k
  simp only [transpose_apply, submatrix_apply, gram_apply, EuclideanSpace.inner_toLp_toLp,
    Matrix.mul_apply, dotProduct, map_apply, starRingEnd_apply, Pi.star_apply]

/-- If every column has squared Euclidean norm at most `D`, the squared Weyl Gram norm of
its evaluation vector is at most `D` to the number of boxes. This also handles empty diagrams
and evaluation matrices whose initial column segments are linearly dependent. -/
theorem norm_star_evalVector_dotProduct_gramMatrix_mulVec_le {𝕜 : Type*} [RCLike 𝕜]
    {N n : ℕ} (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (x : Matrix (Fin N) (Fin n) 𝕜) {D : ℝ}
    (hD : ∀ i, ∑ a, ‖x a i‖ ^ 2 ≤ D) :
    ‖star (evalVector μ hμ x) ⬝ᵥ (gramMatrix 𝕜 N μ *ᵥ evalVector μ hμ x)‖ ≤ D ^ μ.card := by
  rw [star_evalVector_dotProduct_gramMatrix_mulVec, norm_prod, ← μ.sum_colLen_eq_card le_rfl,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  let v (i : Fin (μ.colLen j)) : EuclideanSpace 𝕜 (Fin N) :=
    toLp 2 (fun a ↦ x a (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ) i))
  rw [← ofReal_re_det_gram (𝕜 := 𝕜) v, RCLike.norm_ofReal,
    abs_of_nonneg (re_det_gram_nonneg v)]
  simpa only [Fintype.card_fin] using re_det_gram_le_pow (𝕜 := 𝕜) (v := v) fun i ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact hD _

/-- Evaluation vectors on a box with infinite sides still span the Weyl module in dual
basis coordinates after applying an invertible frame `B` and multiplying by a unit `c`. -/
theorem span_range_smul_evalVector_mul_eq_top_of_infinite {K : Type*} [Field K] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) {s : Fin N × Fin n → Set K}
    (hs : ∀ p, (s p).Infinite) (B : (Matrix (Fin N) (Fin N) K)ˣ) (c : Kˣ) :
    Submodule.span K (Set.range fun x : {x : Matrix (Fin N) (Fin n) K //
      ∀ a i, x a i ∈ s (a, i)} ↦ (c : K) • evalVector μ hμ (B.val * x.val)) = ⊤ := by
  classical
  let F : (BoundedSSYT N μ → K) →ₗ[K] (BoundedSSYT N μ → K) :=
    (c : K) • (schurMatrix μ (B : Matrix (Fin N) (Fin N) K)).mulVecLin
  have hF : Function.Surjective F :=
    (Units.isUnit c).smul_bijective.surjective.comp
      (mulVec_surjective_iff_isUnit.mpr (by
        simpa only [schurMatrixHom_apply] using B.isUnit.map (schurMatrixHom μ)))
  have hspan := span_range_evalVector_eq_top (N := N) μ hμ hs (g := 1) one_ne_zero
  rw [← LinearMap.range_eq_top.mpr hF, ← Submodule.map_top, ← hspan, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨⟨fun p ↦ x.val p.1 p.2, ?_⟩, rfl⟩, ?_⟩
    · exact ⟨fun p _ ↦ x.prop p.1 p.2, by simp⟩
    · have hmat : (Matrix.of fun a i ↦ x.val a i) = x.val := by
        ext a i
        exact Matrix.of_apply _ a i
      simp [F, schurMatrix_mulVec_evalVector, hmat]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨⟨Matrix.of fun a i ↦ x.val (a, i), fun a i ↦ x.prop.1 _ (Set.mem_univ _)⟩, ?_⟩
    simp [F, schurMatrix_mulVec_evalVector]

/-- Evaluate on arrays of roots of unity, apply the invertible frame `B`, and multiply by
unit scalar `c`. The resulting vectors span the Weyl module in dual basis coordinates. -/
theorem span_range_smul_evalVector_mul_eq_top {N n : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) (B : (Matrix (Fin N) (Fin N) ℂ)ˣ) (c : ℂˣ) :
    Submodule.span ℂ (Set.range fun x : {x : Matrix (Fin N) (Fin n) ℂ //
      ∀ a i, IsOfFinOrder (x a i)} ↦ (c : ℂ) • evalVector μ hμ (B.val * x.val)) = ⊤ :=
  span_range_smul_evalVector_mul_eq_top_of_infinite μ hμ
    (s := fun _ ↦ {z : ℂ | IsOfFinOrder z}) (fun _ ↦ infinite_setOf_isOfFinOrder_complex) B c

/-- A Weyl evaluation in a frame becomes integral in the local coordinates if the
corrected frame `T * B` and the input array `x` have entries in the coefficient subring `S`,
and the scalar `c` (for instance a determinant factor) lies in `S`. -/
theorem schurMatrix_mulVec_smul_evalVector_mul_apply_mem {R : Type*} [CommRing R] {M N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (S : Subring R)
    (T : Matrix (Fin M) (Fin N) R) (B : Matrix (Fin N) (Fin N) R)
    (x : Matrix (Fin N) (Fin n) R) {c : R}
    (hB : ∀ a i, (T * B) a i ∈ S) (hx : ∀ a i, x a i ∈ S) (hc : c ∈ S)
    (j : BoundedSSYT M μ) :
    (schurMatrix μ T *ᵥ (c • evalVector μ hμ (B * x))) j ∈ S := by
  obtain ⟨y, hy⟩ := Matrix.exists_map_subtype_val_eq (s := (S : Set R))
    (Matrix.mul_apply_mem hB hx)
  have hy' : y.map S.subtype = (T * B) * x := by
    rw [Subring.coe_subtype]
    exact hy
  rw [mulVec_smul, schurMatrix_mulVec_evalVector, ← Matrix.mul_assoc, ← hy',
    evalVector_map, Pi.smul_apply, smul_eq_mul]
  exact S.mul_mem hc (evalVector μ hμ y j).property

/-- If every `‖σ (B a i)‖ ≤ C` and every `‖σ (x a i)‖ ≤ 1`, the squared Gram norm of
`σ ∘ (c • evalVector μ hμ (B * x))` is at most `‖σ c‖ ^ 2 * (N * (N * C) ^ 2) ^ μ.card`.
The input bound holds in particular for images of roots of unity, and `c` can account for a
separate determinant factor. -/
theorem norm_star_smul_evalVector_mul_dotProduct_gramMatrix_mulVec_le
    {R 𝕜 : Type*} [CommRing R] [RCLike 𝕜] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (B : Matrix (Fin N) (Fin N) R)
    (x : Matrix (Fin N) (Fin n) R) (c : R) (σ : R →+* 𝕜) {C : ℝ}
    (hC : ∀ a i, ‖σ (B a i)‖ ≤ C) (hx : ∀ a i, ‖σ (x a i)‖ ≤ 1) :
    let v := σ ∘ (c • evalVector μ hμ (B * x))
    ‖star v ⬝ᵥ (gramMatrix 𝕜 N μ *ᵥ v)‖ ≤
      ‖σ c‖ ^ 2 * ((N : ℝ) * ((N : ℝ) * C) ^ 2) ^ μ.card := by
  dsimp only
  let y := (B * x).map σ
  have hy : σ ∘ (c • evalVector μ hμ (B * x)) = σ c • evalVector μ hμ y := by
    rw [evalVector_map]
    ext j
    simp [Pi.smul_apply, smul_eq_mul]
  have hy' (a i) : ‖y a i‖ ≤ N * C := by
    simpa [y, Matrix.map_mul] using
      Matrix.norm_mul_apply_le_of_le (B.map σ) (x.map σ) a i (hC a) (fun k ↦ hx k i)
  have hb := norm_star_evalVector_dotProduct_gramMatrix_mulVec_le μ hμ y
    (D := (N : ℝ) * ((N : ℝ) * C) ^ 2) fun i ↦ by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hy' a i) 2)
  rw [hy, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, norm_mul, norm_star]
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- If every `‖σ (B a i)‖ ≤ C`, every `‖σ (D a i)‖ ≤ C` and every `‖σ (x a i)‖ ≤ 1`, the
squared Gram norm of `σ ∘ (det D • evalVector μ hμ (B * x))` is at most
`(N! Cᴺ)² (N (N C)²)^{|μ|}`. The determinant factor is bounded by Hadamard's estimate for
`D`. -/
theorem norm_star_det_smul_evalVector_mul_dotProduct_gramMatrix_mulVec_le
    {R 𝕜 : Type*} [CommRing R] [RCLike 𝕜] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (B D : Matrix (Fin N) (Fin N) R)
    (x : Matrix (Fin N) (Fin n) R) (σ : R →+* 𝕜) {C : ℝ}
    (hB : ∀ a i, ‖σ (B a i)‖ ≤ C) (hD : ∀ a i, ‖σ (D a i)‖ ≤ C)
    (hx : ∀ a i, ‖σ (x a i)‖ ≤ 1) :
    let v := σ ∘ (D.det • evalVector μ hμ (B * x))
    ‖star v ⬝ᵥ (gramMatrix 𝕜 N μ *ᵥ v)‖ ≤
      ((N.factorial : ℝ) * C ^ N) ^ 2 * ((N : ℝ) * ((N : ℝ) * C) ^ 2) ^ μ.card := by
  have h := norm_star_smul_evalVector_mul_dotProduct_gramMatrix_mulVec_le μ hμ B x D.det σ hB hx
  dsimp only at h ⊢
  refine h.trans ?_
  have hd : ‖σ D.det‖ ≤ N.factorial * C ^ N := by
    simpa [RingHom.map_det] using Matrix.det_le (abv := NormedField.toAbsoluteValue 𝕜)
      (A := D.map σ) (x := C) fun a b ↦ hD a b
  gcongr

end TauCeti.DualWeylModule
