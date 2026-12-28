/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# The operator norm and the matrix entries

Let `u : F →L[𝕜] G` be a continuous linear map between normed spaces with finite bases `b` of `F`
and `c` of `G`, over a complete nontrivially normed field. Each entry `c.repr (u (b i)) k` of the
matrix of `u` is at most a constant multiple of the operator norm `‖u‖`, and conversely `‖u‖` is at
most a constant multiple of the entrywise sum `∑ i, ∑ k, ‖c.repr (u (b i)) k‖`, with constants that
depend only on the two bases. Growth rates of operator norms can therefore be read off the matrix
entries; this is how the norm of a product of matrices with positive entries is compared with its
entries.

## Main results

* `Module.Basis.repr_apply_eq_sum_repr_mul`: the coordinates of `g v` are the product of the
  matrix of `g` with the coordinates of `v`; in particular, the matrix of a composite is the
  product of the matrices.
* `Module.Basis.exists_norm_repr_apply_le_mul_opNorm`: the entries are bounded by a constant
  multiple of the operator norm.
* `Module.Basis.exists_opNorm_le_mul_sum_norm_repr`: the operator norm is bounded by a constant
  multiple of the sum of the norms of the entries.
-/

public section

namespace Module.Basis

/-- The coordinates of `g v` in a basis `d` are the product of the matrix of `g` in the bases `c`
and `d` with the coordinates of `v` in `c`: `(g v)_m = ∑_k g_{mk} v_k`. For `v = f (b i)` this
says that the matrix of a composite `g ∘ f` is the product of the matrices; it is the entrywise
form of `LinearMap.toMatrix_mulVec_repr` and `LinearMap.toMatrix_comp`. -/
theorem repr_apply_eq_sum_repr_mul {R M N κ μ L : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Fintype κ] [FunLike L M N]
    [LinearMapClass L R M N] (c : Basis κ R M) (d : Basis μ R N) (g : L) (v : M) (m : μ) :
    d.repr (g v) m = ∑ k, d.repr (g (c k)) m * c.repr v k := by
  conv_lhs => rw [← c.sum_repr v, map_sum, map_sum, sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, mul_comm]

variable {𝕜 F G ι κ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The entries of the matrix of a continuous linear map between spaces with finite bases are
bounded by a constant multiple of its operator norm, with a constant depending only on the bases. -/
theorem exists_norm_repr_apply_le_mul_opNorm [Finite ι] [Finite κ] (b : Basis ι 𝕜 F)
    (c : Basis κ 𝕜 G) :
    ∃ C, 0 < C ∧ ∀ (u : F →L[𝕜] G) i k, ‖c.repr (u (b i)) k‖ ≤ C * ‖u‖ := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set φ : G →L[𝕜] κ → 𝕜 := (c.equivFunL : G →L[𝕜] κ → 𝕜)
  have hβ : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨‖φ‖ * ∑ i, ‖b i‖ + 1, by nlinarith [norm_nonneg φ], fun u i k ↦ ?_⟩
  have hb : ‖b i‖ ≤ ∑ i, ‖b i‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  calc ‖c.repr (u (b i)) k‖ ≤ ‖φ‖ * ‖u (b i)‖ := c.norm_repr_le_opNorm_equivFunL_mul k (u (b i))
    _ ≤ ‖φ‖ * (‖u‖ * ∑ i, ‖b i‖) := by
        gcongr
        exact (u.le_opNorm _).trans (by gcongr)
    _ ≤ (‖φ‖ * ∑ i, ‖b i‖ + 1) * ‖u‖ := by nlinarith [norm_nonneg u, norm_nonneg φ]

/-- The operator norm of a continuous linear map between spaces with finite bases is bounded by a
constant multiple of the sum of the norms of its matrix entries, with a constant depending only on
the bases. -/
theorem exists_opNorm_le_mul_sum_norm_repr [Fintype ι] [Fintype κ] (b : Basis ι 𝕜 F)
    (c : Basis κ 𝕜 G) :
    ∃ C, 0 < C ∧ ∀ u : F →L[𝕜] G, ‖u‖ ≤ C * ∑ i, ∑ k, ‖c.repr (u (b i)) k‖ := by
  obtain ⟨C, hC, hu⟩ := b.exists_opNorm_le (F := G)
  set β := ∑ k, ‖c k‖
  have hβ : 0 ≤ β := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C * (β + 1), mul_pos hC (by linarith), fun u ↦ ?_⟩
  set S := ∑ i, ∑ k, ‖c.repr (u (b i)) k‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- Each column `u (b i) = ∑ k, c.repr (u (b i)) k • c k` has norm at most `(β + 1) * S`.
  refine (hu (M := (β + 1) * S) (mul_nonneg (by linarith) hS) fun i ↦ ?_).trans_eq
    (mul_assoc _ _ _).symm
  calc ‖u (b i)‖ = ‖∑ k, c.repr (u (b i)) k • c k‖ := by rw [c.sum_repr]
    _ ≤ ∑ k, ‖c.repr (u (b i)) k‖ * ‖c k‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _)
    _ ≤ ∑ k, S * ‖c k‖ := by
        gcongr with k
        exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (c.repr (u (b i)) k))
          (Finset.mem_univ k)).trans (Finset.single_le_sum
            (f := fun i ↦ ∑ k, ‖c.repr (u (b i)) k‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i))
    _ = β * S := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (β + 1) * S := by nlinarith

end Module.Basis
