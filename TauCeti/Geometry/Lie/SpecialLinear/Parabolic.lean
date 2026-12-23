/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Parabolic
public import TauCeti.Geometry.Lie.Adjoint.Normalizer
public import TauCeti.Geometry.Lie.SpecialLinear.Basic
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# The normalizers of the standard parabolic subalgebras of `𝔰𝔩ₙ(ℝ)`

The normalizer in `SL_{r+1}(ℝ)` of the standard parabolic subalgebra `𝔮_J` of `𝔰𝔩_{r+1}(ℝ)` is the
group of block upper triangular matrices of determinant one, for the blocks cut out by the simple
roots `e_k - e_{k+1}`, `k ∉ J`. The Lie algebra of `SL_{r+1}(ℝ)` is identified with `𝔰𝔩_{r+1}(ℝ)` by
`Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`.

If `g` normalizes `𝔮_J` and `k ∉ J`, then `g E_{ab} g⁻¹` is block upper triangular whenever
`a ≤ k < b`, that is, `g i a * g⁻¹ b j = 0` for `j ≤ k < i`. So either `g` or `g⁻¹` is block upper
triangular for the two blocks `{i ≤ k}` and `{k < i}`, and then both are.

## Main results

* `TauCeti.mem_adjointNormalizer_specialLinearStandardParabolic_iff_blockTriangular` and
  `TauCeti.mem_adjointNormalizer_specialLinearStandardParabolic_iff`: `g ∈ SL_{r+1}(ℝ)` normalizes
  `𝔮_J` exactly when it is block upper triangular, in terms of `Matrix.BlockTriangular` and of
  matrix entries.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra.SpecialLinear Matrix TauCeti.Lie
open Matrix.SpecialLinearGroup (Model realLieAlgebraLieEquiv)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {r : ℕ} {J : Set (Fin r)}

/-- In matrix coordinates, `g` normalizes `𝔮_J` exactly when `g X g⁻¹` is block upper triangular for
every `X ∈ 𝔮_J`. -/
private theorem mem_adjointNormalizer_iff_forall_blockTriangular
    {g : SpecialLinearGroup (Fin (r + 1)) ℝ} :
    g ∈ adjointNormalizer (I := 𝓘(ℝ, Model (Fin (r + 1)) ℝ))
        ((specialLinearStandardParabolic r J).comap
          (realLieAlgebraLieEquiv (Fin (r + 1))).toLieHom).toSubmodule ↔
      ∀ X ∈ specialLinearStandardParabolic r J, ∀ k ∉ J,
        ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * X.val *
          (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)⁻¹).BlockTriangular
            fun i ↦ decide (k.castSucc < i) := by
  have hinv : ((g⁻¹ : SpecialLinearGroup (Fin (r + 1)) ℝ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)⁻¹ := by
    simp [SpecialLinearGroup.coe_inv, Matrix.inv_def]
  rw [mem_adjointNormalizer_iff_forall_mem]
  refine (realLieAlgebraLieEquiv (Fin (r + 1))).symm.surjective.forall.trans
    (forall_congr' fun X ↦ ?_)
  rw [LieEquiv.coe_coe, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_toSubmodule,
    LieSubalgebra.mem_comap, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
    LieEquiv.apply_symm_apply,
    mem_specialLinearStandardParabolic_iff_blockTriangular (X := realLieAlgebraLieEquiv _ _),
    SpecialLinearGroup.coe_realLieAlgebraLieEquiv_Ad,
    LieEquiv.apply_symm_apply, hinv]

/-- **The normalizer of `𝔮_J` in `SL_{r+1}(ℝ)` is block upper triangular**: the matrix `g`
normalizes `𝔮_J` exactly when it is block upper triangular for each of the partitions `{i ≤ k}`,
`{k < i}` with `k ∉ J`. -/
theorem mem_adjointNormalizer_specialLinearStandardParabolic_iff_blockTriangular
    {g : SpecialLinearGroup (Fin (r + 1)) ℝ} :
    g ∈ adjointNormalizer (I := 𝓘(ℝ, Model (Fin (r + 1)) ℝ))
        ((specialLinearStandardParabolic r J).comap
          (realLieAlgebraLieEquiv (Fin (r + 1))).toLieHom).toSubmodule ↔
      ∀ k ∉ J, (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).BlockTriangular
        fun i ↦ decide (k.castSucc < i) := by
  let _ := invertibleOfIsUnitDet (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (by simp)
  rw [mem_adjointNormalizer_iff_forall_blockTriangular]
  refine ⟨fun h k hk i j hij ↦ ?_, fun h X hX k hk ↦ ((h k hk).mul
    (mem_specialLinearStandardParabolic_iff_blockTriangular.mp hX k hk)).mul
      (blockTriangular_inv_of_blockTriangular (h k hk))⟩
  by_contra hne
  -- As `g i j ≠ 0`, testing `h` on the matrix units `E_{jb}` shows that `g⁻¹` is block triangular.
  have hinvBT : (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)⁻¹.BlockTriangular
      fun i ↦ decide (k.castSucc < i) := by
    intro b c hcb
    simp only [Bool.lt_iff, decide_eq_false_iff_not, not_lt, decide_eq_true_eq] at hij hcb
    have hjb : j < b := hij.1.trans_lt hcb.2
    have hX : single j b hjb.ne (1 : ℝ) ∈ specialLinearStandardParabolic r J := by
      refine mem_specialLinearStandardParabolic_iff.mpr fun i' j' k' hj' hi' _ ↦ ?_
      rw [val_single]
      refine single_apply_of_ne _ _ _ _ _ fun ⟨hi, hj⟩ ↦ ?_
      subst hi hj
      exact (hjb.trans_le hj').not_ge (Fin.castSucc_lt_succ.le.trans hi')
    have h0 := h _ hX k hk (i := i) (j := c) (by simp [Bool.lt_iff, hij.2, hcb.1])
    simpa [hne] using h0
  have h1 := blockTriangular_inv_of_blockTriangular hinvBT hij
  rw [inv_inv_of_invertible] at h1
  exact hne h1

/-- **The normalizer of `𝔮_J` in `SL_{r+1}(ℝ)`, by matrix entries.** The matrix `g` normalizes `𝔮_J`
exactly when each of its nonzero entries `g i j` below the diagonal has every `k` with `j ≤ k < i`
in `J`, that is, when `i` and `j` lie in the same block of `J`. -/
theorem mem_adjointNormalizer_specialLinearStandardParabolic_iff
    {g : SpecialLinearGroup (Fin (r + 1)) ℝ} :
    g ∈ adjointNormalizer (I := 𝓘(ℝ, Model (Fin (r + 1)) ℝ))
        ((specialLinearStandardParabolic r J).comap
          (realLieAlgebraLieEquiv (Fin (r + 1))).toLieHom).toSubmodule ↔
      ∀ (i j : Fin (r + 1)) (k : Fin r), j ≤ k.castSucc → k.succ ≤ i → k ∉ J →
        (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 :=
  mem_adjointNormalizer_specialLinearStandardParabolic_iff_blockTriangular.trans
    forall_blockTriangular_castSucc_lt_iff

end TauCeti
