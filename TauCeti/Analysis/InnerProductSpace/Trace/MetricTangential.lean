/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Metric tangential traces near the Euclidean metric

The tangential trace of an ambient endomorphism `B` on a subspace `S`, computed with the metric
`⟪x, A y⟫`, contracts the compression of `A * B` with the inverse of the compressed metric
operator. The trace changes by at most `dim S * (4 * ε * ‖B‖ + 3 * ‖Γ‖)` if `A` differs from the
identity by `ε ≤ 1 / 2` and `Γ` is an additive change to the ambient endomorphism.
-/

public noncomputable section

open ContinuousLinearMap Module TauCeti
open scoped InnerProductSpace

namespace Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (S : Submodule ℝ V)

/-- The tangential trace of `B` along `S` for the metric with Gram operator `A`. This contracts
`⟪x, A (B y)⟫` on `S` with the inverse of the restricted Gram operator. -/
def metricTangentialTrace [CompleteSpace S] (A B : V →L[ℝ] V) : ℝ :=
  LinearMap.trace ℝ S
    ((A.compression S.subtypeL).inverse * (A * B).compression S.subtypeL).toLinearMap

/-- The metric tangential trace is the trace of the compressed mixed operator contracted
with the inverse compressed Gram operator. -/
theorem metricTangentialTrace_def [CompleteSpace S] (A B : V →L[ℝ] V) :
    S.metricTangentialTrace A B =
      LinearMap.trace ℝ S
        ((A.compression S.subtypeL).inverse * (A * B).compression S.subtypeL).toLinearMap := by
  rw [metricTangentialTrace]

/-- The zero endomorphism has zero metric tangential trace. -/
@[simp]
theorem metricTangentialTrace_zero [CompleteSpace S] (A : V →L[ℝ] V) :
    S.metricTangentialTrace A 0 = 0 := by
  simp only [metricTangentialTrace_def, mul_zero, compression_zero, toLinearMap_zero, map_zero]

/-- The metric tangential trace is additive in the endomorphism. -/
theorem metricTangentialTrace_add [CompleteSpace S] (A B C : V →L[ℝ] V) :
    S.metricTangentialTrace A (B + C) =
      S.metricTangentialTrace A B + S.metricTangentialTrace A C := by
  simp only [metricTangentialTrace_def, mul_add, compression_add, toLinearMap_add, map_add]

/-- The metric tangential trace is homogeneous in the endomorphism. -/
theorem metricTangentialTrace_smul [CompleteSpace S] (A B : V →L[ℝ] V) (r : ℝ) :
    S.metricTangentialTrace A (r • B) = r * S.metricTangentialTrace A B := by
  simp only [metricTangentialTrace_def, mul_smul_comm, compression_smul, toLinearMap_smul,
    map_smul, smul_eq_mul]

/-- For the identity metric, the metric tangential trace is the trace of the compressed operator. -/
@[simp]
theorem metricTangentialTrace_one [CompleteSpace S] (B : V →L[ℝ] V) :
    S.metricTangentialTrace 1 B = LinearMap.trace ℝ S (B.compression S.subtypeL).toLinearMap := by
  rw [metricTangentialTrace_def, one_mul, S.compression_one_subtypeL]
  rw [inverse_one, one_mul]

/-- The change of tangential trace under a perturbation of the metric and of the ambient
endomorphism, with explicit constants in the Euclidean operator norm. -/
theorem abs_metricTangentialTrace_add_sub_trace_compression_le [FiniteDimensional ℝ S]
    {A : V →L[ℝ] V} (B Γ : V →L[ℝ] V) (hA : ‖A - 1‖ ≤ 1 / 2) :
    |S.metricTangentialTrace A (B + Γ) -
        LinearMap.trace ℝ S (B.compression S.subtypeL).toLinearMap| ≤
      (finrank ℝ S : ℝ) * (4 * ‖A - 1‖ * ‖B‖ + 3 * ‖Γ‖) := by
  let L := A.compression S.subtypeL
  let Bₛ := B.compression S.subtypeL
  have hL : L.IsInvertible := S.isInvertible_compression_subtype_of_norm_sub_one_le_half hA
  have hLinv : ‖L.inverse‖ ≤ 2 :=
    S.norm_inverse_compression_subtype_le_two_of_norm_sub_one_le_half hA
  have hleft : L.inverse * L = 1 := hL.inverse_comp_self
  have hE : ‖L - 1‖ ≤ ‖A - 1‖ := S.norm_compression_subtype_sub_one_le A
  have hB : ‖Bₛ‖ ≤ ‖B‖ := S.norm_compression_subtype_le B
  have hA' : ‖A‖ ≤ 1 + ‖A - 1‖ := by
    calc
      ‖A‖ = ‖A - 1 + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - 1‖ + ‖(1 : V →L[ℝ] V)‖ := norm_add_le _ _
      _ ≤ 1 + ‖A - 1‖ := by
        rw [add_comm (1 : ℝ)]
        exact add_le_add le_rfl (by simpa only [one_def] using (norm_id_le (𝕜 := ℝ) (E := V)))
  let D := ((A - 1) * B).compression S.subtypeL - (L - 1) * Bₛ +
    (A * Γ).compression S.subtypeL
  have hD : D = (A * (B + Γ)).compression S.subtypeL - L * Bₛ := by
    dsimp only [D, Bₛ]
    rw [sub_mul, one_mul, compression_sub, sub_mul, one_mul, mul_add, compression_add]
    abel
  have hrewrite : L.inverse * (A * (B + Γ)).compression S.subtypeL - Bₛ = L.inverse * D := by
    rw [hD, mul_sub, ← mul_assoc, hleft, one_mul]
  have hDnorm : ‖D‖ ≤ 2 * ‖A - 1‖ * ‖B‖ + (3 / 2) * ‖Γ‖ := by
    calc
      ‖D‖ ≤ ‖((A - 1) * B).compression S.subtypeL‖ + ‖(L - 1) * Bₛ‖ +
          ‖(A * Γ).compression S.subtypeL‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖A - 1‖ * ‖B‖ + ‖A - 1‖ * ‖B‖ + (3 / 2) * ‖Γ‖ := by
        refine add_le_add (add_le_add ((S.norm_compression_subtype_le _).trans (norm_mul_le _ _))
          ((norm_mul_le _ _).trans (mul_le_mul hE hB (norm_nonneg _) (norm_nonneg _)))) ?_
        exact (S.norm_compression_subtype_le _).trans ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hA'.trans (by linarith)) (norm_nonneg _)))
      _ = _ := by ring
  rw [metricTangentialTrace_def, ← traceCLM_apply, ← traceCLM_apply, ← map_sub,
    ← Real.norm_eq_abs, hrewrite]
  refine (norm_traceCLM_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    ‖L.inverse * D‖ ≤ 2 * (2 * ‖A - 1‖ * ‖B‖ + (3 / 2) * ‖Γ‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hLinv hDnorm (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- In a Euclidean orthonormal basis of the plane, the metric tangential trace is the trace
of the inverse Gram matrix times the matrix of the form `⟪x, A (B y)⟫`. -/
theorem metricTangentialTrace_eq_trace_inv_gram_mul [CompleteSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ S)
    (A B : V →L[ℝ] V) :
    S.metricTangentialTrace A B =
      Matrix.trace ((Matrix.of fun i j ↦ ⟪(b i : V), A (b j : V)⟫_ℝ)⁻¹ *
        Matrix.of (fun i j ↦ ⟪(b i : V), A (B (b j : V))⟫_ℝ)) := by
  let M := LinearMap.toMatrix b.toBasis b.toBasis
  have hcomp (C : V →L[ℝ] V) : M (C.compression S.subtypeL).toLinearMap =
      Matrix.of (fun i j ↦ ⟪(b i : V), C (b j : V)⟫_ℝ) := by
    ext i j
    simp only [M, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
      b.repr_apply_apply, coe_coe, inner_compression_apply, Submodule.subtypeL_apply,
      Matrix.of_apply]
  let : FiniteDimensional ℝ S := b.toBasis.finiteDimensional_of_finite
  let E := (Module.End.toContinuousLinearMap (𝕜 := ℝ) S).symm
  -- The inverse algebra equivalence forgets the continuity witness.
  have hE (C : S →L[ℝ] S) : E C = C.toLinearMap := rfl
  have hinv : M (A.compression S.subtypeL).inverse.toLinearMap =
      (M (A.compression S.subtypeL).toLinearMap)⁻¹ := by
    rw [← ringInverse_eq_inverse, ← hE (Ring.inverse _), map_ringInverse, hE]
    exact LinearMap.toMatrix_ringInverse b.toBasis _
  rw [metricTangentialTrace_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    toLinearMap_mul, LinearMap.toMatrix_mul]
  dsimp only [M] at hinv hcomp
  rw [hinv, hcomp, hcomp]
  simp only [mul_apply_eq_comp]

/-- In any basis orthonormal for the ambient metric restricted to the plane, the metric
tangential trace is the sum of the diagonal entries of `⟪x, A (B y)⟫`. -/
theorem metricTangentialTrace_eq_sum_inner_of_metric_orthonormal [CompleteSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ S)
    {A : V →L[ℝ] V} (B : V →L[ℝ] V)
    (hb : ∀ i j, ⟪(b i : V), A (b j : V)⟫_ℝ = if i = j then 1 else 0) :
    S.metricTangentialTrace A B = ∑ i, ⟪(b i : V), A (B (b i : V))⟫_ℝ := by
  let L := A.compression S.subtypeL
  let T := L.inverse * (A * B).compression S.subtypeL
  have hcoeff (i : ι) (x : S) : b.repr x i = ⟪(b i : V), A (x : V)⟫_ℝ := by
    nth_rw 2 [← b.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, inner_sum,
      real_inner_smul_right, hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  let : FiniteDimensional ℝ S := b.finiteDimensional_of_finite
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    apply b.repr.injective
    ext i
    simp only [L] at hx
    rw [map_zero, zero_apply, hcoeff]
    have hp := inner_compression_apply A S.subtypeL (b i) x
    rw [hx, inner_zero_right] at hp
    exact hp.symm
  have hL : L.IsInvertible := (L.isInvertible_iff_injective_of_finrank_eq rfl).2 hinj
  have hpair (x y : S) : ⟪(x : V), A (T y : V)⟫_ℝ = ⟪(x : V), A (B (y : V))⟫_ℝ := by
    calc
      _ = ⟪x, L (T y)⟫_ℝ := (inner_compression_apply _ _ _ _).symm
      _ = ⟪x, (A * B).compression S.subtypeL y⟫_ℝ := by
        simp only [T, mul_apply_eq_comp, hL.self_apply_inverse]
      _ = _ := inner_compression_apply _ _ _ _
  rw [metricTangentialTrace_def, LinearMap.trace_eq_matrix_trace ℝ b]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact (hcoeff i (T (b i))).trans (hpair (b i) (b i))

/-- Transporting the restricted metric to a finite-dimensional inner product space identifies
the compression trace with the intrinsic metric trace of the transported bilinear form. -/
theorem metricTangentialTrace_eq_metricTrace [CompleteSpace S] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (e : W ≃ₗ[ℝ] S) {A : V →L[ℝ] V} (B : V →L[ℝ] V)
    (he : ∀ x y, ⟪(e x : V), A (e y : V)⟫_ℝ = ⟪x, y⟫_ℝ) :
    S.metricTangentialTrace A B = LinearMap.BilinMap.metricTrace
      (LinearMap.BilinForm.comp (innerₗ V) (S.subtype.comp e.toLinearMap)
        (A.toLinearMap.comp (B.toLinearMap.comp (S.subtype.comp e.toLinearMap)))) := by
  let b := stdOrthonormalBasis ℝ W
  have hb (i k) : ⟪(b.toBasis.map e i : V), A (b.toBasis.map e k : V)⟫_ℝ =
      if i = k then 1 else 0 := by
    rw [Basis.map_apply, Basis.map_apply, he, b.coe_toBasis, b.inner_eq_ite]
  rw [S.metricTangentialTrace_eq_sum_inner_of_metric_orthonormal (b.toBasis.map e) B hb,
    LinearMap.BilinMap.metricTrace_eq_sum _ b]
  simp only [Basis.map_apply, b.coe_toBasis, LinearMap.BilinForm.comp_apply, LinearMap.comp_apply,
    innerₗ_apply_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe]

end Submodule
