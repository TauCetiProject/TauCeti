/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Cyclic vectors for the lower triangular subgroup of `GL_N` inside `GL_{N+1}`

This file proves the cyclic-vector property of the lower triangular subgroup of `GL_N` acting on
the dual Weyl module coordinates of `GL_{N+1}` via `Matrix.blockSucc`, which underlies
multiplicity-at-most-one branching from `GL_{N+1}` to `GL_N`.

## Main results

* `TauCeti.DualWeylModule.exists_cyclic_lowerTriangular`: over any `RCLike` field `𝕜` (`ℝ` or
  `ℂ`), there exists a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose translates
  `schurMatrix μ (blockSucc g) *ᵥ v` for invertible lower triangular `g : GL (Fin N) 𝕜` span
  the entire coordinate space.

## Provenance

Adapted and generalized from `New.GL.exists_upperTriangular_decomp` and
`New.GL.exists_cyclic_lower_triangular` in `src/Lib/GLn/Branching/IntegralMap.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`, where these results were stated over `ℂ` for products of general linear
groups in orthogonality form; here the cyclic-vector theorem holds over any `RCLike` field `𝕜`
and is stated directly as a span over the lower triangular subgroup of `GL_N`.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

namespace DualWeylModule

variable {N : ℕ} {μ : YoungDiagram}

open scoped Matrix.Norms.Operator in
/-- The map `M ↦ (u + (M - u * U M)) * (1 + U M)` has strict Fréchet derivative equal to the
identity at `0`, for any matrix `u` and linear map `U`. -/
private theorem hasStrictFDerivAt_decomp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : Matrix (Fin n) (Fin n) 𝕜)
    (U : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜) :
    HasStrictFDerivAt (fun M ↦ (u + (M - u * U M)) * (1 + U M))
      (ContinuousLinearEquiv.refl 𝕜 (Matrix (Fin n) (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] Matrix (Fin n) (Fin n) 𝕜) 0 := by
  let Uc := U.toContinuousLinearMap
  let L₁ : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] Matrix (Fin n) (Fin n) 𝕜 :=
    (LinearMap.id - (LinearMap.mulLeft 𝕜 u).comp U).toContinuousLinearMap
  have hmul : HasStrictFDerivAt (fun M ↦ (u + L₁ M) * (1 + Uc M))
      ((u + L₁ 0) • Uc + MulOpposite.op (1 + Uc 0) • L₁) 0 :=
    ((L₁.hasStrictFDerivAt (x := 0)).const_add u).fun_mul'
      ((Uc.hasStrictFDerivAt (x := 0)).const_add 1)
  have hfun : (fun M ↦ (u + L₁ M) * (1 + Uc M)) = fun M ↦ (u + (M - u * U M)) * (1 + U M) := by
    funext M; simp [L₁, Uc]
  have hder : ((u + L₁ 0) • Uc + MulOpposite.op (1 + Uc 0) • L₁) =
      (ContinuousLinearEquiv.refl 𝕜 (Matrix (Fin n) (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] Matrix (Fin n) (Fin n) 𝕜) := by
    ext M i j; simp [L₁, Uc]
  rwa [hfun, hder] at hmul

open scoped Matrix.Norms.Operator in
/-- For any covector `r`, the polynomial map `z ↦ r ⬝ᵥ evalVector μ hμ z` is analytic on all
matrices. -/
private theorem analyticOnNhd_dotProduct_evalVector {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) (r : BoundedSSYT n μ → 𝕜) :
    AnalyticOnNhd 𝕜 (fun z : Matrix (Fin n) (Fin n) 𝕜 ↦ r ⬝ᵥ evalVector μ hμ z) Set.univ :=
  fun z hz ↦ by
    let flat : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] (Fin n × Fin n → 𝕜) :=
      ⟨⟨fun z p ↦ z p.fst p.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have heval (P : MvPolynomial (Fin n × Fin n) 𝕜) :
        AnalyticAt 𝕜 (fun z : Matrix (Fin n) (Fin n) 𝕜 ↦
          eval (fun p ↦ z p.fst p.snd) P) z := AnalyticOnNhd.eval_linearMap flat P z hz
    simpa only [dotProduct, evalVector_apply] using
      Finset.analyticAt_fun_sum univ fun T _ ↦ analyticAt_const.fun_mul (heval _)

open scoped Matrix.Norms.Operator in
/-- Over any `RCLike` field `𝕜`, there exists a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose
translates `schurMatrix μ (blockSucc g) *ᵥ v` for invertible lower triangular `g : GL (Fin N) 𝕜`
span the entire coordinate space. -/
theorem exists_cyclic_lowerTriangular {𝕜 : Type*} [RCLike 𝕜] (hμ : μ.colLen 0 ≤ N + 1) :
    ∃ v : BoundedSSYT (N + 1) μ → 𝕜,
      Submodule.span 𝕜 (Set.range fun g :
        {g : GL (Fin N) 𝕜 // (g : Matrix (Fin N) (Fin N) 𝕜)ᵀ.BlockTriangular id} ↦
        schurMatrix μ (blockSucc (g.val : Matrix (Fin N) (Fin N) 𝕜)) *ᵥ v) = ⊤ := by
  classical
  -- 1. Reduce spanning to showing that every annihilating covector vanishes.
  obtain ⟨u, U, hdecomp, hupper⟩ := exists_lowerTriangular_upperTriangular_decomp 𝕜 N
  let v : BoundedSSYT (N + 1) μ → 𝕜 := schurMatrix μ u *ᵥ evalVector μ hμ 1
  refine ⟨v, Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr fun ℓ hℓ ↦ ?_)⟩
  obtain ⟨r, hr_eq⟩ := (dotProductEquiv 𝕜 (BoundedSSYT (N + 1) μ)).surjective ℓ
  have hℓ_eq (w) : ℓ w = r ⬝ᵥ w := by rw [← hr_eq]; simp
  have hr : ∀ g : GL (Fin N) 𝕜, (g : Matrix (Fin N) (Fin N) 𝕜)ᵀ.BlockTriangular id →
      r ⬝ᵥ schurMatrix μ (blockSucc (g : Matrix (Fin N) (Fin N) 𝕜)) *ᵥ v = 0 := fun g hg ↦ by
    rw [← hℓ_eq]
    exact (Submodule.mem_dualAnnihilator _).mp hℓ _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)
  -- 2. Parametrize a neighbourhood of `u` via the local diffeomorphism `φ`.
  let φ (M) := (u + (M - u * U M)) * (1 + U M)
  let gFun (M) := (1 + M - U M).submatrix Fin.castSucc Fin.castSucc
  have hg_cont : Continuous fun M ↦ (gFun M).det :=
    Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply j.castSucc).comp ((continuous_apply i.castSucc).comp
        ((continuous_const.add continuous_id).sub U.toContinuousLinearMap.continuous)))
  have hW : {M | (gFun M).det ≠ 0} ∈ nhds (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) :=
    (isOpen_ne.preimage hg_cont).mem_nhds (by
      have hg0 : gFun 0 = 1 := by ext i j; simp [gFun, Matrix.one_apply]
      simp [hg0])
  let F (z) := r ⬝ᵥ evalVector μ hμ z
  have hF_nhds : F =ᶠ[nhds u] 0 := by
    have hmem : φ '' {M | (gFun M).det ≠ 0} ∈ nhds u :=
      (by simp [φ] : φ 0 = u) ▸
        (hasStrictFDerivAt_decomp u U).map_nhds_eq_of_equiv ▸ Filter.image_mem_map hW
    filter_upwards [hmem] with z hz
    rcases hz with ⟨M, hdet, rfl⟩
    let gGL : GL (Fin N) 𝕜 := Matrix.GeneralLinearGroup.mkOfDetNeZero (gFun M) hdet
    have hFM : F (φ M) = r ⬝ᵥ schurMatrix μ (blockSucc (gGL : Matrix (Fin N) (Fin N) 𝕜) *
        u * (1 + U M)) *ᵥ evalVector μ hμ 1 := by
      simp only [F, φ, gGL, gFun]; rw [(hdecomp M).right, schurMatrix_mulVec_evalVector, mul_one]
      rfl
    rw [hFM, schurMatrix_mul, schurMatrix_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      schurMatrix_mulVec_evalVector_one_of_blockTriangular μ hμ (hupper M),
      mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
      hr gGL (hdecomp M).left, mul_zero, Pi.zero_apply]
  -- 3. Extend vanishing from the neighbourhood to all matrices by analytic continuation.
  have hr0 : r = 0 := eq_zero_of_dotProduct_evalVector_eq_zero hμ fun z ↦
    (analyticOnNhd_dotProduct_evalVector hμ r).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ u) hF_nhds (Set.mem_univ z)
  simp [← hr_eq, hr0]

end DualWeylModule

end TauCeti
