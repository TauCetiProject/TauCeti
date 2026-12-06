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

/-- Over any commutative ring `R`, there exist a matrix `u` and an `R`-linear map `U` on
`(N + 1) × (N + 1)` matrices such that for every `M`, `1 + U M` is upper triangular and
`u + (M - u * U M) = blockSucc ((1 + M - U M).submatrix Fin.castSucc Fin.castSucc) * u`, where
`(1 + M - U M).submatrix Fin.castSucc Fin.castSucc` is lower triangular. -/
private theorem exists_lowerTriangular_upperTriangular_decomp (R : Type*) [CommRing R] (N : ℕ) :
    ∃ (u : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
      (U : Matrix (Fin (N + 1)) (Fin (N + 1)) R →ₗ[R] Matrix (Fin (N + 1)) (Fin (N + 1)) R),
      (∀ M, ((1 + M - U M).submatrix Fin.castSucc Fin.castSucc)ᵀ.BlockTriangular id ∧
        u + (M - u * U M) =
          blockSucc ((1 + M - U M).submatrix Fin.castSucc Fin.castSucc) * u) ∧
      ∀ M, (1 + U M).BlockTriangular id := by
  let u : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    Matrix.of fun a c ↦ if a = Fin.last N ∨ a = c then 1 else 0
  let U₀ (M : Matrix (Fin (N + 1)) (Fin (N + 1)) R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    Matrix.of fun a c ↦
      (if a < c then M a c else 0) +
        if a = c then M (Fin.last N) c - ∑ d with d < c, M d c else 0
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) R →ₗ[R] Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    { toFun := U₀
      map_add' := fun M₁ M₂ ↦ by
        ext a c; simp only [U₀, of_apply, Matrix.add_apply, sum_add_distrib]
        by_cases h1 : a < c <;> by_cases h2 : a = c <;> simp [h1, h2] <;> ring
      map_smul' := fun r M ↦ by
        ext a c
        simp only [U₀, of_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
        by_cases h1 : a < c <;> by_cases h2 : a = c <;> simp [h1, h2] <;> ring }
  refine ⟨u, U, fun M ↦ ⟨fun i j hlt ↦ ?_, ?_⟩, fun M a c hlt ↦ ?_⟩
  · have hlt' : j < i := hlt
    simp [U, U₀, hlt', ne_of_lt hlt']
  · ext a c
    have huU : (u * U M) a c = if a = Fin.last N then M (Fin.last N) c else U M a c := by
      rw [Matrix.mul_apply]
      by_cases ha : a = Fin.last N
      · subst ha
        have hsum : ∑ d : Fin (N + 1), U M d c = M (Fin.last N) c := by
          simp only [U, LinearMap.coe_mk, AddHom.coe_mk, U₀, of_apply, sum_add_distrib,
            sum_ite_eq', mem_univ, ↓reduceIte, ← sum_filter]; ring
        simpa [u] using hsum
      · simp [u, ha]
    simp only [Matrix.add_apply, Matrix.sub_apply, huU]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction a using Fin.lastCases with
    | last => simp [u]
    | cast i =>
      simp only [Fin.castSucc_ne_last, ↓reduceIte, blockSucc_castSucc_castSucc,
        blockSucc_castSucc_last, zero_mul, add_zero, submatrix_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.one_apply]
      induction c using Fin.lastCases with
      | last => simp [u, U, U₀, Fin.castSucc_lt_last i, Fin.castSucc_ne_last]
      | cast j => simp [u, Fin.castSucc_ne_last]; ring
  · have hlt' : c < a := hlt
    simp [U, U₀, ne_of_gt hlt', not_lt_of_gt hlt']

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
  obtain ⟨u, U, hdecomp, hupper⟩ := exists_lowerTriangular_upperTriangular_decomp 𝕜 N
  let v : BoundedSSYT (N + 1) μ → 𝕜 := schurMatrix μ u *ᵥ evalVector μ hμ 1
  refine ⟨v, ?_⟩
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr fun ℓ hℓ ↦ ?_)
  let r : BoundedSSYT (N + 1) μ → 𝕜 := fun T ↦ ℓ (Pi.single T 1)
  have hℓ_eq (w : BoundedSSYT (N + 1) μ → 𝕜) : ℓ w = r ⬝ᵥ w := by
    have hw : w = ∑ T, w T • Pi.single T (1 : 𝕜) := by
      ext T; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp [map_sum, map_smul, dotProduct, r, mul_comm]
  have hr : ∀ g : GL (Fin N) 𝕜, (g : Matrix (Fin N) (Fin N) 𝕜)ᵀ.BlockTriangular id →
      r ⬝ᵥ schurMatrix μ (blockSucc (g : Matrix (Fin N) (Fin N) 𝕜)) *ᵥ v = 0 := fun g hg ↦ by
    rw [← hℓ_eq]
    exact (Submodule.mem_dualAnnihilator _).mp hℓ _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)
  let F : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 → 𝕜 := fun z ↦ r ⬝ᵥ evalVector μ hμ z
  let flat : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →ₗ[𝕜] (Fin (N + 1) × Fin (N + 1) → 𝕜) :=
    { toFun := fun z p ↦ z p.fst p.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hF_analytic : AnalyticOnNhd 𝕜 F Set.univ := fun z hz ↦ by
    have heval (P : MvPolynomial (Fin (N + 1) × Fin (N + 1)) 𝕜) :
        AnalyticAt 𝕜 (fun z : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 ↦
          eval (fun p ↦ z p.fst p.snd) P) z :=
      AnalyticOnNhd.eval_linearMap flat P z hz
    simpa only [F, dotProduct, evalVector_apply] using
      Finset.analyticAt_fun_sum univ fun T _ ↦ analyticAt_const.fun_mul (heval _)
  let Uc := U.toContinuousLinearMap
  let φ : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 → Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 :=
    fun M ↦ (u + (M - u * Uc M)) * (1 + Uc M)
  have hφ_deriv : HasStrictFDerivAt φ
      (ContinuousLinearEquiv.refl 𝕜 (Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) :
        Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) 0 := by
    let L₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 :=
      (LinearMap.id - (LinearMap.mulLeft 𝕜 u).comp U).toContinuousLinearMap
    have hmul : HasStrictFDerivAt (fun M ↦ (u + L₁ M) * (1 + Uc M))
        ((u + L₁ 0) • Uc + MulOpposite.op (1 + Uc 0) • L₁) 0 :=
      ((L₁.hasStrictFDerivAt (x := 0)).const_add u).fun_mul'
        ((Uc.hasStrictFDerivAt (x := 0)).const_add 1)
    have hfun : (fun M ↦ (u + L₁ M) * (1 + Uc M)) = φ := by funext M; simp [φ, L₁, Uc]
    have hder : ((u + L₁ 0) • Uc + MulOpposite.op (1 + Uc 0) • L₁) =
        (ContinuousLinearEquiv.refl 𝕜 (Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) :
          Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) := by
      ext M i j; simp [L₁, Uc]
    rwa [hfun, hder] at hmul
  let gFun : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 → Matrix (Fin N) (Fin N) 𝕜 :=
    fun M ↦ (1 + M - U M).submatrix Fin.castSucc Fin.castSucc
  have hg_cont : Continuous fun M ↦ (gFun M).det := by
    let gL : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin N) (Fin N) 𝕜 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (M - U M).submatrix Fin.castSucc Fin.castSucc
          map_add' := fun M₁ M₂ ↦ by ext i j; simp [sub_add_sub_comm]
          map_smul' := fun c M ↦ by ext i j; simp [mul_sub] }
    have hg_eq : gFun = fun M ↦ 1 + gL M := by
      funext M; ext i j; simp [gFun, gL, Matrix.one_apply, add_sub_assoc]
    rw [hg_eq]
    exact Continuous.matrix_det (continuous_const.add gL.continuous)
  have hg0 : gFun 0 = 1 := by ext i j; simp [gFun, Matrix.one_apply]
  have hW : {M | (gFun M).det ≠ 0} ∈ nhds (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) :=
    (isOpen_ne.preimage hg_cont).mem_nhds (by simp [hg0])
  have hF_nhds : F =ᶠ[nhds u] 0 := by
    have hmem : φ '' {M | (gFun M).det ≠ 0} ∈ nhds u := by
      have h0 : φ 0 = u := by simp [φ]
      exact h0 ▸ hφ_deriv.map_nhds_eq_of_equiv ▸ Filter.image_mem_map hW
    filter_upwards [hmem] with z hz
    rcases hz with ⟨M, hdet, rfl⟩
    let gGL : GL (Fin N) 𝕜 := Matrix.GeneralLinearGroup.mkOfDetNeZero (gFun M) hdet
    have hFM : F (φ M) = r ⬝ᵥ schurMatrix μ (blockSucc (gGL : Matrix (Fin N) (Fin N) 𝕜) *
        u * (1 + U M)) *ᵥ evalVector μ hμ 1 := by
      simp only [F, φ, Uc, gGL, gFun, LinearMap.coe_toContinuousLinearMap']
      rw [(hdecomp M).right, schurMatrix_mulVec_evalVector, Matrix.mul_one]
      rfl
    rw [hFM, schurMatrix_mul, schurMatrix_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      schurMatrix_mulVec_evalVector_one_of_blockTriangular μ hμ (hupper M),
      mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
      hr gGL (hdecomp M).left, mul_zero, Pi.zero_apply]
  have hr0 : r = 0 := eq_zero_of_dotProduct_evalVector_eq_zero hμ fun z ↦
    hF_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ u) hF_nhds (Set.mem_univ z)
  exact LinearMap.ext fun w ↦ by rw [hℓ_eq, hr0, zero_dotProduct, LinearMap.zero_apply]

end DualWeylModule

end TauCeti
