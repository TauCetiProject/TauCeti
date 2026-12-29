/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Congruence of hermitian matrices

Over a commutative topological star algebra the congruence `C * X * Cᴴ` is jointly continuous in `C`
and in the self-adjoint matrix `X`.

An invertible hermitian matrix `B` over `ℝ` or `ℂ` is congruent to a unitary matrix: for the
positive definite matrix `a = √|B⁻¹|`, built by the continuous functional calculus, `aᴴ B a` is the
sign of `B`. As the unitary matrices form a compact group, every nondegenerate hermitian form has a
basis whose Gram matrix lies in one fixed compact set, whatever the signature of the form.

## Main results

* `Matrix.continuous_selfAdjointConjugate_apply`: the joint continuity of the congruence.
* `Matrix.IsHermitian.exists_star_mul_mul_mem_unitaryGroup`: the congruence to a unitary matrix.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/TraceFormula/DefiniteTrace.lean`
  (`New.Variety.exists_star_mul_mul_mem_unitary`, stated there over `ℂ`); Apache 2.0, Copyright
  2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean.
-/

public section

open Matrix

namespace Matrix

/-- The congruence `C * X * Cᴴ` is jointly continuous in `C` and in the self-adjoint matrix `X`. -/
theorem continuous_selfAdjointConjugate_apply {F E n : Type*} [Field F] [StarMul F] [TrivialStar F]
    [CommRing E] [StarRing E] [Algebra F E] [StarModule F E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousMul E] [ContinuousStar E] [Fintype n] :
    Continuous fun q : Matrix n n E × selfAdjoint.submodule F (Matrix n n E) ↦
      selfAdjointConjugate F q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_selfAdjointConjugate_apply]
  fun_prop

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **An invertible hermitian matrix is congruent to a unitary one**: if `B ∈ GL_n(𝕜)` is hermitian,
then `a* B a` is unitary for some `a ∈ GL_n(𝕜)`. -/
theorem IsHermitian.exists_star_mul_mul_mem_unitaryGroup {B : GL n 𝕜}
    (hB : (B : Matrix n n 𝕜).IsHermitian) :
    ∃ a : GL n 𝕜, ((star a * B * a : GL n 𝕜) : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜 := by
  have hsa : IsSelfAdjoint (B : Matrix n n 𝕜) := hB
  -- the spectrum of `B` is finite, real and misses `0`, so every function on it is continuous
  have h_ne (x : ℝ) (hx : x ∈ spectrum ℝ (B : Matrix n n 𝕜)) : x ≠ 0 :=
    fun h ↦ spectrum.zero_notMem ℝ B.isUnit (h ▸ hx)
  have h_root (x : ℝ) (hx : x ∈ spectrum ℝ (B : Matrix n n 𝕜)) : √|x⁻¹| ≠ 0 :=
    Real.sqrt_ne_zero'.2 (abs_pos.2 (inv_ne_zero (h_ne x hx)))
  have h_sq (x : ℝ) (hx : x ∈ spectrum ℝ (B : Matrix n n 𝕜)) :
      star (√|x⁻¹| * x * √|x⁻¹|) * (√|x⁻¹| * x * √|x⁻¹|) = 1 := by
    rw [star_trivial, mul_right_comm _ x, Real.mul_self_sqrt (abs_nonneg _), ← sq, mul_pow,
      sq_abs, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (h_ne x hx))]
  let a : GL n 𝕜 := cfcUnits (fun x : ℝ ↦ √|x⁻¹|) (B : Matrix n n 𝕜) h_root
  -- `a` is self-adjoint, so `a* B a` is the function `√|x⁻¹| * x * √|x⁻¹| = ±1` of `B`
  have h_eq : ((star a * B * a : GL n 𝕜) : Matrix n n 𝕜) =
      cfc (fun x : ℝ ↦ √|x⁻¹| * x * √|x⁻¹|) (B : Matrix n n 𝕜) := by
    simp [a, star_trivial, cfc_mul, cfc_id', ← cfc_star, finite_real_spectrum.continuousOn, hsa]
  exact ⟨a, by rwa [h_eq, unitaryGroup, cfc_unitary_iff _ (B : Matrix n n 𝕜)]⟩

end Matrix
