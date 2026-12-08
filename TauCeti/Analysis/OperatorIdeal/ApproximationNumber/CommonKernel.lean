/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Completion
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Approximation numbers and common kernels of functionals

On an inner product space `E`, complete or not, the approximation number `aₙ(T)` of a bounded
linear map `T : E →L[𝕜] F` is at most the norm of `T` restricted to the common kernel of any `n`
continuous linear functionals (`ContinuousLinearMap.singularValue_le_nnnorm_comp_iInf_ker`).

On the completion the functionals have Riesz representatives spanning a space of rank at most
`n`, so the orthogonal-tail bound applies. A bounded right inverse of the finite-dimensional
information map supplies the bounded lifts required by
`ContinuousLinearMap.denseRange_kerToCompletion`. Kernel density transfers the restriction norm,
and `ContinuousLinearMap.singularValue_completion` transfers the approximation number.

## Main results

* `ContinuousLinearMap.singularValue_le_nnnorm_comp_iInf_ker`: `aₙ(T) ≤ ‖T|_K‖` for `K` the
  common kernel of `n` continuous linear functionals.
-/

public section

open scoped NNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Common-kernel bound for approximation numbers.** On an inner product space, complete or
not, `aₙ(T)` is at most the norm of `T` restricted to the common kernel of `n` continuous linear
functionals. -/
theorem singularValue_le_nnnorm_comp_iInf_ker (T : E →L[𝕜] F) {n : ℕ}
    (L : Fin n → StrongDual 𝕜 E) :
    T.singularValue n ≤ ‖T ∘L (⨅ i, LinearMap.ker (L i : E →ₗ[𝕜] 𝕜)).subtypeL‖₊ := by
  set N : E →L[𝕜] (Fin n → 𝕜) := ContinuousLinearMap.pi L
  have hK : N.ker = ⨅ i, LinearMap.ker (L i : E →ₗ[𝕜] 𝕜) := by
    ext x
    simp only [N, ContinuousLinearMap.coe_pi, LinearMap.pi_apply, LinearMap.mem_ker,
      Submodule.mem_iInf, funext_iff, Pi.zero_apply]
  rw [← hK]
  set c := ‖T ∘L N.ker.subtypeL‖₊
  obtain ⟨g, hg⟩ := N.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  have hd : DenseRange N.kerToCompletion := N.denseRange_kerToCompletion ⟨‖g‖, by
    rintro y ⟨x, rfl⟩
    refine ⟨g ⟨N x, LinearMap.mem_range_self _ x⟩, ?_, g.le_opNorm _⟩
    simpa only [comp_apply, coe_codRestrict_apply, id_apply] using
      congrArg Subtype.val (DFunLike.congr_fun hg ⟨N x, LinearMap.mem_range_self _ x⟩)⟩
  have hc (x : N.fromCompletion.ker) : ‖T.completion x‖ ≤ c * ‖x‖ := by
    refine hd.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun y ↦ ?_
    simpa only [coe_kerToCompletion, completion_apply_coe, UniformSpace.Completion.norm_coe,
      comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe, LinearIsometry.norm_map, c,
      coe_nnNorm] using
      (T ∘L N.ker.subtypeL).le_opNorm y
  choose v hv using fun i : Fin n ↦
    (InnerProductSpace.toDual 𝕜 (UniformSpace.Completion E)).surjective
      (proj i ∘L N.fromCompletion)
  set V := Submodule.span 𝕜 (Set.range v)
  have hV : Module.rank 𝕜 V ≤ n :=
    (rank_span_le _).trans <| by simpa using Cardinal.mk_range_le_lift (f := v)
  rw [← T.singularValue_completion n]
  refine (T.completion.singularValue_le_nnnorm_comp_orthogonal hV).trans
    (opNNNorm_le_bound _ _ fun x ↦ NNReal.coe_le_coe.1 ?_)
  have hxK : N.fromCompletion (x : UniformSpace.Completion E) = 0 := by
    ext i
    have hi := congrArg (fun f : StrongDual 𝕜 (UniformSpace.Completion E) ↦ f x) (hv i)
    simp only [InnerProductSpace.toDual_apply_apply, comp_apply, proj_apply] at hi
    exact hi.symm.trans (Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self i)) x.property)
  simpa only [comp_apply, Submodule.subtypeL_apply, ← Submodule.norm_coe, NNReal.coe_mul,
    coe_nnNorm] using hc ⟨x, LinearMap.mem_ker.2 hxK⟩

end ContinuousLinearMap
