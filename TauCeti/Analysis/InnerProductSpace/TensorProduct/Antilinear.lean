/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Isometry
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# The vector of a conjugate-linear map

Let `E` be a finite-dimensional inner product space and `J : E → F` a conjugate-linear map. The
vector `∑ᵢ bᵢ ⊗ J bᵢ` of `E ⊗ F` does not depend on the orthonormal basis `b` of `E`: it is the
vector `t` with `⟪t, x ⊗ y⟫ = ⟪J x, y⟫`.

If `J` is isometric, pairing this vector with its image under `T ⊗ 1` gives the trace of `T`, so
its squared norm is the dimension of `E`. If `J` is moreover invertible, the vector of `J⁻¹` is the
flip of the vector of `J`.

## Main declarations

* `LinearMap.cupVector`: the vector of a conjugate-linear map, with
  `LinearMap.cupVector_eq_sum` in any orthonormal basis and `LinearMap.inner_cupVector_tmul`. It is
  linear in the map: `LinearMap.cupVector_add`, `LinearMap.cupVector_smul`.
* `LinearIsometryEquiv.comm_cupVector`: for antiunitary `J`, the flip of the vector of `J` is the
  vector of `J⁻¹`.
* `LinearMap.rTensor_innerSL_cupVector_tmul_cupVector`: for finite-dimensional `E` and `F`,
  contracting the vectors of `J : E → F` and `K : F → G` gives the composite `K ∘ J`.
* `LinearIsometry.inner_cupVector_rTensor_cupVector`,
  `LinearIsometryEquiv.inner_cupVector_lTensor_cupVector`: the trace formulas, for an operator on
  `E` when `J` is isometric and for an operator on `F` when `J` is antiunitary.
* `LinearIsometry.norm_cupVector_sq`: for isometric `J`, the squared norm is the dimension
  of `E`.
-/

public section

noncomputable section

open Module TensorProduct
open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]

namespace LinearMap

/-- The vector `∑ᵢ bᵢ ⊗ J bᵢ` of `E ⊗ F` attached to a conjugate-linear map `J : E → F`. The sum is
over any orthonormal basis `b` of `E`, by `LinearMap.cupVector_eq_sum`. -/
def cupVector (J : E →ₗ⋆[𝕜] F) : E ⊗[𝕜] F :=
  ∑ i, stdOrthonormalBasis 𝕜 E i ⊗ₜ J (stdOrthonormalBasis 𝕜 E i)

omit [FiniteDimensional 𝕜 E] in
private theorem inner_sum_tmul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)
    (J : E →ₗ⋆[𝕜] F) (x : E) (y : F) :
    ⟪∑ i, b i ⊗ₜ[𝕜] J (b i), x ⊗ₜ[𝕜] y⟫_𝕜 = ⟪J x, y⟫_𝕜 := by
  conv_rhs => rw [← b.sum_repr' x]
  simp [sum_inner, inner_smul_left]

/-- The vector of `J` represents the form `x ⊗ y ↦ ⟪J x, y⟫`. -/
@[simp] theorem inner_cupVector_tmul (J : E →ₗ⋆[𝕜] F) (x : E) (y : F) :
    ⟪J.cupVector, x ⊗ₜ[𝕜] y⟫_𝕜 = ⟪J x, y⟫_𝕜 :=
  inner_sum_tmul _ J x y

/-- The vector of `J` in an arbitrary orthonormal basis; in particular the sum does not depend on
the basis. -/
theorem cupVector_eq_sum {ι : Type*} [Fintype ι] (J : E →ₗ⋆[𝕜] F)
    (b : OrthonormalBasis ι 𝕜 E) : J.cupVector = ∑ i, b i ⊗ₜ[𝕜] J (b i) :=
  TensorProduct.ext_iff_inner_right.2 fun x y ↦ by rw [inner_cupVector_tmul, inner_sum_tmul]

/-- The vector of the zero map is zero. -/
@[simp] theorem cupVector_zero : (0 : E →ₗ⋆[𝕜] F).cupVector = 0 := by
  simp [cupVector]

/-- The vector of a sum is the sum of the vectors. -/
@[simp] theorem cupVector_add (J K : E →ₗ⋆[𝕜] F) :
    (J + K).cupVector = J.cupVector + K.cupVector := by
  simp [cupVector, tmul_add, Finset.sum_add_distrib]

/-- The vector of `J` is linear in `J`, although `J` is conjugate linear. -/
@[simp] theorem cupVector_smul (r : 𝕜) (J : E →ₗ⋆[𝕜] F) :
    (r • J).cupVector = r • J.cupVector := by
  simp [cupVector, Finset.smul_sum]

/-- For finite-dimensional `F`, contracting the vector of `K : F → G` against the vector of
`J : E → F` gives the linear map
`K ∘ J`: the contraction of `x ⊗ ∑ⱼ cⱼ ⊗ K cⱼ` in the first two factors is `K (J x)`. -/
theorem rTensor_innerSL_cupVector_tmul_cupVector {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 F] (J : E →ₗ⋆[𝕜] F) (K : F →ₗ⋆[𝕜] G) (x : E) :
    (innerSL 𝕜 J.cupVector).rTensor G ((assocIsometry 𝕜 E F G).symm (x ⊗ₜ K.cupVector)) =
      (1 : 𝕜) ⊗ₜ K (J x) := by
  let c := stdOrthonormalBasis 𝕜 F
  rw [K.cupVector_eq_sum c]
  conv_rhs => rw [← c.sum_repr' (J x)]
  simp [tmul_sum, smul_tmul']

end LinearMap

namespace LinearIsometry

/-- Closing an operator on the first factor with the vector of a conjugate-linear isometry gives its
trace. -/
theorem inner_cupVector_rTensor_cupVector (J : E →ₗᵢ⋆[𝕜] F) (T : E →L[𝕜] E) :
    ⟪J.toLinearMap.cupVector, T.rTensor F J.toLinearMap.cupVector⟫_𝕜 =
      LinearMap.trace 𝕜 E T.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 E)]
  nth_rw 2 [LinearMap.cupVector_eq_sum _ (stdOrthonormalBasis 𝕜 E)]
  simp [inner_sum]

/-- The squared norm of the vector of a conjugate-linear isometry is the dimension of its source. -/
@[simp] theorem norm_cupVector_sq (J : E →ₗᵢ⋆[𝕜] F) :
    ‖J.toLinearMap.cupVector‖ ^ 2 = finrank 𝕜 E := by
  have h := J.inner_cupVector_rTensor_cupVector (ContinuousLinearMap.id 𝕜 E)
  rw [ContinuousLinearMap.rTensor_id, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
    ContinuousLinearMap.coe_id, LinearMap.trace_id] at h
  exact_mod_cast h

end LinearIsometry

namespace LinearIsometryEquiv

/-- The flip of the vector of an antiunitary map is the vector of its inverse. -/
@[simp] theorem comm_cupVector (J : E ≃ₗᵢ⋆[𝕜] F) :
    haveI : FiniteDimensional 𝕜 F := Module.Finite.of_surjective J.toLinearEquiv.toLinearMap
      J.surjective
    TensorProduct.comm 𝕜 E F J.toLinearEquiv.toLinearMap.cupVector =
      J.symm.toLinearEquiv.toLinearMap.cupVector := by
  refine TensorProduct.ext_iff_inner_right.2 fun y x ↦ ?_
  rw [← TensorProduct.comm_tmul 𝕜 E F x y, inner_comm_comm, TensorProduct.comm_tmul]
  simp [← inner_map_map_comm J x (J.symm y)]

/-- Closing an operator on the second factor with the vector of an antiunitary map gives its
trace. -/
theorem inner_cupVector_lTensor_cupVector (J : E ≃ₗᵢ⋆[𝕜] F) (T : F →L[𝕜] F) :
    ⟪J.toLinearEquiv.toLinearMap.cupVector, T.lTensor E J.toLinearEquiv.toLinearMap.cupVector⟫_𝕜 =
      LinearMap.trace 𝕜 F T.toLinearMap := by
  have : FiniteDimensional 𝕜 F := Module.Finite.of_surjective J.toLinearEquiv.toLinearMap
    J.surjective
  have hT (t : E ⊗[𝕜] F) :
      T.rTensor E (TensorProduct.comm 𝕜 E F t) = TensorProduct.comm 𝕜 E F (T.lTensor E t) := by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
      commIsometry_apply] using congr($(ContinuousLinearMap.rTensor_comp_commIsometry E T) t)
  rw [← J.symm.toLinearIsometry.inner_cupVector_rTensor_cupVector T,
    J.symm.toLinearIsometry_toLinearMap, ← J.comm_cupVector, hT, inner_comm_comm]

/-- The vector of the inverse of an antiunitary map has the same norm. -/
@[simp] theorem norm_symm_cupVector (J : E ≃ₗᵢ⋆[𝕜] F) :
    haveI : FiniteDimensional 𝕜 F := Module.Finite.of_surjective J.toLinearEquiv.toLinearMap
      J.surjective
    ‖J.toLinearEquiv.symm.toLinearMap.cupVector‖ = ‖J.toLinearEquiv.toLinearMap.cupVector‖ := by
  rw [← J.toLinearEquiv_symm, ← J.comm_cupVector, norm_comm]

end LinearIsometryEquiv
