/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.Topology.Algebra.Module.Complexification
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# The Hermitian inner product on `ℂ ⊗[ℝ] W`

Let `W` be a real inner product space. Mathlib puts on `ℂ ⊗[ℝ] W` the real inner product with
`⟪z ⊗ v, w ⊗ u⟫ = Re(conj z * w) ⟪v, u⟫`. In terms of real and imaginary parts it is

`⟪s + i t, s' + i t'⟫ = ⟪s, s'⟫ + ⟪t, t'⟫`,

so multiplication by `i` is an isometry, and the norm comes from a Hermitian inner product,
conjugate linear in the first variable, with `⟪z ⊗ v, w ⊗ u⟫ = conj z * w * ⟪v, u⟫`.

The Hermitian inner product is not a global instance: it induces a real inner product on
`ℂ ⊗[ℝ] W` through `InnerProductSpace.complexToReal`, which is equal to Mathlib's instance but not
by definition. It is the sesquilinear complexification `LinearMap.BilinForm.sesqComplexification` of
the inner product of `W`, as is the Hermitian metric that a smooth metric on a vector bundle induces
on the fibres of its complexification
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`).

`WithLp 2 (TauCeti.Complexification W)` is another model of the Hilbert-space complexification
(`TauCeti.Analysis.InnerProductSpace.Complexification`). The tensor product is the one that is used
for the fibres of the complexification of a vector bundle.

## Main definition

* `TensorProduct.complexInnerProductSpace`: the Hermitian inner product on `ℂ ⊗[ℝ] W`.

## Main results

* `TensorProduct.complexInnerProductSpace_inner_eq_sesqComplexification`: it is the sesquilinear
  complexification `LinearMap.BilinForm.sesqComplexification` of the inner product of `W`.
* `TensorProduct.inner_eq_inner_realPart_add_inner_imaginaryPart`,
  `TensorProduct.norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq`: the real inner product and
  the norm of `ℂ ⊗[ℝ] W` in terms of real and imaginary parts.
* `TensorProduct.re_complexInnerProductSpace_inner`: the real part of the Hermitian inner product is
  the real inner product.
* `TensorProduct.norm_toLp_tensorEquivComplexification`: the isometry to the model
  `WithLp 2 (TauCeti.Complexification W)`.
-/

public section

noncomputable section

open TauCeti
open scoped TensorProduct InnerProductSpace ComplexConjugate

namespace TensorProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The real inner product of `ℂ ⊗[ℝ] W` is the sum of the inner products of the real parts and of
the imaginary parts. -/
theorem inner_eq_inner_realPart_add_inner_imaginaryPart (u v : ℂ ⊗[ℝ] W) :
    ⟪u, v⟫_ℝ = ⟪realPart W u, realPart W v⟫_ℝ + ⟪imaginaryPart W u, imaginaryPart W v⟫_ℝ := by
  conv_lhs => rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W u,
    ← one_tmul_realPart_add_I_tmul_imaginaryPart W v]
  simp [inner_add_left, inner_add_right, Complex.inner, -one_tmul_realPart_add_I_tmul_imaginaryPart]

/-- The square of the norm of `s + i t` in `ℂ ⊗[ℝ] W` is `‖s‖² + ‖t‖²`. -/
theorem norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq (u : ℂ ⊗[ℝ] W) :
    ‖u‖ ^ 2 = ‖realPart W u‖ ^ 2 + ‖imaginaryPart W u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq_inner_realPart_add_inner_imaginaryPart]

/-- The real part `ℂ ⊗[ℝ] W → W` does not increase norms. -/
theorem norm_realPart_le (u : ℂ ⊗[ℝ] W) : ‖realPart W u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq u]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The imaginary part `ℂ ⊗[ℝ] W → W` does not increase norms. -/
theorem norm_imaginaryPart_le (u : ℂ ⊗[ℝ] W) : ‖imaginaryPart W u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq u]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The topology of Mathlib's norm on `ℂ ⊗[ℝ] W` is the product topology of the real and imaginary
parts, for every real inner product space `W`. -/
instance instIsComplexificationTopologyTensorProduct : IsComplexificationTopology W where
  eq_complexificationTopology' := by
    have hc : Continuous fun u : ℂ ⊗[ℝ] W ↦ (realPart W u, imaginaryPart W u) :=
      ((realPart W).mkContinuous 1 fun u ↦ by simpa using norm_realPart_le u).continuous.prodMk
        ((imaginaryPart W).mkContinuous 1 fun u ↦ by simpa using norm_imaginaryPart_le u).continuous
    let φ : W × W →L[ℝ] ℂ ⊗[ℝ] W :=
      (mkL ℝ ℂ W 1).coprod (mkL ℝ ℂ W Complex.I)
    have hφ : Function.LeftInverse φ fun u : ℂ ⊗[ℝ] W ↦ (realPart W u, imaginaryPart W u) :=
      one_tmul_realPart_add_I_tmul_imaginaryPart W
    -- Both topologies are induced along the real and imaginary parts.
    exact (hφ.isEmbedding φ.continuous hc).eq_induced.trans
      (letI := complexificationTopology W
       (isInducing_realPart_prod_imaginaryPart W).eq_induced.symm)

/-- `TauCeti.tensorEquivComplexification` is isometric for the `L²` norm on the pairs of real and
imaginary parts. -/
@[simp]
theorem norm_toLp_tensorEquivComplexification (u : ℂ ⊗[ℝ] W) :
    ‖WithLp.toLp 2 (tensorEquivComplexification W u)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
    norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq]
  simp

variable (W) in
/-- **The Hermitian inner product on `ℂ ⊗[ℝ] W`** for a real inner product space `W`, compatible
with Mathlib's norm on this tensor product. It is given by
`⟪s + i t, s' + i t'⟫ = (⟪s, s'⟫ + ⟪t, t'⟫) + i (⟪s, t'⟫ - ⟪t, s'⟫)`. This is not a global
instance, because the real inner product that it induces is equal to Mathlib's instance only
propositionally. -/
@[expose, instance_reducible]
def complexInnerProductSpace : InnerProductSpace ℂ (ℂ ⊗[ℝ] W) where
  norm_smul_le c u := by
    rw [← norm_toLp_tensorEquivComplexification, map_smul, WithLp.toLp_smul,
      WithLp.complexification_norm_smul, norm_toLp_tensorEquivComplexification]
  inner u v := LinearMap.BilinForm.sesqComplexification (innerₗ W) u v
  norm_sq_eq_re_inner u := by
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W u,
      LinearMap.BilinForm.sesqComplexification_one_tmul_add_I_tmul_self isSymm_innerₗ,
      norm_sq_eq_norm_realPart_sq_add_norm_imaginaryPart_sq]
    simp [-Complex.ofReal_pow]
  conj_inner_symm u v := by
    exact isSymm_innerₗ.sesqComplexification.eq v u
  add_left u v w := by simp
  smul_left u v c := by simp

attribute [local instance] complexInnerProductSpace

/-- The Hermitian inner product of `ℂ ⊗[ℝ] W` is the sesquilinear complexification of the inner
product of `W`. -/
theorem complexInnerProductSpace_inner_eq_sesqComplexification (u v : ℂ ⊗[ℝ] W) :
    ⟪u, v⟫_ℂ = LinearMap.BilinForm.sesqComplexification (innerₗ W) u v :=
  (rfl)

/-- The Hermitian inner product of pure tensors is `⟪z ⊗ v, w ⊗ u⟫ = conj z * w * ⟪v, u⟫`. -/
@[simp]
theorem complexInnerProductSpace_inner_tmul_tmul (z w : ℂ) (v u : W) :
    ⟪z ⊗ₜ[ℝ] v, w ⊗ₜ[ℝ] u⟫_ℂ = conj z * w * (⟪v, u⟫_ℝ : ℂ) :=
  LinearMap.BilinForm.sesqComplexification_tmul_tmul (innerₗ W) z w v u

/-- The Hermitian inner product of `ℂ ⊗[ℝ] W` in terms of real and imaginary parts. -/
theorem complexInnerProductSpace_inner (u v : ℂ ⊗[ℝ] W) :
    ⟪u, v⟫_ℂ =
      ⟨⟪realPart W u, realPart W v⟫_ℝ + ⟪imaginaryPart W u, imaginaryPart W v⟫_ℝ,
        ⟪realPart W u, imaginaryPart W v⟫_ℝ - ⟪imaginaryPart W u, realPart W v⟫_ℝ⟩ := by
  conv_lhs => rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W u,
    ← one_tmul_realPart_add_I_tmul_imaginaryPart W v]
  apply Complex.ext <;>
    simp [inner_add_left, inner_add_right, -one_tmul_realPart_add_I_tmul_imaginaryPart]
  ring

/-- The real part of the Hermitian inner product of `ℂ ⊗[ℝ] W` is Mathlib's real inner product. -/
@[simp]
theorem re_complexInnerProductSpace_inner (u v : ℂ ⊗[ℝ] W) : (⟪u, v⟫_ℂ).re = ⟪u, v⟫_ℝ := by
  rw [complexInnerProductSpace_inner, inner_eq_inner_realPart_add_inner_imaginaryPart]

/-- The imaginary part of the Hermitian inner product of `ℂ ⊗[ℝ] W` in terms of real and imaginary
parts. -/
@[simp]
theorem im_complexInnerProductSpace_inner (u v : ℂ ⊗[ℝ] W) :
    (⟪u, v⟫_ℂ).im =
      ⟪realPart W u, imaginaryPart W v⟫_ℝ - ⟪imaginaryPart W u, realPart W v⟫_ℝ := by
  rw [complexInnerProductSpace_inner]

end TensorProduct
