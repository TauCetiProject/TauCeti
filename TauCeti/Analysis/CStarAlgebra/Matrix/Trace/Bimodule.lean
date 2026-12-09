/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.ProductRepresentation
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm
import TauCeti.Analysis.CStarAlgebra.Matrix.Azumaya

/-!
# The bimodule identification `M_k ⊗ M_kᵒᵖ ≅ B(L²(M_k, tr_k))`

For a faithful tracial positive functional `f` on a finite-dimensional unital C⋆-algebra `A`,
the GNS class map `A → L²(A, f)` is a linear bijection
(`PositiveLinearMap.toGNS_bijective_of_finiteDimensional`). Through it, the product
representation `a ⊗ bᵒᵖ ↦ ([c] ↦ [a c b])` of `A ⊗ Aᵐᵒᵖ` is the map
`AlgHom.mulLeftRight ℂ A : A ⊗ Aᵐᵒᵖ → End(A)`, so it is bijective when `AlgHom.mulLeftRight ℂ A`
is bijective, for instance when `A` is Azumaya over `ℂ`
(`PositiveLinearMap.gnsProductNonUnitalStarAlgHom_bijective`).

For `A = M_k` and the normalized trace `tr_k`, `AlgHom.mulLeftRight ℂ M_k` is bijective
(`CStarMatrix.mulLeftRight_bijective`):

* `CStarMatrix.normalizedTraceBimoduleEquiv`: the star isomorphism
  `M_k ⊗ M_kᵒᵖ ≃⋆ₐ[ℂ] B(L²(M_k, tr_k))`, `x ⊗ yᵒᵖ ↦ (z ↦ x z y)`;
* `CStarMatrix.minTensorNorm_eq_norm_normalizedTraceBimoduleEquiv`: it is isometric for the
  minimal C⋆-norm, which is the unique C⋆-norm on `M_k ⊙ M_kᵒᵖ`;
* `CStarMatrix.normalizedTrace_mul_eq_inner_normalizedTraceBimoduleEquiv`: its vector functional
  at the GNS vector `Ω = [1]` is `x ⊗ yᵒᵖ ↦ tr_k(x y)`.

Thus the tracial vector functional `x ⊗ yᵒᵖ ↦ tr_k(x y)` of `M_k ⊗ M_kᵒᵖ` is realised by a faithful
representation on `L²(M_k, tr_k)`.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865; arXiv:math/0304009v2, proof of Theorem 3.1.6.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder TensorProduct
open MulOpposite

namespace CStarMatrix

open PositiveLinearMap

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The bimodule identification** `M_k ⊗ M_kᵒᵖ ≃⋆ₐ[ℂ] B(L²(M_k, tr_k))`: the
product representation `x ⊗ yᵒᵖ ↦ ([z] ↦ [x z y])` of the normalized trace on its GNS space. -/
def normalizedTraceBimoduleEquiv :
    CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ ≃⋆ₐ[ℂ]
      ((normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS →L[ℂ]
        (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS) :=
  StarAlgEquiv.ofBijective
    ((normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductStarAlgHom
      normalizedTrace_mul_comm)
    (by
      rw [coe_gnsProductStarAlgHom]
      exact gnsProductNonUnitalStarAlgHom_bijective _ normalizedTrace_mul_comm
        (fun _ h ↦ normalizedTrace_star_mul_self_eq_zero_iff.1 (by simpa using h))
        (mulLeftRight_bijective ℂ n))

variable {n}

@[simp]
theorem normalizedTraceBimoduleEquiv_apply (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    normalizedTraceBimoduleEquiv n t =
      (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductNonUnitalStarAlgHom
        normalizedTrace_mul_comm t := by
  simp [normalizedTraceBimoduleEquiv]

/-- The bimodule identification sends `x ⊗ yᵒᵖ` to `[z] ↦ [x z y]`. -/
theorem normalizedTraceBimoduleEquiv_tmul_apply_toGNS (x y z : CStarMatrix n n ℂ) :
    normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
        ((normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS z) =
      (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS (x * z * y) := by
  rw [normalizedTraceBimoduleEquiv_apply, gnsProductNonUnitalStarAlgHom_tmul_apply_toGNS]

/-- The bimodule identification is isometric for the minimal C⋆-norm, the unique C⋆-norm on
`M_k ⊙ M_kᵒᵖ`. -/
theorem minTensorNorm_eq_norm_normalizedTraceBimoduleEquiv
    (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    TauCeti.minTensorNorm (CStarMatrix n n ℂ) (CStarMatrix n n ℂ)ᵐᵒᵖ t =
      ‖normalizedTraceBimoduleEquiv n t‖ :=
  TauCeti.minTensorNorm_eq_norm_of_bijective
    (Φ := (normalizedTraceBimoduleEquiv n).toNonUnitalStarAlgHom)
    (normalizedTraceBimoduleEquiv n).bijective t

omit [DecidableEq n] in
/-- The normalized trace's tensor functional is contractive for the minimal C⋆-norm. -/
theorem norm_normalizedTrace_gnsTensorFunctional_le
    (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    ‖(normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsTensorFunctional t‖ ≤
      TauCeti.minTensorNorm (CStarMatrix n n ℂ) (CStarMatrix n n ℂ)ᵐᵒᵖ t := by
  classical
  let f := (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ)
  have hsq : ‖f.gnsVector‖ ^ 2 ≤ 1 := by
    rw [f.norm_gnsVector_sq_eq_opNorm]
    exact opNorm_normalizedTrace_le n
  have hΩ : ‖f.gnsVector‖ ≤ 1 := by nlinarith [norm_nonneg f.gnsVector]
  rw [minTensorNorm_eq_norm_normalizedTraceBimoduleEquiv, f.gnsTensorFunctional_eq_inner
    normalizedTrace_mul_comm, ← normalizedTraceBimoduleEquiv_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul hΩ ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hΩ)) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- The vector functional of the bimodule identification at the GNS vector `Ω = [1]` is
`x ⊗ yᵒᵖ ↦ tr_k(x y)`. -/
theorem normalizedTrace_mul_eq_inner_normalizedTraceBimoduleEquiv (x y : CStarMatrix n n ℂ) :
    normalizedTrace (x * y) =
      ⟪(normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector,
        normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
          (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector⟫_ℂ := by
  rw [normalizedTraceBimoduleEquiv_apply, ← gnsTensorFunctional_eq_inner,
    gnsTensorFunctional_tmul]
  simp

end CStarMatrix
