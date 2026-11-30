/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Matrix
public import TauCeti.Analysis.CStarAlgebra.GNS.ProductRepresentation
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm
import Mathlib.Algebra.Azumaya.Basic

/-!
# The bimodule identification `M_k ⊗ M_kᵒᵖ ≅ B(L²(M_k, tr_k))`

For a faithful tracial positive functional `f` on a finite-dimensional unital C⋆-algebra `A`,
the GNS class map `A → L²(A, f)` is a linear bijection
(`PositiveLinearMap.toGNS_bijective_of_finiteDimensional`). Through it, the product
representation `a ⊗ bᵒᵖ ↦ ([c] ↦ [a c b])` of `A ⊗ Aᵐᵒᵖ` is the map
`AlgHom.mulLeftRight ℂ A : A ⊗ Aᵐᵒᵖ → End(A)`, so it is bijective when `AlgHom.mulLeftRight ℂ A`
is bijective, for instance when `A` is Azumaya over `ℂ`
(`PositiveLinearMap.gnsProductNonUnitalStarAlgHom_bijective`).

For `A = M_k` and the normalized trace `tr_k`, Mathlib's `IsAzumaya.matrix` applies (`k = 0` is
trivial):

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

/-- `x ⊗ yᵒᵖ ↦ (z ↦ x z y)` is a bijection `M_k ⊗ M_kᵒᵖ → End(M_k)`. -/
theorem mulLeftRight_bijective :
    Function.Bijective (AlgHom.mulLeftRight ℂ (CStarMatrix n n ℂ)) := by
  cases isEmpty_or_nonempty n
  · -- `M_0 = 0`, so this is a map between zero spaces.
    have : Subsingleton (CStarMatrix n n ℂ) := ofMatrix.symm.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have := IsAzumaya.matrix ℂ n
    have := IsAzumaya.of_AlgEquiv ℂ _ _ (ofMatrixStarAlgEquiv (n := n) (A := ℂ)).toAlgEquiv
    exact IsAzumaya.AlgHom.mulLeftRight_bij ℂ _

/-- **The bimodule identification** `M_k ⊗ M_kᵒᵖ ≃⋆ₐ[ℂ] B(L²(M_k, tr_k))`: the
product representation `x ⊗ yᵒᵖ ↦ ([z] ↦ [x z y])` of the normalized trace on its GNS space. -/
def normalizedTraceBimoduleEquiv :
    CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ ≃⋆ₐ[ℂ]
      ((normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS →L[ℂ]
        (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS) :=
  StarAlgEquiv.ofBijective
    ((normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductStarAlgHom
      normalizedTraceMap_mul_comm)
    (by
      rw [coe_gnsProductStarAlgHom]
      exact gnsProductNonUnitalStarAlgHom_bijective _ normalizedTraceMap_mul_comm
        (fun _ h ↦ normalizedTrace_star_mul_self_eq_zero_iff.1 (by simpa using h))
        (mulLeftRight_bijective n))

variable {n}

@[simp]
theorem normalizedTraceBimoduleEquiv_apply (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    normalizedTraceBimoduleEquiv n t =
      (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductNonUnitalStarAlgHom
        normalizedTraceMap_mul_comm t := by
  simp [normalizedTraceBimoduleEquiv]

/-- The bimodule identification sends `x ⊗ yᵒᵖ` to `[z] ↦ [x z y]`. -/
theorem normalizedTraceBimoduleEquiv_tmul_apply_toGNS (x y z : CStarMatrix n n ℂ) :
    normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
        ((normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS z) =
      (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS (x * z * y) := by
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

/-- The vector functional of the bimodule identification at the GNS vector `Ω = [1]` is
`x ⊗ yᵒᵖ ↦ tr_k(x y)`. -/
theorem normalizedTrace_mul_eq_inner_normalizedTraceBimoduleEquiv (x y : CStarMatrix n n ℂ) :
    normalizedTrace (x * y) =
      ⟪(normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector,
        normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
          (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector⟫_ℂ := by
  rw [normalizedTraceBimoduleEquiv_apply, ← gnsTensorFunctional_eq_inner,
    gnsTensorFunctional_tmul]
  simp

end CStarMatrix
