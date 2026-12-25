/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
public import TauCeti.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The Hermitian dilation of a bounded operator

A bounded operator `A : E →L[𝕜] F` between Hilbert spaces determines the bounded operator on the
Hilbert direct sum `WithLp 2 (E × F)` with block matrix

`D_A = [[0, A†], [A, 0]]`, `D_A (x, y) = (A† y, A x)`

(`ContinuousLinearMap.hermitianDilation`), which is self-adjoint
(`ContinuousLinearMap.isSelfAdjoint_hermitianDilation`) and squares to the block diagonal operator
`A† A ⊕ A A†` (`ContinuousLinearMap.hermitianDilation_comp_self`). It is the everywhere defined
case of the Hermitian dilation `LinearPMap.hermitianDilation` of a partially defined operator
(`ContinuousLinearMap.toPMap_hermitianDilation`), and in finite dimensions it is the Hermitian
dilation `LinearMap.hermitianDilation` of the linear map `A`
(`ContinuousLinearMap.coe_hermitianDilation`). It is defined in the same way as the direct sum
`A ⊕ A†` followed by the swap of the two summands. With the grading
`1 ⊕ -1` of `E ⊕ F`, which `D_A` anticommutes with, it is the odd operator whose even-to-odd part is
`A`. Atiyah and Singer form the product of two elliptic operators from such dilations.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The *Hermitian dilation* `D_A = [[0, A†], [A, 0]]` of a bounded operator `A` between Hilbert
spaces, the operator `(x, y) ↦ (A† y, A x)` on the `L²` direct sum `WithLp 2 (E × F)`: the direct
sum `A ⊕ A†` followed by the swap of the two summands. -/
def hermitianDilation (A : E →L[𝕜] F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  ((LinearIsometryEquiv.withLpProdComm 2 𝕜 F E).toContinuousLinearEquiv : _ →L[𝕜] _) ∘L
    A.withLpProdMap 2 A.adjoint

/-- The Hermitian dilation sends `(x, y)` to `(A† y, A x)`. -/
@[simp]
theorem hermitianDilation_apply (A : E →L[𝕜] F) (x : WithLp 2 (E × F)) :
    A.hermitianDilation x = WithLp.toLp 2 (A.adjoint x.snd, A x.fst) := by
  simp [hermitianDilation, withLpProdMap_apply, LinearIsometryEquiv.withLpProdComm_apply]

/-- The Hermitian dilation of the zero operator is zero. -/
@[simp]
theorem hermitianDilation_zero : hermitianDilation (0 : E →L[𝕜] F) = 0 := by
  ext x; simp [WithLp.ext_iff]

/-- The Hermitian dilation commutes with negation. -/
@[simp]
theorem hermitianDilation_neg (A : E →L[𝕜] F) :
    hermitianDilation (-A) = -A.hermitianDilation := by
  ext x; simp [WithLp.ext_iff]

/-- The Hermitian dilation is additive. -/
@[simp]
theorem hermitianDilation_add (A B : E →L[𝕜] F) :
    hermitianDilation (A + B) = A.hermitianDilation + B.hermitianDilation := by
  ext x; simp [WithLp.ext_iff]

/-- The Hermitian dilation commutes with subtraction. -/
@[simp]
theorem hermitianDilation_sub (A B : E →L[𝕜] F) :
    hermitianDilation (A - B) = A.hermitianDilation - B.hermitianDilation := by
  ext x; simp [WithLp.ext_iff]

/-- **The Hermitian dilation is self-adjoint.** -/
theorem isSelfAdjoint_hermitianDilation (A : E →L[𝕜] F) : IsSelfAdjoint A.hermitianDilation := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [coe_coe, hermitianDilation_apply, WithLp.prod_inner_apply, adjoint_inner_left,
    adjoint_inner_right]
  exact add_comm _ _

/-- The adjoint of the Hermitian dilation is itself. -/
@[simp]
theorem adjoint_hermitianDilation (A : E →L[𝕜] F) :
    adjoint A.hermitianDilation = A.hermitianDilation :=
  A.isSelfAdjoint_hermitianDilation.adjoint_eq

/-- Squaring the Hermitian dilation yields the two Gram operators `A† A ⊕ A A†` on the diagonal. -/
theorem hermitianDilation_comp_self (A : E →L[𝕜] F) :
    A.hermitianDilation ∘L A.hermitianDilation =
      (A.adjoint ∘L A).withLpProdMap 2 (A ∘L A.adjoint) := by
  ext x
  simp [withLpProdMap_apply]

/-- The Hermitian dilation of a bounded operator `A` is the Hermitian dilation of `A` seen as an
everywhere defined operator. -/
theorem toPMap_hermitianDilation (A : E →L[𝕜] F) :
    (A.hermitianDilation : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)).toPMap ⊤ =
      (A.toPMap ⊤).hermitianDilation := by
  have hadj : (A.toPMap ⊤).adjoint = A.adjoint.toPMap ⊤ :=
    A.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp)
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun z ↦ ?_)
  rw [LinearPMap.mem_graph_hermitianDilation_iff, hadj]
  simp only [LinearPMap.mem_graph_iff, LinearMap.toPMap_domain, eq_comm, WithLp.ext_iff,
    Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd, LinearMap.toPMap_apply, coe_coe,
    hermitianDilation_apply, Subtype.exists, Submodule.mem_top, exists_const, exists_eq_left]
  exact ⟨fun ⟨_, ⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ⟨h₁ ▸ h₄, h₂ ▸ h₃⟩, fun ⟨h₁, h₂⟩ ↦ ⟨z.1, ⟨rfl, rfl⟩, h₂, h₁⟩⟩

/-- In finite dimensions, the Hermitian dilation of a bounded operator `A` is the Hermitian
dilation of the linear map `A`. -/
theorem coe_hermitianDilation [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (A : E →L[𝕜] F) :
    (A.hermitianDilation : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)) =
      (A : E →ₗ[𝕜] F).hermitianDilation := by
  ext x
  simp [ContinuousLinearMap.adjoint_toLinearMap]

end ContinuousLinearMap
