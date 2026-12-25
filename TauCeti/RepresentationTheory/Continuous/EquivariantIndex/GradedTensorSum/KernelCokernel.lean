/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GradedTensorSum
public import TauCeti.RepresentationTheory.Continuous.GraphSpace.Cokernel
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange

/-!
# The kernel and cokernel of the external product block, equivariantly

Let `A : V₀ → V₁` be a closed densely defined operator with closed range commuting with unitary
representations `π₀` and `π₁` of a group `G`, and `B : W₀ → W₁` one commuting with unitary
representations `ρ₀` and `ρ₁` of a group `H`, such that the Hermitian dilations
`D_A = [[0, A†], [A, 0]]` and `D_B` have finite-dimensional kernels and Hilbert bases of
eigenvectors. The external product block

`K₀ = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] : (V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁) → (V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)`

(`HilbertBasis.externalProductBlock`) commutes with the external tensor products of these
representations. This file identifies its kernel and cokernel, as representations of `G × H`:

`ker K₀ ≅ (ker A ⊠ ker B) ⊕ (coker A ⊠ coker B)` and
`coker K₀ ≅ (coker A ⊠ ker B) ⊕ (ker A ⊠ coker B)`.

The difference of the right-hand sides in the representation ring is `ind_G A ⊠ ind_H B`, so these
equivalences refine the product formula for the equivariant index
(`HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`)
from classes to representations.

The statements are for an operator `K = U' K₀ U⁻¹`, where the unitaries `U` and `U'` carry the
external tensor product representations to others, such as those on the `L²` sections of external
tensor products of bundles. The cokernel of `A` is `V₁ ⧸ range A` with the action induced by `π₁`,
which is the cokernel representation of `A` as an intertwining map on its graph space
(`LinearPMap.graphSndIntertwiningMap`); likewise for `B` and `K`.

The kernels of `K` and `K†` are the even and odd parts of the kernel of the graded tensor sum
`D_A ⊗ 1 + Γ ⊗ D_B` (`LinearPMap.kerEquivKerInfEigenspaceOne`,
`LinearPMap.kerAdjointEquivKerInfEigenspaceNegOne`), which are sums of tensor products of `ker A`,
`ker B`, `ker A†` and `ker B†` (`HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation`,
`HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation`). Cokernels enter through the
equivalences `coker A ≅ ker A†` (`LinearPMap.cokerRepresentationGraphSndEquiv`). In the formula for
the cokernel of `K` no choice of representatives is involved: `([v] ⊗ y, x ⊗ [w])` corresponds to
the class of `U' (v ⊗ y, x ⊗ w)` for all `v ∈ V₁` and `w ∈ W₁`, because
`K₀ (p ⊗ y, 0) = (A p ⊗ y, 0)` and `K₀ (x ⊗ q, 0) = (0, x ⊗ B q)` when `A x = 0` and `B y = 0`.

A cokernel has only a quotient norm, while `ContRepresentation.externalTensor` is defined on inner
product spaces. The equivalences are therefore stated for the underlying algebraic representations
(`Representation.externalTensor`). All the spaces are finite-dimensional, so no information about
continuity is lost (`ContRepresentation.equivOfEquiv`).

## Main declarations

* `HilbertBasis.externalProductBlockKerEquivTensorKerAdjoint`,
  `HilbertBasis.externalProductBlockKerAdjointEquiv`:
  `ker K ≅ (ker A ⊠ ker B) ⊕ (ker A† ⊠ ker B†)` and `ker K† ≅ (ker A† ⊠ ker B) ⊕ (ker A ⊠ ker B†)`.
* `HilbertBasis.externalProductBlockKerEquiv`:
  `ker K ≅ (ker A ⊠ ker B) ⊕ (coker A ⊠ coker B)`.
* `HilbertBasis.externalProductBlockCokerEquiv`:
  `coker K ≅ (coker A ⊠ ker B) ⊕ (ker A ⊠ coker B)`.
* `HilbertBasis.externalProductBlockCokerEquiv_apply_tmul`: the formula for the last equivalence on
  classes of arbitrary vectors.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the kernel and cokernel of the product of a `G`-equivariant and an `H`-equivariant
  elliptic operator).
-/

public section

open ContRepresentation LinearPMap Module Module.End TauCeti TensorProduct UniformSpace
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 G H V₀ V₁ W₀ W₁ X₀ X₁ : Type*} [RCLike 𝕜] [Group G] [Group H]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  [NormedAddCommGroup X₀] [InnerProductSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [InnerProductSpace 𝕜 X₁] [CompleteSpace X₁]
  {π₀ : ContRepresentation 𝕜 G V₀} {π₁ : ContRepresentation 𝕜 G V₁}
  {ρ₀ : ContRepresentation 𝕜 H W₀} {ρ₁ : ContRepresentation 𝕜 H W₁}
  {σ : ContRepresentation 𝕜 (G × H) X₀} {τ : ContRepresentation 𝕜 (G × H) X₁}
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁} {K : X₀ →ₗ.[𝕜] X₁} {lam : ι → ℝ} {mu : κ → ℝ}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
  (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed)
  (hBd : Dense (B.domain : Set W₀))
  (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
    A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
  (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
    B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
  (hAπ : A.IsEquivariant π₀ π₁) (hBρ : B.IsEquivariant ρ₀ ρ₁) (hπ₀u : π₀.IsUnitary)
  (hπ₁u : π₁.IsUnitary) (hρ₀u : ρ₀.IsUnitary) (hρ₁u : ρ₁.IsUnitary)
  (U : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₀)
  (U' : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₁)
  (hU : ∀ g x, U (((π₀.externalTensorCompletion ρ₀).withLpProd 2
    (π₁.externalTensorCompletion ρ₁)) g x) = σ g (U x))
  (hU' : ∀ g y, U' (((π₁.externalTensorCompletion ρ₀).withLpProd 2
    (π₀.externalTensorCompletion ρ₁)) g y) = τ g (U' y))
  (hKeq : K = (b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
    U'.toContinuousLinearEquiv.toLinearEquiv)

/-! ### Kernels of the block and of its adjoint -/

section Harmonic

omit [CompleteSpace V₁] [CompleteSpace W₁] [CompleteSpace X₀] [CompleteSpace X₁] in
include hAd hBd hb hc hKeq in
/-- `K` is read from the graded tensor sum through the splitting into the even and odd parts,
followed by `U ⊕ U'`. -/
private theorem mem_graph_iff_mem_graph_gradedTensorSum (x : X₀) (y : X₁) :
    (x, y) ∈ K.graph ↔
      (((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).trans
          (LinearIsometryEquiv.withLpProdCongr 2 U U')).symm (WithLp.toLp 2 (x, 0)),
        ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).trans
          (LinearIsometryEquiv.withLpProdCongr 2 U U')).symm (WithLp.toLp 2 (0, y))) ∈
        (b.gradedTensorSum c lam mu ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 V₁))).graph :=
  hKeq ▸ mem_graph_arrowCongr_externalProductBlock_iff U U'
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc) x y

variable [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker]

/-- The kernel of the external product block, as a vector space. -/
private noncomputable def kerLinearEquiv :
    ((A.ker ⊗[𝕜] B.ker) × (A†.ker ⊗[𝕜] B†.ker)) ≃ₗ[𝕜] K.ker :=
  (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc).trans
    (kerEquivKerInfEigenspaceOne
      (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc)
      (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg
        evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg U U')
      (mem_graph_iff_mem_graph_gradedTensorSum hAd hBd hb hc U U' hKeq)
      (isSelfAdjoint_gradedTensorSum_of_hermitianDilation hAd hb)).symm

/-- The kernel of the adjoint of the external product block, as a vector space. -/
private noncomputable def kerAdjointLinearEquiv :
    ((A†.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B†.ker)) ≃ₗ[𝕜] K†.ker :=
  (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc).trans
    (kerAdjointEquivKerInfEigenspaceNegOne
      (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc)
      (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg
        evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg U U')
      (mem_graph_iff_mem_graph_gradedTensorSum hAd hBd hb hc U U' hKeq)
      (isSelfAdjoint_gradedTensorSum_of_hermitianDilation hAd hb)).symm

/-- The kernel equivalence sends `z` to the first component of the image of the corresponding vector
of the kernel of the graded tensor sum under the splitting into even and odd parts followed by
`U ⊕ U'`. -/
private theorem coe_kerLinearEquiv_apply (z : (A.ker ⊗[𝕜] B.ker) × (A†.ker ⊗[𝕜] B†.ker)) :
    (kerLinearEquiv hA hAd hB hBd hb hc U U' hKeq z : X₀) =
      (((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).trans
          (LinearIsometryEquiv.withLpProdCongr 2 U U'))
        (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc z :
          Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))).fst := by
  -- By definition `kerLinearEquiv = e₁.trans e₂.symm`, for `e₁` the even kernel equivalence and
  -- `e₂ = LinearPMap.kerEquivKerInfEigenspaceOne`, so `e₂ (kerLinearEquiv z) = e₁ z`.
  have h := congrArg Subtype.val
    ((LinearEquiv.symm_apply_eq _).1 (rfl : _ = kerLinearEquiv hA hAd hB hBd hb hc U U' hKeq z))
  -- `e₂` sends `k ∈ ker K` to `(U ⊕ U')⁻¹ (k, 0)`.
  rw [coe_kerEquivKerInfEigenspaceOne_apply, eq_comm, LinearIsometryEquiv.symm_apply_eq] at h
  exact congrArg WithLp.fst h

/-- The adjoint kernel equivalence sends `z` to the second component of the image of the
corresponding vector of the kernel of the graded tensor sum under the splitting into even and odd
parts followed by `U ⊕ U'`. -/
private theorem coe_kerAdjointLinearEquiv_apply
    (z : (A†.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B†.ker)) :
    (kerAdjointLinearEquiv hA hAd hB hBd hb hc U U' hKeq z : X₁) =
      (((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).trans
          (LinearIsometryEquiv.withLpProdCongr 2 U U'))
        (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc z :
          Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))).snd := by
  -- By definition `kerAdjointLinearEquiv = e₁.trans e₂.symm`, for `e₁` the odd kernel equivalence
  -- and `e₂ = LinearPMap.kerAdjointEquivKerInfEigenspaceNegOne`, so
  -- `e₂ (kerAdjointLinearEquiv z) = e₁ z`.
  have h := congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).1
    (rfl : _ = kerAdjointLinearEquiv hA hAd hB hBd hb hc U U' hKeq z))
  -- `e₂` sends `k ∈ ker K†` to `(U ⊕ U')⁻¹ (0, k)`.
  rw [coe_kerAdjointEquivKerInfEigenspaceNegOne_apply, eq_comm,
    LinearIsometryEquiv.symm_apply_eq] at h
  exact congrArg WithLp.snd h

/-- The kernel equivalence sends `(x ⊗ y, x' ⊗ y')` to `U (x ⊗ y, x' ⊗ y')`. -/
private theorem coe_kerLinearEquiv_apply_tmul (x : A.ker) (y : B.ker) (x' : A†.ker) (y' : B†.ker) :
    (kerLinearEquiv hA hAd hB hBd hb hc U U' hKeq (x ⊗ₜ y, x' ⊗ₜ y') : X₀) =
      U (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
        (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁)))) := by
  rw [coe_kerLinearEquiv_apply, coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul]
  simp [← WithLp.toLp_add]

/-- The kernel equivalence sends `(x ⊗ y, 0)` to `U (x ⊗ y, 0)`. -/
private theorem coe_kerLinearEquiv_apply_tmul_zero (x : A.ker) (y : B.ker) :
    (kerLinearEquiv hA hAd hB hBd hb hc U U' hKeq (x ⊗ₜ y, 0) : X₀) =
      U (WithLp.toLp 2
        ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)), 0)) := by
  rw [coe_kerLinearEquiv_apply, coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul_zero]
  simp

/-- The kernel equivalence sends `(0, x' ⊗ y')` to `U (0, x' ⊗ y')`. -/
private theorem coe_kerLinearEquiv_apply_zero_tmul (x' : A†.ker) (y' : B†.ker) :
    (kerLinearEquiv hA hAd hB hBd hb hc U U' hKeq (0, x' ⊗ₜ y') : X₀) =
      U (WithLp.toLp 2
        (0, (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁)))) := by
  rw [coe_kerLinearEquiv_apply, coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_zero_tmul]
  simp

/-- The adjoint kernel equivalence sends `(x' ⊗ y, x ⊗ y')` to `U' (x' ⊗ y, x ⊗ y')`. -/
private theorem coe_kerAdjointLinearEquiv_apply_tmul (x' : A†.ker) (y : B.ker) (x : A.ker)
    (y' : B†.ker) :
    (kerAdjointLinearEquiv hA hAd hB hBd hb hc U U' hKeq (x' ⊗ₜ y, x ⊗ₜ y') : X₁) =
      U' (WithLp.toLp 2 ((((x' : V₁) ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) := by
  rw [coe_kerAdjointLinearEquiv_apply, coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul]
  simp [← WithLp.toLp_add]

/-- The adjoint kernel equivalence sends `(x' ⊗ y, 0)` to `U' (x' ⊗ y, 0)`. -/
private theorem coe_kerAdjointLinearEquiv_apply_tmul_zero (x' : A†.ker) (y : B.ker) :
    (kerAdjointLinearEquiv hA hAd hB hBd hb hc U U' hKeq (x' ⊗ₜ y, 0) : X₁) =
      U' (WithLp.toLp 2 ((((x' : V₁) ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        0)) := by
  rw [coe_kerAdjointLinearEquiv_apply,
    coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul_zero]
  simp

/-- The adjoint kernel equivalence sends `(0, x ⊗ y')` to `U' (0, x ⊗ y')`. -/
private theorem coe_kerAdjointLinearEquiv_apply_zero_tmul (x : A.ker) (y' : B†.ker) :
    (kerAdjointLinearEquiv hA hAd hB hBd hb hc U U' hKeq (0, x ⊗ₜ y') : X₁) =
      U' (WithLp.toLp 2 (0,
        (((x : V₀) ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) := by
  rw [coe_kerAdjointLinearEquiv_apply,
    coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_zero_tmul]
  simp

/-- **The kernel of the external product block, through kernels of adjoints.** For an equivariant
transport `K = U' K₀ U⁻¹` of the external product block `K₀` of `A` and `B`,

`ker K ≅ (ker A ⊠ ker B) ⊕ (ker A† ⊠ ker B†)`

as representations of `G × H`. -/
noncomputable def externalProductBlockKerEquivTensorKerAdjoint (hK : K.IsEquivariant σ τ) :
    Representation.Equiv
      ((hAπ.kerRepresentation.toRepresentation.externalTensor
          hBρ.kerRepresentation.toRepresentation).prod
        ((hAπ.adjoint hAd hπ₀u hπ₁u).kerRepresentation.toRepresentation.externalTensor
          (hBρ.adjoint hBd hρ₀u hρ₁u).kerRepresentation.toRepresentation))
      hK.kerRepresentation.toRepresentation :=
  .mk (kerLinearEquiv hA hAd hB hBd hb hc U U' hKeq) fun g ↦ by
    -- Both sides are linear, so it is enough to compare them on pure tensors in each summand.
    refine LinearMap.prod_ext (TensorProduct.ext' fun x y ↦ Subtype.ext ?_)
      (TensorProduct.ext' fun x' y' ↦ Subtype.ext ?_)
    · simp [coe_kerLinearEquiv_apply_tmul_zero, toMonoidHom_apply, ← hU]
    · simp [coe_kerLinearEquiv_apply_zero_tmul, toMonoidHom_apply, ← hU]

/-- `HilbertBasis.externalProductBlockKerEquivTensorKerAdjoint` sends `(x ⊗ y, x' ⊗ y')` to
`U (x ⊗ y, x' ⊗ y')`. -/
@[simp]
theorem coe_externalProductBlockKerEquivTensorKerAdjoint_apply_tmul (hK : K.IsEquivariant σ τ)
    (x : A.ker) (y : B.ker) (x' : A†.ker) (y' : B†.ker) :
    (externalProductBlockKerEquivTensorKerAdjoint hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u
        U U' hU hKeq hK (x ⊗ₜ y, x' ⊗ₜ y') : X₀) =
      U (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
        (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁)))) :=
  coe_kerLinearEquiv_apply_tmul hA hAd hB hBd hb hc U U' hKeq x y x' y'

/-- **The kernel of the adjoint of the external product block, through kernels of adjoints.** For a
transport `K = U' K₀ U⁻¹` of the external product block `K₀` of `A` and `B` with equivariant
adjoint,

`ker K† ≅ (ker A† ⊠ ker B) ⊕ (ker A ⊠ ker B†)`

as representations of `G × H`. -/
noncomputable def externalProductBlockKerAdjointEquiv (hK : K†.IsEquivariant τ σ) :
    Representation.Equiv
      (((hAπ.adjoint hAd hπ₀u hπ₁u).kerRepresentation.toRepresentation.externalTensor
          hBρ.kerRepresentation.toRepresentation).prod
        (hAπ.kerRepresentation.toRepresentation.externalTensor
          (hBρ.adjoint hBd hρ₀u hρ₁u).kerRepresentation.toRepresentation))
      hK.kerRepresentation.toRepresentation :=
  .mk (kerAdjointLinearEquiv hA hAd hB hBd hb hc U U' hKeq) fun g ↦ by
    -- Both sides are linear, so it is enough to compare them on pure tensors in each summand.
    refine LinearMap.prod_ext (TensorProduct.ext' fun x' y ↦ Subtype.ext ?_)
      (TensorProduct.ext' fun x y' ↦ Subtype.ext ?_)
    · simp [coe_kerAdjointLinearEquiv_apply_tmul_zero, toMonoidHom_apply, ← hU']
    · simp [coe_kerAdjointLinearEquiv_apply_zero_tmul, toMonoidHom_apply, ← hU']

/-- `HilbertBasis.externalProductBlockKerAdjointEquiv` sends `(x' ⊗ y, x ⊗ y')` to
`U' (x' ⊗ y, x ⊗ y')`. -/
@[simp]
theorem coe_externalProductBlockKerAdjointEquiv_apply_tmul (hK : K†.IsEquivariant τ σ)
    (x' : A†.ker) (y : B.ker) (x : A.ker) (y' : B†.ker) :
    (externalProductBlockKerAdjointEquiv hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u U U' hU'
        hKeq hK (x' ⊗ₜ y, x ⊗ₜ y') : X₁) =
      U' (WithLp.toLp 2 ((((x' : V₁) ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) :=
  coe_kerAdjointLinearEquiv_apply_tmul hA hAd hB hBd hb hc U U' hKeq x' y x y'

end Harmonic

/-! ### Kernel and cokernel through cokernels -/

section Cokernel

variable (hRA : _root_.IsClosed (LinearMap.range A.toFun : Set V₁))
  (hRB : _root_.IsClosed (LinearMap.range B.toFun : Set W₁))

variable [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker]

/-- **The kernel of the external product block.** For an equivariant transport `K = U' K₀ U⁻¹` of
the external product block `K₀` of `A` and `B`, which have closed range,

`ker K ≅ (ker A ⊠ ker B) ⊕ (coker A ⊠ coker B)`

as representations of `G × H`, where the cokernels are those of `A` and `B` as intertwining maps on
their graph spaces. -/
noncomputable def externalProductBlockKerEquiv (hK : K.IsEquivariant σ τ) :
    Representation.Equiv
      ((hAπ.kerRepresentation.toRepresentation.externalTensor
          hBρ.kerRepresentation.toRepresentation).prod
        ((graphSndIntertwiningMap hAπ).cokerRepresentation.toRepresentation.externalTensor
          (graphSndIntertwiningMap hBρ).cokerRepresentation.toRepresentation))
      hK.kerRepresentation.toRepresentation :=
  (((Representation.Equiv.refl _).externalTensor (.refl _)).prodCongr
    (.externalTensor
      (cokerRepresentationGraphSndEquiv hAπ hA hAd hπ₀u hπ₁u hRA).toRepresentationEquiv
      (cokerRepresentationGraphSndEquiv hBρ hB hBd hρ₀u hρ₁u hRB).toRepresentationEquiv)).trans
    (externalProductBlockKerEquivTensorKerAdjoint hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u
      U U' hU hKeq hK)

/-- `HilbertBasis.externalProductBlockKerEquiv` sends `(x ⊗ y, [x'] ⊗ [y'])`, for `x' ∈ ker A†`
and `y' ∈ ker B†`, to `U (x ⊗ y, x' ⊗ y')`. -/
@[simp]
theorem coe_externalProductBlockKerEquiv_apply_tmul (hK : K.IsEquivariant σ τ) (x : A.ker)
    (y : B.ker) (x' : A†.ker) (y' : B†.ker) :
    (externalProductBlockKerEquiv hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u U U' hU
        hKeq hRA hRB hK
        (x ⊗ₜ y, Submodule.Quotient.mk (x' : V₁) ⊗ₜ Submodule.Quotient.mk (y' : W₁)) : X₀) =
      U (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
        (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁)))) := by
  simp [externalProductBlockKerEquiv]

/-- **The cokernel of the external product block.** For an equivariant transport `K = U' K₀ U⁻¹` of
the external product block `K₀` of `A` and `B`, all three operators having closed range,

`coker K ≅ (coker A ⊠ ker B) ⊕ (ker A ⊠ coker B)`

as representations of `G × H`, where the cokernels are those of `K`, `A` and `B` as intertwining
maps on their graph spaces. -/
noncomputable def externalProductBlockCokerEquiv (hK : K.IsEquivariant σ τ)
    (hRK : _root_.IsClosed (LinearMap.range K.toFun : Set X₁)) :
    Representation.Equiv
      (((graphSndIntertwiningMap hAπ).cokerRepresentation.toRepresentation.externalTensor
          hBρ.kerRepresentation.toRepresentation).prod
        (hAπ.kerRepresentation.toRepresentation.externalTensor
          (graphSndIntertwiningMap hBρ).cokerRepresentation.toRepresentation))
      (graphSndIntertwiningMap hK).cokerRepresentation.toRepresentation :=
  have hΓb := eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb
  have hΓc := eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc
  have hcd : K.IsClosed ∧ Dense (K.domain : Set X₀) := hKeq ▸
    ⟨(isClosed_externalProductBlock hΓb hΓc).arrowCongr U.toContinuousLinearEquiv
      U'.toContinuousLinearEquiv,
    (dense_arrowCongr_domain_iff U.toContinuousLinearEquiv _).2
      (dense_externalProductBlock_domain hΓb hΓc)⟩
  have hσu := ((hπ₀u.externalTensorCompletion hρ₀u).withLpProd
    (hπ₁u.externalTensorCompletion hρ₁u)).of_linearIsometryEquiv_apply_eq U hU
  have hτu := ((hπ₁u.externalTensorCompletion hρ₀u).withLpProd
    (hπ₀u.externalTensorCompletion hρ₁u)).of_linearIsometryEquiv_apply_eq U' hU'
  (((Representation.Equiv.externalTensor
        (cokerRepresentationGraphSndEquiv hAπ hA hAd hπ₀u hπ₁u hRA).toRepresentationEquiv
        (.refl _)).prodCongr
      ((Representation.Equiv.refl _).externalTensor
        (cokerRepresentationGraphSndEquiv hBρ hB hBd hρ₀u hρ₁u hRB).toRepresentationEquiv)).trans
    (externalProductBlockKerAdjointEquiv hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u U U' hU'
      hKeq (hK.adjoint hcd.2 hσu hτu))).trans
    (cokerRepresentationGraphSndEquiv hK hcd.1 hcd.2 hσu hτu hRK).symm.toRepresentationEquiv

/-- The case of `HilbertBasis.externalProductBlockCokerEquiv_apply_tmul` for representatives in
`ker A†` and `ker B†`. -/
private theorem externalProductBlockCokerEquiv_apply_tmul_coe (hK : K.IsEquivariant σ τ)
    (hRK : _root_.IsClosed (LinearMap.range K.toFun : Set X₁)) (v : A†.ker) (y : B.ker)
    (x : A.ker) (w : B†.ker) :
    externalProductBlockCokerEquiv hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u U U' hU hU'
        hKeq hRA hRB hK hRK
        (Submodule.Quotient.mk (v : V₁) ⊗ₜ y, x ⊗ₜ Submodule.Quotient.mk (w : W₁)) =
      Submodule.Quotient.mk (U' (WithLp.toLp 2
        ((((v : V₁) ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
          (((x : V₀) ⊗ₜ[𝕜] (w : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁))))) := by
  simp [externalProductBlockCokerEquiv]

omit [CompleteSpace V₁] [CompleteSpace W₁] [CompleteSpace X₀] [CompleteSpace X₁]
  [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker] in
include hAd hBd hb hc hKeq in
/-- `K` takes the value `U' (A p ⊗ y, x ⊗ B q)`, for `x ∈ ker A` and `y ∈ ker B`. -/
private theorem mem_range_of_eq_arrowCongr_externalProductBlock (p : A.domain) (y : B.ker)
    (x : A.ker) (q : B.domain) :
    U' (WithLp.toLp 2 (((A p ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
      (((x : V₀) ⊗ₜ[𝕜] B q : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      LinearMap.range K.toFun := by
  subst hKeq
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl, hAx⟩ := mem_ker_iff.1 hx
  obtain ⟨y, rfl, hBy⟩ := mem_ker_iff.1 hy
  -- `K₀ (p ⊗ y, 0) = (A p ⊗ y, 0)` and `K₀ (x ⊗ q, 0) = (0, x ⊗ B q)`, since `A x = 0`, `B y = 0`.
  have h := (b.externalProductBlock c lam mu).graph.add_mem
    (mem_graph_externalProductBlock hAd hb hBd hc p y 0 0)
    (mem_graph_externalProductBlock hAd hb hBd hc x q 0 0)
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ (b.externalProductBlock c lam mu).graph,
      r.2 = WithLp.toLp 2 (((A p ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] B q : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁))) :=
    ⟨_, h, by simp [hAx, hBy, ← WithLp.toLp_add]⟩
  exact mem_range_iff.2 ⟨U r.1, mem_graph_arrowCongr_iff.2 (by simpa [← hr'] using hr)⟩

/-- `HilbertBasis.externalProductBlockCokerEquiv` sends `([v] ⊗ y, x ⊗ [w])`, for `x ∈ ker A`,
`y ∈ ker B` and arbitrary `v` and `w`, to the class of `U' (v ⊗ y, x ⊗ w)`. -/
@[simp]
theorem externalProductBlockCokerEquiv_apply_tmul (hK : K.IsEquivariant σ τ)
    (hRK : _root_.IsClosed (LinearMap.range K.toFun : Set X₁)) (v : V₁) (y : B.ker) (x : A.ker)
    (w : W₁) :
    externalProductBlockCokerEquiv hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u U U' hU hU'
        hKeq hRA hRB hK hRK (Submodule.Quotient.mk v ⊗ₜ y, x ⊗ₜ Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (U' (WithLp.toLp 2
        (((v ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
          (((x : V₀) ⊗ₜ[𝕜] w : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁))))) := by
  obtain ⟨p, v, rfl⟩ := exists_apply_add_coe_ker_adjoint_eq hAd hRA v
  obtain ⟨q, w, rfl⟩ := exists_apply_add_coe_ker_adjoint_eq hBd hRB w
  rw [quotientMk_apply_add hAπ, quotientMk_apply_add hBρ,
    externalProductBlockCokerEquiv_apply_tmul_coe]
  -- The two representatives differ by `U' (A p ⊗ y, x ⊗ B q)`, a value of `K`.
  have hK₀ : U' (WithLp.toLp 2
      ((((A p + v : V₁) ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] (B q + w : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) -
      U' (WithLp.toLp 2 ((((v : V₁) ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] (w : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) ∈
      LinearMap.range K.toFun := by
    convert mem_range_of_eq_arrowCongr_externalProductBlock hAd hBd hb hc U U' hKeq p y x q
      using 1
    simp [← _root_.map_sub, ← WithLp.toLp_sub, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Completion.coe_add]
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  rwa [toContinuousLinearMap_graphSndIntertwiningMap, range_graphSnd]

end Cokernel

end HilbertBasis
