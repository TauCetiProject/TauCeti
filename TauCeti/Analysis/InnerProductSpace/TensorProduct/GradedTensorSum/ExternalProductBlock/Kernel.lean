/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.ExternalProductBlock
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Kernel
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Index

/-!
# The kernels of the external product block and of its adjoint

Let `A : V₀ →ₗ.[𝕜] V₁` and `B : W₀ →ₗ.[𝕜] W₁` be closed densely defined operators between Hilbert
spaces whose Hermitian dilations have eigenbases `b` and `c` and finite-dimensional kernels. Their
external product block

`K = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] :
  (V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁) → (V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)`

(`HilbertBasis.externalProductBlock`) is the even-to-odd block of the graded tensor sum of the two
dilations, so its kernel and that of `K†` are the even and odd parts of the kernel of the graded
tensor sum. This file identifies them with

`ker K ≃ (ker A ⊗ ker B) ⊕ (ker A† ⊗ ker B†)`, `ker K† ≃ (ker A† ⊗ ker B) ⊕ (ker A ⊗ ker B†)`.

The statements allow the source and the target of `K` to be transported along unitaries `U` and
`U'`, as when the completed tensor products are realized as spaces of `L²` sections.

## Main results

* `HilbertBasis.kerArrowCongrExternalProductBlockEquiv`: the kernel of `U' K U⁻¹` is
  `(ker A ⊗ ker B) × (ker A† ⊗ ker B†)`, with `U (x ⊗ y, x' ⊗ y')` corresponding to
  `(x ⊗ y, x' ⊗ y')`.
* `HilbertBasis.kerAdjointArrowCongrExternalProductBlockEquiv`: the kernel of the adjoint of
  `U' K U⁻¹` is `(ker A† ⊗ ker B) × (ker A ⊗ ker B†)`, with `U' (x' ⊗ y, x ⊗ y')` corresponding to
  `(x' ⊗ y, x ⊗ y')`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, pp. 526–530.
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁} {lam : ι → ℝ} {mu : κ → ℝ}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
  {X₀ X₁ : Type*} [NormedAddCommGroup X₀] [InnerProductSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [InnerProductSpace 𝕜 X₁] [CompleteSpace X₁]
  (U : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₀)
  (U' : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₁)
  (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed)
  (hBd : Dense (B.domain : Set W₀))
  (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
    A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
  (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
    B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
  [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker]

/-- **The kernel of the external product block.** Let `A` and `B` be closed densely defined
operators whose Hermitian dilations have eigenbases `b` and `c` and finite-dimensional kernels.
The kernel of their external product block `K`, transported along unitaries `U` and `U'` of its
source and target, is `(ker A ⊗ ker B) × (ker A† ⊗ ker B†)`, through the inclusions of the kernels
(`HilbertBasis.coe_kerArrowCongrExternalProductBlockEquiv_symm_apply`). -/
def kerArrowCongrExternalProductBlockEquiv :
    ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv).ker ≃ₗ[𝕜]
      ((A.ker ⊗[𝕜] B.ker) × (A†.ker ⊗[𝕜] B†.ker)) :=
  ((gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc).trans
    (kerEquivKerInfEigenspaceOne
      (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))
      (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg
        evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg U U')
      (mem_graph_arrowCongr_externalProductBlock_iff U U'
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))
      (isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb))).symm).symm

/-- The inverse of `HilbertBasis.kerArrowCongrExternalProductBlockEquiv` sends
`(x ⊗ y, x' ⊗ y')` to `U (x ⊗ y, x' ⊗ y')`. -/
private theorem coe_kerArrowCongrExternalProductBlockEquiv_symm_apply_tmul (x : A.ker) (y : B.ker)
    (x' : A†.ker) (y' : B†.ker) :
    ((kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm
        (x ⊗ₜ y, x' ⊗ₜ y') : X₀) =
      U (WithLp.toLp 2 ((((x : V₀) ⊗ₜ[𝕜] (y : W₀) : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
        (((x' : V₁) ⊗ₜ[𝕜] (y' : W₁) : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁)))) := by
  set z := (kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm
    (x ⊗ₜ y, x' ⊗ₜ y') with hz
  rw [kerArrowCongrExternalProductBlockEquiv, LinearEquiv.symm_symm] at hz
  -- `trans` instead of `rw`: rewriting `h` would compare the kernel types of the two lemmas again,
  -- which is slow.
  have h := (coe_kerEquivKerInfEigenspaceOne_apply _ _ _ _ z).symm.trans
    ((congrArg Subtype.val ((LinearEquiv.eq_symm_apply _).1 hz)).trans
      (coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul hA hAd hB hBd hb hc x y x' y'))
  rw [LinearIsometryEquiv.symm_apply_eq] at h
  simpa [← WithLp.toLp_add] using congrArg WithLp.fst h

/-- The inverse of `HilbertBasis.kerArrowCongrExternalProductBlockEquiv` sends `p` to `U` of the
pair of the images of `p.1` and `p.2` under the inclusions of the kernels. -/
@[simp]
theorem coe_kerArrowCongrExternalProductBlockEquiv_symm_apply
    (p : (A.ker ⊗[𝕜] B.ker) × (A†.ker ⊗[𝕜] B†.ker)) :
    ((kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm p : X₀) =
      U (WithLp.toLp 2
        (((TensorProduct.map A.ker.subtype B.ker.subtype p.1 : V₀ ⊗[𝕜] W₀) :
            Completion (V₀ ⊗[𝕜] W₀)),
          ((TensorProduct.map A†.ker.subtype B†.ker.subtype p.2 : V₁ ⊗[𝕜] W₁) :
            Completion (V₁ ⊗[𝕜] W₁)))) := by
  -- Both sides are linear in `p`, and they agree on pairs with one pure tensor and one zero.
  have h : (Submodule.subtype _).comp
      (kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm.toLinearMap =
    U.toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 𝕜 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁))).symm.toLinearMap
        ∘ₗ ((Completion.toComplₗᵢ.toLinearMap ∘ₗ
            TensorProduct.map A.ker.subtype B.ker.subtype).prodMap
          (Completion.toComplₗᵢ.toLinearMap ∘ₗ
            TensorProduct.map A†.ker.subtype B†.ker.subtype)) := by
    ext x y
    · simpa using coe_kerArrowCongrExternalProductBlockEquiv_symm_apply_tmul U U' hA hAd hB hBd
        hb hc x y 0 0
    · simpa using coe_kerArrowCongrExternalProductBlockEquiv_symm_apply_tmul U U' hA hAd hB hBd
        hb hc 0 0 x y
  simpa using congr($h p)

/-- `HilbertBasis.kerArrowCongrExternalProductBlockEquiv` sends `z` to a pair whose first component
includes into the first component of `U⁻¹ z`. -/
@[simp]
theorem coe_map_subtype_kerArrowCongrExternalProductBlockEquiv_apply_fst
    (z : ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv).ker) :
    ((TensorProduct.map A.ker.subtype B.ker.subtype
        (kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc z).1 : V₀ ⊗[𝕜] W₀) :
      Completion (V₀ ⊗[𝕜] W₀)) = (U.symm z).fst := by
  obtain ⟨p, rfl⟩ :=
    (kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm.surjective z
  simp

/-- `HilbertBasis.kerArrowCongrExternalProductBlockEquiv` sends `z` to a pair whose second
component includes into the second component of `U⁻¹ z`. -/
@[simp]
theorem coe_map_subtype_kerArrowCongrExternalProductBlockEquiv_apply_snd
    (z : ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv).ker) :
    ((TensorProduct.map A†.ker.subtype B†.ker.subtype
        (kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc z).2 : V₁ ⊗[𝕜] W₁) :
      Completion (V₁ ⊗[𝕜] W₁)) = (U.symm z).snd := by
  obtain ⟨p, rfl⟩ :=
    (kerArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm.surjective z
  simp

/-- **The kernel of the adjoint of the external product block.** Under the hypotheses of
`HilbertBasis.kerArrowCongrExternalProductBlockEquiv`, the kernel of the adjoint of the external
product block `K`, transported along unitaries `U` and `U'` of its source and target, is
`(ker A† ⊗ ker B) × (ker A ⊗ ker B†)`, through the inclusions of the kernels
(`HilbertBasis.coe_kerAdjointArrowCongrExternalProductBlockEquiv_symm_apply`). -/
def kerAdjointArrowCongrExternalProductBlockEquiv :
    ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv)†.ker ≃ₗ[𝕜]
      ((A†.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B†.ker)) :=
  ((gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc).trans
    (kerAdjointEquivKerInfEigenspaceNegOne
      (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))
      (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg
        evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg U U')
      (mem_graph_arrowCongr_externalProductBlock_iff U U'
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))
      (isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb))).symm).symm

/-- The inverse of `HilbertBasis.kerAdjointArrowCongrExternalProductBlockEquiv` sends
`(x' ⊗ y, x ⊗ y')` to `U' (x' ⊗ y, x ⊗ y')`. -/
private theorem coe_kerAdjointArrowCongrExternalProductBlockEquiv_symm_apply_tmul (x' : A†.ker)
    (y : B.ker) (x : A.ker) (y' : B†.ker) :
    ((kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm
        (x' ⊗ₜ y, x ⊗ₜ y') : X₁) =
      U' (WithLp.toLp 2 ((((x' : V₁) ⊗ₜ[𝕜] (y : W₀) : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
        (((x : V₀) ⊗ₜ[𝕜] (y' : W₁) : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) := by
  set z := (kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm
    (x' ⊗ₜ y, x ⊗ₜ y') with hz
  rw [kerAdjointArrowCongrExternalProductBlockEquiv, LinearEquiv.symm_symm] at hz
  -- `trans` instead of `rw`: rewriting `h` would compare the kernel types of the two lemmas again,
  -- which is slow.
  have h := (coe_kerAdjointEquivKerInfEigenspaceNegOne_apply _ _ _ _ z).symm.trans
    ((congrArg Subtype.val ((LinearEquiv.eq_symm_apply _).1 hz)).trans
      (coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul hA hAd hB hBd hb hc x' y x y'))
  rw [LinearIsometryEquiv.symm_apply_eq] at h
  simpa [← WithLp.toLp_add] using congrArg WithLp.snd h

/-- The inverse of `HilbertBasis.kerAdjointArrowCongrExternalProductBlockEquiv` sends `p` to `U'` of
the pair of the images of `p.1` and `p.2` under the inclusions of the kernels. -/
@[simp]
theorem coe_kerAdjointArrowCongrExternalProductBlockEquiv_symm_apply
    (p : (A†.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B†.ker)) :
    ((kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm p : X₁) =
      U' (WithLp.toLp 2
        (((TensorProduct.map A†.ker.subtype B.ker.subtype p.1 : V₁ ⊗[𝕜] W₀) :
            Completion (V₁ ⊗[𝕜] W₀)),
          ((TensorProduct.map A.ker.subtype B†.ker.subtype p.2 : V₀ ⊗[𝕜] W₁) :
            Completion (V₀ ⊗[𝕜] W₁)))) := by
  -- Both sides are linear in `p`, and they agree on pairs with one pure tensor and one zero.
  have h : (Submodule.subtype _).comp
      (kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm.toLinearMap =
    U'.toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 𝕜 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))).symm.toLinearMap
        ∘ₗ ((Completion.toComplₗᵢ.toLinearMap ∘ₗ
            TensorProduct.map A†.ker.subtype B.ker.subtype).prodMap
          (Completion.toComplₗᵢ.toLinearMap ∘ₗ
            TensorProduct.map A.ker.subtype B†.ker.subtype)) := by
    ext x y
    · simpa using coe_kerAdjointArrowCongrExternalProductBlockEquiv_symm_apply_tmul U U' hA hAd hB
        hBd hb hc x y 0 0
    · simpa using coe_kerAdjointArrowCongrExternalProductBlockEquiv_symm_apply_tmul U U' hA hAd hB
        hBd hb hc 0 0 x y
  simpa using congr($h p)

/-- `HilbertBasis.kerAdjointArrowCongrExternalProductBlockEquiv` sends `z` to a pair whose first
component includes into the first component of `U'⁻¹ z`. -/
@[simp]
theorem coe_map_subtype_kerAdjointArrowCongrExternalProductBlockEquiv_apply_fst
    (z : ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv)†.ker) :
    ((TensorProduct.map A†.ker.subtype B.ker.subtype
        (kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc z).1 :
          V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)) = (U'.symm z).fst := by
  obtain ⟨p, rfl⟩ :=
    (kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm.surjective z
  simp

/-- `HilbertBasis.kerAdjointArrowCongrExternalProductBlockEquiv` sends `z` to a pair whose second
component includes into the second component of `U'⁻¹ z`. -/
@[simp]
theorem coe_map_subtype_kerAdjointArrowCongrExternalProductBlockEquiv_apply_snd
    (z : ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv)†.ker) :
    ((TensorProduct.map A.ker.subtype B†.ker.subtype
        (kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc z).2 :
          V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)) = (U'.symm z).snd := by
  obtain ⟨p, rfl⟩ :=
    (kerAdjointArrowCongrExternalProductBlockEquiv U U' hA hAd hB hBd hb hc).symm.surjective z
  simp

end HilbertBasis
