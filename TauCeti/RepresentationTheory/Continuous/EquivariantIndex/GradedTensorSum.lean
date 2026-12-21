/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.ExternalProductBlock
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Kernel
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.EvenToOdd
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GraphSpace
public import TauCeti.RepresentationTheory.Continuous.Prod
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
public import TauCeti.RepresentationTheory.Continuous.TensorProduct.GradedTensorSum
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.External
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The equivariant index of the graded tensor sum of two Hermitian dilations

Let `A : V₀ → V₁` be a closed densely defined operator commuting with unitary representations `π₀`
and `π₁` of a group `G`, and `B : W₀ → W₁` one commuting with unitary representations `ρ₀` and
`ρ₁` of a group `H`. Their Hermitian dilations `D_A = [[0, A†], [A, 0]]` and `D_B`, graded by
`Γ = 1 ⊕ -1`, commute with `π₀ ⊕ π₁` and `ρ₀ ⊕ ρ₁`, and so does the graded tensor sum

`D = D_A ⊗ 1 + Γ ⊗ D_B`

with the external tensor product representation `(π₀ ⊕ π₁) ⊠̂ (ρ₀ ⊕ ρ₁)` of `G × H`
(`HilbertBasis.isEquivariant_gradedTensorSum_of_hermitianDilation`). Its even-to-odd part `D⁺` for
the total grading `Γ ⊗ Γ` is an intertwining map (`LinearPMap.evenToOddIntertwiningMap`). This is
the operator by which Atiyah and Singer multiply a `G`-equivariant elliptic operator and an
`H`-equivariant one, and this file proves that its equivariant index is multiplicative:

`ind_{G × H} D⁺ = ind_G A ⊠ ind_H B`

in the representation ring of continuous finite-dimensional representations of `G × H`
(`HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`).
This refines the product formula for the index (`HilbertBasis.index_evenToOddPart_gradedTensorSum`
with `HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`), which is
its character at the identity. Here `D⁺` is unbounded, a bounded operator on the graph space of
`D`, so the formula applies to the realizations of elliptic operators of positive order; the
bounded external product block of two bounded operators is treated in
`ContIntertwiningMap.equivariantIndex_externalProductBlockCompletion`.

The proof makes the kernel computations of
`HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation` and
`HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation` equivariant:

`ker D ∩ E⁺ ≅ (ker A ⊠ ker B) ⊕ (ker A† ⊠ ker B†)` and
`ker D ∩ E⁻ ≅ (ker A† ⊠ ker B) ⊕ (ker A ⊠ ker B†)`

as representations of `G × H`
(`HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation_externalTensor_prod_apply`,
`HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation_externalTensor_prod_apply`). The
equivariant index of `D⁺` is the class of the first minus that of the second
(`LinearPMap.equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv`), and that of `A`
is `[ker A] - [ker A†]` (`LinearPMap.equivariantIndex_graphSndIntertwiningMap`), so both sides
expand to

`[ker A ⊠ ker B] + [ker A† ⊠ ker B†] - [ker A† ⊠ ker B] - [ker A ⊠ ker B†]`.

The same index is carried by the external product block
`K = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]]` (`HilbertBasis.externalProductBlock`), the operator from
the even part `(V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)` to the odd part `(V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)` whose Hermitian
dilation is `D` read through the splitting into these parts, and by its transports `U' K U⁻¹`
along unitaries `U`, `U'` carrying the external tensor product representations to others, such as
the `L²` sections of external tensor products. These commute with the actions
(`HilbertBasis.isEquivariant_arrowCongr_externalProductBlock`) and have the equivariant index of
`D⁺`
(`HilbertBasis.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr_externalProductBlock`), by
`LinearPMap.equivariantIndex_graphSndIntertwiningMap_eq_evenToOddEquivariantIndex`.

## Main statements

* `HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation_externalTensor_prod_apply`,
  `HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation_externalTensor_prod_apply`: the
  identifications of the even and odd parts of `ker D` are equivariant for `G × H`.
* `HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`:
  `ind_{G × H} D⁺ = ind_G A ⊠ ind_H B`.
* `HilbertBasis.isEquivariant_arrowCongr_externalProductBlock`: the external product block and its
  unitary transports are equivariant.
* `HilbertBasis.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr_externalProductBlock`:
  they have the equivariant index of `D⁺`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, for the product of a `G`-equivariant and an `H`-equivariant elliptic operator and
  the multiplicativity of its index in `R(G × H)`.
-/

public section

open CategoryTheory ContRepresentation LinearPMap Module Module.End TauCeti TensorProduct
  UniformSpace
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 G H V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜] [Group G] [Group H]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {π₀ : ContRepresentation 𝕜 G V₀} {π₁ : ContRepresentation 𝕜 G V₁}
  {ρ₀ : ContRepresentation 𝕜 H W₀} {ρ₁ : ContRepresentation 𝕜 H W₁}
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁} {lam : ι → ℝ} {mu : κ → ℝ}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
  (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed)
  (hBd : Dense (B.domain : Set W₀))
  (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
    A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
  (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
    B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
  (hAπ : A.IsEquivariant π₀ π₁) (hBρ : B.IsEquivariant ρ₀ ρ₁) (hπ₀u : π₀.IsUnitary)
  (hπ₁u : π₁.IsUnitary) (hρ₀u : ρ₀.IsUnitary) (hρ₁u : ρ₁.IsUnitary)

variable [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker]

include hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u in
/-- **The even part of the kernel of `D`, equivariantly.** The identification of the vectors of
`ker (D_A ⊗ 1 + Γ ⊗ D_B)` fixed by the total grading with `(ker A ⊗ ker B) × (ker A† ⊗ ker B†)`
(`HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation`) intertwines the external tensor
products of the actions on `ker A`, `ker B`, `ker A†` and `ker B†` with the action of `G × H` on
the even part of `ker D`. -/
theorem gradedTensorSumKerEvenEquivOfHermitianDilation_externalTensor_prod_apply (g : G × H)
    (p : (A.ker ⊗[𝕜] B.ker) × (A†.ker ⊗[𝕜] B†.ker)) :
    gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc
        (((hAπ.kerRepresentation.externalTensor hBρ.kerRepresentation).prod
          ((hAπ.adjoint hAd hπ₀u hπ₁u).kerRepresentation.externalTensor
            (hBρ.adjoint hBd hρ₀u hρ₁u).kerRepresentation)) g p) =
      kerInfEigenspaceRepresentation
        (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u
          hρ₀u hρ₁u)
        (commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion π₀ π₁ ρ₀ ρ₁) 1 g
        (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc p) := by
  -- Both sides are linear in `p`, so it is enough to check them on pure tensors in each factor.
  refine LinearMap.congr_fun
    (f := (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc).toLinearMap ∘ₗ _)
    (g := _ ∘ₗ (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc).toLinearMap)
    (LinearMap.prod_ext (TensorProduct.ext' fun x y ↦ Subtype.ext ?_)
    (TensorProduct.ext' fun x y ↦ Subtype.ext ?_)) p
  all_goals simp

include hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u in
/-- **The odd part of the kernel of `D`, equivariantly.** The identification of the vectors of
`ker (D_A ⊗ 1 + Γ ⊗ D_B)` negated by the total grading with `(ker A† ⊗ ker B) × (ker A ⊗ ker B†)`
(`HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation`) intertwines the external tensor
products of the actions on `ker A†`, `ker B`, `ker A` and `ker B†` with the action of `G × H` on
the odd part of `ker D`. -/
theorem gradedTensorSumKerOddEquivOfHermitianDilation_externalTensor_prod_apply (g : G × H)
    (p : (A†.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B†.ker)) :
    gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc
        ((((hAπ.adjoint hAd hπ₀u hπ₁u).kerRepresentation.externalTensor hBρ.kerRepresentation).prod
          (hAπ.kerRepresentation.externalTensor
            (hBρ.adjoint hBd hρ₀u hρ₁u).kerRepresentation)) g p) =
      kerInfEigenspaceRepresentation
        (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u
          hρ₀u hρ₁u)
        (commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion π₀ π₁ ρ₀ ρ₁) (-1) g
        (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc p) := by
  -- Both sides are linear in `p`, so it is enough to check them on pure tensors in each factor.
  refine LinearMap.congr_fun
    (f := (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc).toLinearMap ∘ₗ _)
    (g := _ ∘ₗ (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc).toLinearMap)
    (LinearMap.prod_ext (TensorProduct.ext' fun x y ↦ Subtype.ext ?_)
    (TensorProduct.ext' fun x y ↦ Subtype.ext ?_)) p
  all_goals simp

include hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u in
/-- **The equivariant index of the graded tensor sum is multiplicative.** Let `A : V₀ → V₁` and
`B : W₀ → W₁` be closed densely defined operators commuting with strongly continuous unitary
representations `π₀, π₁` of a group `G` and `ρ₀, ρ₁` of a group `H`, Fredholm on their graph
spaces, and let `b` and `c` be Hilbert bases of eigenvectors of their Hermitian dilations, whose
kernels are finite-dimensional. If the graded tensor sum `D = D_A ⊗ 1 + Γ ⊗ D_B` has closed range,
the even-to-odd part `D⁺` of `D` for the total grading `Γ ⊗ Γ`, an intertwining map of
representations of `G × H`, has equivariant index

`ind_{G × H} D⁺ = ind_G A ⊠ ind_H B`.

The Fredholm hypotheses `hF`, `hFA` and `hFB` are the arguments the equivariant indices take; `hF`
follows from the others by `HilbertBasis.isFredholm_evenToOddPart_gradedTensorSum`. -/
theorem equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation
    [TopologicalSpace G] [TopologicalSpace H]
    (hR : IsClosed (LinearMap.range (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).toFun :
        Set (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))))
    (hF : (evenToOddIntertwiningMap
        (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc)
        (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u
          hρ₀u hρ₁u)
        (commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion π₀ π₁ ρ₀
          ρ₁)).toContinuousLinearMap.IsFredholm)
    (hFA : (graphSndIntertwiningMap hAπ).toContinuousLinearMap.IsFredholm)
    (hFB : (graphSndIntertwiningMap hBρ).toContinuousLinearMap.IsFredholm)
    (hπ₀ : ∀ v, Continuous fun g ↦ π₀ g v) (hπ₁ : ∀ v, Continuous fun g ↦ π₁ g v)
    (hρ₀ : ∀ w, Continuous fun h ↦ ρ₀ h w) (hρ₁ : ∀ w, Continuous fun h ↦ ρ₁ h w) :
    -- The instances of the even part of the graph space are unified with those in the type of
    -- `LinearPMap.evenToOddIntertwiningMap`, as in
    -- `LinearPMap.equivariantIndex_evenToOddIntertwiningMap`.
    (@ContIntertwiningMap.equivariantIndex 𝕜 (G × H)
        (eigenspace (graphSpaceGrading (fun _ _ ↦
            mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc) :
          End 𝕜 (b.gradedTensorSum c lam mu ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 V₁))).graphSpace) 1)
        (eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1))
        _ _ _ _ _ _ _ _ _ _
        (evenToOddIntertwiningMap
          (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc)
        (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u
          hρ₀u hρ₁u)
        (commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion π₀ π₁ ρ₀ ρ₁)) hF
        (continuous_evenGraphSpaceRepresentation_apply _ _ _
          (continuous_externalTensorCompletion_withLpProd_apply hπ₀ hπ₁ hρ₀ hρ₁ hπ₀u hπ₁u hρ₀u
            hρ₁u))
        (continuous_eigenspaceRepresentation_apply _ (-1)
          (continuous_externalTensorCompletion_withLpProd_apply hπ₀ hπ₁ hρ₀ hρ₁ hπ₀u hπ₁u hρ₀u
            hρ₁u)) : contRepRing 𝕜 (G × H)) =
      contRepRingExternalTensor 𝕜 G H
        ((graphSndIntertwiningMap hAπ).equivariantIndex hFA
          (continuous_graphSpaceRepresentation_apply hAπ hπ₀ hπ₁) hπ₁)
        ((graphSndIntertwiningMap hBρ).equivariantIndex hFB
          (continuous_graphSpaceRepresentation_apply hBρ hρ₀ hρ₁) hρ₁) := by
  have := A.finiteDimensional_ker_of_hermitianDilation
  have := A.finiteDimensional_ker_adjoint_of_hermitianDilation
  have := B.finiteDimensional_ker_of_hermitianDilation
  have := B.finiteDimensional_ker_adjoint_of_hermitianDilation
  have hkA := hAπ.continuous_kerRepresentation hπ₀
  have hkA' := (hAπ.adjoint hAd hπ₀u hπ₁u).continuous_kerRepresentation hπ₁
  have hkB := hBρ.continuous_kerRepresentation hρ₀
  have hkB' := (hBρ.adjoint hBd hρ₀u hρ₁u).continuous_kerRepresentation hρ₁
  rw [equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv
      (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc)
      (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u
        hρ₀u hρ₁u)
      (commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion π₀ π₁ ρ₀ ρ₁)
      (ContinuousLinearMap.involutive_of_mul_self_eq_one (mapLCompletion_mul_self_eq_one
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self))
      (isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
        ContinuousLinearMap.withLpProdMap_id_neg_mul_self
        (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)) hR hF
      (continuous_externalTensorCompletion_withLpProd_apply hπ₀ hπ₁ hρ₀ hρ₁ hπ₀u hπ₁u hρ₀u hρ₁u)
      _ _
      (continuous_prod _ _ (continuous_externalTensor _ _ hkA hkB)
        (continuous_externalTensor _ _ hkA' hkB'))
      (continuous_prod _ _ (continuous_externalTensor _ _ hkA' hkB)
        (continuous_externalTensor _ _ hkA hkB'))
      (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc)
      (gradedTensorSumKerEvenEquivOfHermitianDilation_externalTensor_prod_apply hA hAd hB hBd hb hc
        hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u)
      (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc)
      (gradedTensorSumKerOddEquivOfHermitianDilation_externalTensor_prod_apply hA hAd hB hBd hb hc
        hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u),
    equivariantIndex_graphSndIntertwiningMap hAπ hA hAd hπ₀u hπ₁u hFA hπ₀ hπ₁,
    equivariantIndex_graphSndIntertwiningMap hBρ hB hBd hρ₀u hρ₁u hFB hρ₀ hρ₁,
    contRepRing_of_prod, contRepRing_of_prod]
  simp only [_root_.map_sub, _root_.sub_apply]
  rw [contRepRingExternalTensor_of_ofContRepresentation _ _ hkA hkB,
    contRepRingExternalTensor_of_ofContRepresentation _ _ hkA hkB',
    contRepRingExternalTensor_of_ofContRepresentation _ _ hkA' hkB,
    contRepRingExternalTensor_of_ofContRepresentation _ _ hkA' hkB']
  abel

/-! ### The external product block -/

section ArrowCongr

variable {X₀ X₁ : Type*} [NormedAddCommGroup X₀] [InnerProductSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [InnerProductSpace 𝕜 X₁] [CompleteSpace X₁]
  {σ : ContRepresentation 𝕜 (G × H) X₀} {τ : ContRepresentation 𝕜 (G × H) X₁}
  (U : WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₀)
  (U' : WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁)) ≃ₗᵢ[𝕜] X₁)
  (hU : ∀ g x, U (((π₀.externalTensorCompletion ρ₀).withLpProd 2
    (π₁.externalTensorCompletion ρ₁)) g x) = σ g (U x))
  (hU' : ∀ g y, U' (((π₁.externalTensorCompletion ρ₀).withLpProd 2
    (π₀.externalTensorCompletion ρ₁)) g y) = τ g (U' y))

/-- A representation carried by a unitary from a unitary representation is unitary. -/
private theorem isUnitary_of_apply_eq {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] {ρ : ContRepresentation 𝕜 (G × H) X}
    {ρ' : ContRepresentation 𝕜 (G × H) Y} (e : X ≃ₗᵢ[𝕜] Y) (he : ∀ g x, e (ρ g x) = ρ' g (e x))
    (hρ : ρ.IsUnitary) : ρ'.IsUnitary := by
  refine (isUnitary_iff_norm_map _).2 fun g y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← he, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    (isUnitary_iff_norm_map _).1 hρ]

omit [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker]
  [CompleteSpace X₀] [CompleteSpace X₁] in
include hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u hU hU' in
/-- **The external product block is equivariant.** For closed densely defined `A` and `B` commuting
with unitary representations of `G` and `H`, the external product block
`K = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]]` of `D_A ⊗ 1 + Γ ⊗ D_B`
(`HilbertBasis.externalProductBlock`) commutes with the external tensor products
`(π₀ ⊠̂ ρ₀) ⊕ (π₁ ⊠̂ ρ₁)` and `(π₁ ⊠̂ ρ₀) ⊕ (π₀ ⊠̂ ρ₁)`. So does its transport `U' K U⁻¹` along
unitaries carrying these representations to `σ` and `τ`. -/
theorem isEquivariant_arrowCongr_externalProductBlock :
    ((b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
      U'.toContinuousLinearEquiv.toLinearEquiv).IsEquivariant σ τ :=
  IsEquivariant.of_forall_mem_graph_iff
    (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_apply
      (ContRepresentation.evenOddIsometryCompletion_externalTensorCompletion_withLpProd_apply
        π₀ π₁ ρ₀ ρ₁) U U' hU hU')
    (mem_graph_arrowCongr_externalProductBlock_iff U U'
      (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
      (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))
    (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u
      hρ₀u hρ₁u)

omit [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker] in
include hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u hρ₀u hρ₁u hU hU' in
/-- **The external product block has the equivariant index of the even-to-odd part.** Under the
hypotheses of `HilbertBasis.isEquivariant_arrowCongr_externalProductBlock`, let the graded tensor
sum `D = D_A ⊗ 1 + Γ ⊗ D_B` be Fredholm on its graph space, and the representations be strongly
continuous. Then an operator `K` equal to the transport `U' K₀ U⁻¹` of the external product block
`K₀`, as an intertwining map on its graph space, has the equivariant index of the even-to-odd part
`D⁺` of `D` (`LinearPMap.evenToOddEquivariantIndex`), which is `ind_G A ⊠ ind_H B` by
`HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`. The
Fredholm property of `K` is `HilbertBasis.isFredholm_graphSnd_arrowCongr_externalProductBlock`. -/
theorem equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr_externalProductBlock
    [TopologicalSpace G] [TopologicalSpace H] {K : X₀ →ₗ.[𝕜] X₁}
    (hKeq : K = (b.externalProductBlock c lam mu).arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
      U'.toContinuousLinearEquiv.toLinearEquiv)
    (hF : (b.gradedTensorSum c lam mu ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
      (-ContinuousLinearMap.id 𝕜 V₁))).graphSnd.IsFredholm)
    (hπ₀ : ∀ v, Continuous fun g ↦ π₀ g v) (hπ₁ : ∀ v, Continuous fun g ↦ π₁ g v)
    (hρ₀ : ∀ w, Continuous fun h ↦ ρ₀ h w) (hρ₁ : ∀ w, Continuous fun h ↦ ρ₁ h w)
    (hσ : ∀ v, Continuous fun g ↦ σ g v) (hτ : ∀ v, Continuous fun g ↦ τ g v)
    (hK : K.IsEquivariant σ τ)
    (hKF : (graphSndIntertwiningMap hK).toContinuousLinearMap.IsFredholm) :
    (graphSndIntertwiningMap hK).equivariantIndex hKF
        (continuous_graphSpaceRepresentation_apply hK hσ hτ) hτ =
      evenToOddEquivariantIndex
        (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc)
        (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ hπ₀u hπ₁u
          hρ₀u hρ₁u)
        (commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion π₀ π₁ ρ₀ ρ₁)
        (ContinuousLinearMap.involutive_of_mul_self_eq_one (mapLCompletion_mul_self_eq_one
          ContinuousLinearMap.withLpProdMap_id_neg_mul_self
          ContinuousLinearMap.withLpProdMap_id_neg_mul_self)) hF
        (continuous_externalTensorCompletion_withLpProd_apply hπ₀ hπ₁ hρ₀ hρ₁ hπ₀u hπ₁u hρ₀u
          hρ₁u) := by
  subst hKeq
  exact equivariantIndex_graphSndIntertwiningMap_eq_evenToOddEquivariantIndex
    (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_apply
      (ContRepresentation.evenOddIsometryCompletion_externalTensorCompletion_withLpProd_apply
        π₀ π₁ ρ₀ ρ₁) U U' hU hU')
    (mem_graph_arrowCongr_externalProductBlock_iff U U'
      (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
      (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))
    (LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg
      evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg U U')
    (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc) _ _ _
    (isSelfAdjoint_gradedTensorSum ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
      ContinuousLinearMap.withLpProdMap_id_neg_mul_self
      (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)) hF _ hσ hτ
    (isUnitary_of_apply_eq U hU
      ((hπ₀u.externalTensorCompletion hρ₀u).withLpProd (hπ₁u.externalTensorCompletion hρ₁u)))
    (isUnitary_of_apply_eq U' hU'
      ((hπ₁u.externalTensorCompletion hρ₀u).withLpProd (hπ₀u.externalTensorCompletion hρ₁u))) hKF

end ArrowCongr

end HilbertBasis
