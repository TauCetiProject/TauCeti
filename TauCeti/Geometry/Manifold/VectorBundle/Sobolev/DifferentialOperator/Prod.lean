/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
import TauCeti.Geometry.Manifold.DifferentialOperator.DirectSum
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Equiv

/-!
# Sobolev spaces of a direct sum of vector bundles

Let `V` and `W` be smooth real vector bundles of finite rank over a compact manifold `M`. The
projections of a smooth section of `V ⊕ W` to its two components, and the inclusions of the sections
of `V` and of `W`, are differential operators of order zero. So they act on Sobolev spaces, and
they give the isomorphism

`H^s(V ⊕ W) ≃L[ℝ] H^s(V) × H^s(W)`

for every real order `s` (`TauCeti.SquareChartPartition.sobolevSpaceProdEquiv`), for any choice of
the square chart partitions which define the three spaces.

A differential operator between direct sums is a matrix of four operators
(`ContMDiffSection.blockLinearMap`), so it acts on pairs of Sobolev sections by the matrix of the
actions of its entries (`TauCeti.SquareChartPartition.sobolevDifferentialOperatorProdCLM`). This is
its action on the Sobolev sections of the direct sums, read through the isomorphisms above. A
diagonal operator acts as the product of its two entries, which is the form in which the kernel, the
cokernel and the determinant line of a direct sum of operators are computed.

`TauCeti.SobolevSection.prodEquiv` is the analogous isomorphism for the spaces `W^{k,p}` of
sections given by finite bundle atlases.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevSpaceProdEquiv`: the isomorphism
  `H^s(V ⊕ W) ≃L[ℝ] H^s(V) × H^s(W)`.

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorProdCLM`: the action of an operator
  between direct sums on pairs of Sobolev sections.

## Main results

* `TauCeti.SquareChartPartition.sobolevSpaceProdEquiv_ofContMDiffSection` and
  `TauCeti.SquareChartPartition.sobolevSpaceProdEquiv_symm_ofContMDiffSection`: the values of the
  isomorphism and of its inverse on smooth sections.
* `TauCeti.SquareChartPartition.sobolevSpaceProdEquiv_inclusion`: the isomorphism commutes with
  lowering the order.
* `TauCeti.SquareChartPartition.sobolevSpaceProdEquiv_sobolevSpaceComplexStructure` and
  `TauCeti.SquareChartPartition.sobolevSpaceProdEquiv_sobolevSpaceComplexStructure_ofComplexModule`:
  the isomorphism is complex linear.
* `TauCeti.SquareChartPartition.sobolevSpaceProdEquiv_sobolevDifferentialOperatorCLM`: the actions
  on the sections of the direct sums and on pairs correspond.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorProdCLM_blockLinearMap_zero_zero`: a
  diagonal operator acts as a product.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorProdCLM_add_smul_sub`: affine
  combinations of operators.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorProdCLM_prodCongr_sobolevSpaceMapEquiv`:
  intertwining relations extend from smooth sections to pairs of Sobolev sections.
* `TauCeti.IsSectionElliptic.isFredholm_sobolevDifferentialOperatorProdCLM`: an elliptic operator
  between direct sums is Fredholm on pairs of Sobolev sections.
* `TauCeti.IsSectionElliptic.injective_sobolevDifferentialOperatorProdCLM_iff`,
  `TauCeti.IsSectionElliptic.surjective_sobolevDifferentialOperatorProdCLM_iff`: it is injective or
  surjective on pairs of Sobolev sections exactly when it is on smooth sections.
* `TauCeti.IsSectionElliptic.exists_antilipschitzWith_sobolevDifferentialOperatorProdCLM`: an
  elliptic operator between direct sums which is injective on smooth sections is bounded below on
  pairs of Sobolev sections.
* `TauCeti.IsSectionElliptic.exists_ofContMDiffSection_prod_eq_of_forall_exists_inclusion_eq`: the
  elliptic bootstrap, for a pair `u` such that `P u` is always as regular as `u`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §2 (Sobolev spaces of sections and the action of differential operators).
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, E) (F × G →L[ℝ] ℝ)
    (fun x ↦ (V ×ᵇ W) x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) {s t : ℝ}

variable {A B} in
/-- Two bounded operators on `H^s(V) × H^s(W)` which agree on the pairs of smooth sections are
equal. -/
theorem continuousLinearMap_prod_ext {N : Type*} [TopologicalSpace N] [T2Space N]
    [AddCommMonoid N] [Module ℝ N] {L L' : A.sobolevSpace s × B.sobolevSpace s →L[ℝ] N}
    (h : ∀ u v, L (A.ofContMDiffSection s u, B.ofContMDiffSection s v) =
      L' (A.ofContMDiffSection s u, B.ofContMDiffSection s v)) : L = L' :=
  DFunLike.coe_injective <|
    ((A.denseRange_ofContMDiffSection s).prodMap (B.denseRange_ofContMDiffSection s)).equalizer
      L.continuous L'.continuous (funext fun p ↦ h p.1 p.2)

variable (s) in
/-- **The Sobolev space of a direct sum**: the isomorphism `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)` whose
components are the actions of the two projections `Γ(V ⊕ W) → Γ(V)` and `Γ(V ⊕ W) → Γ(W)`. -/
def sobolevSpaceProdEquiv :
    C.sobolevSpace s ≃L[ℝ] A.sobolevSpace s × B.sobolevSpace s :=
  .ofContinuousLinearMap
    ((C.sobolevDifferentialOperatorCLM A
        (fstLinearMap_mem_differentialOperators_zero (E₁ := V) (E₂ := W)) (by simp)).prod
      (C.sobolevDifferentialOperatorCLM B
        (sndLinearMap_mem_differentialOperators_zero (E₁ := V) (E₂ := W)) (by simp)))
    ((A.sobolevDifferentialOperatorCLM C
        (inlLinearMap_mem_differentialOperators_zero (E₁ := V) (E₂ := W)) (by simp)).coprod
      (B.sobolevDifferentialOperatorCLM C
        (inrLinearMap_mem_differentialOperators_zero (E₁ := V) (E₂ := W)) (by simp)))
    (continuousLinearMap_prod_ext fun u v ↦ by simp)
    (DFunLike.coe_injective <| (C.denseRange_ofContMDiffSection s).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <|
        funext fun u ↦ by
          have h := LinearMap.congr_fun
            (inlLinearMap_comp_fstLinearMap_add_inrLinearMap_comp_sndLinearMap (𝕜' := ℝ)
              (I := 𝓘(ℝ, E)) (n := ∞) (E₁ := V) (E₂ := W)) u
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
          simp [← map_add, h])

/-- On smooth sections, the isomorphism `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)` takes the two components. -/
@[simp]
theorem sobolevSpaceProdEquiv_ofContMDiffSection (u : Cₛ^∞⟮𝓘(ℝ, E); F × G, V ×ᵇ W⟯) :
    A.sobolevSpaceProdEquiv B C s (C.ofContMDiffSection s u) =
      (A.ofContMDiffSection s (fstLinearMap ℝ 𝓘(ℝ, E) F G ∞ V W u),
        B.ofContMDiffSection s (sndLinearMap ℝ 𝓘(ℝ, E) F G ∞ V W u)) :=
  Prod.ext (C.sobolevDifferentialOperatorCLM_ofContMDiffSection A _ _ u)
    (C.sobolevDifferentialOperatorCLM_ofContMDiffSection B _ _ u)

/-- On pairs of smooth sections, the inverse of `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)` is the section of
the direct sum with these components. -/
@[simp]
theorem sobolevSpaceProdEquiv_symm_ofContMDiffSection (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯) :
    (A.sobolevSpaceProdEquiv B C s).symm (A.ofContMDiffSection s u, B.ofContMDiffSection s v) =
      C.ofContMDiffSection s ((prodLinearEquiv ℝ 𝓘(ℝ, E) F G ∞ V W).symm (u, v)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  simp

/-- Lowering the order commutes with the isomorphism `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)`. -/
@[simp]
theorem sobolevSpaceProdEquiv_inclusion {r : ℝ} (hrs : r ≤ s) (u : C.sobolevSpace s) :
    A.sobolevSpaceProdEquiv B C r (C.inclusion hrs u) =
      (A.inclusion hrs (A.sobolevSpaceProdEquiv B C s u).1,
        B.inclusion hrs (A.sobolevSpaceProdEquiv B C s u).2) := by
  induction u using (C.denseRange_ofContMDiffSection s).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u => simp

/-! ### Operators between direct sums -/

variable {ι' κ' ν' : Type*} [Fintype ι'] [Fintype κ'] [Fintype ν']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, E)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] [∀ x, TopologicalSpace (W' x)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, E)]
  (A' : SquareChartPartition ι' 𝓘(ℝ, E) (F' →L[ℝ] ℝ)
    (fun x ↦ V' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B' : SquareChartPartition κ' 𝓘(ℝ, E) (G' →L[ℝ] ℝ)
    (fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) {m : ℕ}
  {P : Cₛ^∞⟮𝓘(ℝ, E); F × G, V ×ᵇ W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F' × G', V' ×ᵇ W'⟯}

/-- **The action of an operator between direct sums on pairs of Sobolev sections.** A differential
operator `P : Γ(V ⊕ W) → Γ(V' ⊕ W')` of order at most `m` is a matrix of four operators of order at
most `m`; this is the bounded operator `H^s(V) × H^s(W) → H^t(V') × H^t(W')`, `t + m ≤ s`, with the
matrix of their actions. -/
def sobolevDifferentialOperatorProdCLM
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m) (h : t + m ≤ s) :
    A.sobolevSpace s × B.sobolevSpace s →L[ℝ] A'.sobolevSpace t × B'.sobolevSpace t :=
  have hP' := blockLinearMap_mem_differentialOperators_iff.1 ((blockLinearMap_entries P).symm ▸ hP)
  ((A.sobolevDifferentialOperatorCLM A' hP'.1 h).coprod
      (B.sobolevDifferentialOperatorCLM A' hP'.2.1 h)).prod
    ((A.sobolevDifferentialOperatorCLM B' hP'.2.2.1 h).coprod
      (B.sobolevDifferentialOperatorCLM B' hP'.2.2.2 h))

/-- On a pair of smooth sections, `TauCeti.SquareChartPartition.sobolevDifferentialOperatorProdCLM`
gives the two components of the value of the operator. -/
@[simp]
theorem sobolevDifferentialOperatorProdCLM_ofContMDiffSection
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m) (h : t + m ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯) :
    A.sobolevDifferentialOperatorProdCLM B A' B' hP h
        (A.ofContMDiffSection s u, B.ofContMDiffSection s v) =
      (A'.ofContMDiffSection t (fstLinearMap ℝ 𝓘(ℝ, E) F' G' ∞ V' W'
          (P ((prodLinearEquiv ℝ 𝓘(ℝ, E) F G ∞ V W).symm (u, v)))),
        B'.ofContMDiffSection t (sndLinearMap ℝ 𝓘(ℝ, E) F' G' ∞ V' W'
          (P ((prodLinearEquiv ℝ 𝓘(ℝ, E) F G ∞ V W).symm (u, v))))) := by
  simp [sobolevDifferentialOperatorProdCLM, ← map_add]

/-- Through the isomorphisms `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)`, the action of an operator between
direct sums on Sobolev sections of the direct sum is its action on pairs. -/
theorem sobolevSpaceProdEquiv_sobolevDifferentialOperatorCLM
    (C' : SquareChartPartition ν' 𝓘(ℝ, E) (F' × G' →L[ℝ] ℝ)
      (fun x ↦ (V' ×ᵇ W') x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m) (h : t + m ≤ s)
    (u : C.sobolevSpace s) :
    A'.sobolevSpaceProdEquiv B' C' t (C.sobolevDifferentialOperatorCLM C' hP h u) =
      A.sobolevDifferentialOperatorProdCLM B A' B' hP h (A.sobolevSpaceProdEquiv B C s u) := by
  induction u using (C.denseRange_ofContMDiffSection s).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [sobolevDifferentialOperatorCLM_ofContMDiffSection, sobolevSpaceProdEquiv_ofContMDiffSection,
      sobolevSpaceProdEquiv_ofContMDiffSection,
      sobolevDifferentialOperatorProdCLM_ofContMDiffSection, ← prodLinearEquiv_apply,
      LinearEquiv.symm_apply_apply]

/-- A diagonal operator between direct sums acts on pairs of Sobolev sections as the product of the
actions of its two entries. -/
@[simp]
theorem sobolevDifferentialOperatorProdCLM_blockLinearMap_zero_zero
    {P₁ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯}
    {P₂ : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯}
    (h₁ : P₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m)
    (h₂ : P₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m)
    (hP : blockLinearMap P₁ 0 0 P₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m)
    (h : t + m ≤ s) :
    A.sobolevDifferentialOperatorProdCLM B A' B' hP h =
      (A.sobolevDifferentialOperatorCLM A' h₁ h).prodMap
        (B.sobolevDifferentialOperatorCLM B' h₂ h) :=
  continuousLinearMap_prod_ext fun u v ↦ by simp

/-- An affine combination `P + c (P' - P)` of operators between direct sums acts on pairs of Sobolev
sections as the affine combination of the actions. -/
theorem sobolevDifferentialOperatorProdCLM_add_smul_sub
    {P' P'' : Cₛ^∞⟮𝓘(ℝ, E); F × G, V ×ᵇ W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F' × G', V' ×ᵇ W'⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m)
    (hP'' : P'' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m) (h : t + m ≤ s) {c : ℝ}
    (hc : P'' = P + c • (P' - P)) :
    A.sobolevDifferentialOperatorProdCLM B A' B' hP'' h =
      A.sobolevDifferentialOperatorProdCLM B A' B' hP h +
        c • (A.sobolevDifferentialOperatorProdCLM B A' B' hP' h -
          A.sobolevDifferentialOperatorProdCLM B A' B' hP h) := by
  subst hc
  exact continuousLinearMap_prod_ext fun u v ↦ by simp

/-! ### Almost complex structures -/

/-- **The isomorphism `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)` is complex linear**, for the extensions to
Sobolev spaces of almost complex structures `J₁` and `J₂` of order zero on the smooth sections of
`V` and `W` and of their direct sum on the smooth sections of `V ⊕ W`. -/
theorem sobolevSpaceProdEquiv_sobolevSpaceComplexStructure
    {J₁ : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
    {J₂ : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); G, W⟯}
    {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); F × G, V ×ᵇ W⟯}
    (hJ : J = prodAlmostComplexStructure J₁ J₂)
    (h₁ : J₁.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ 0)
    (h₂ : J₂.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ 0)
    (h : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ 0)
    (u : C.sobolevSpace s) :
    A.sobolevSpaceProdEquiv B C s (C.sobolevSpaceComplexStructure h s u) =
      ((A.sobolevSpaceComplexStructure h₁ s).prod (B.sobolevSpaceComplexStructure h₂ s))
        (A.sobolevSpaceProdEquiv B C s u) := by
  subst hJ
  have h₀ : s + ((0 : ℕ) : ℝ) ≤ s := by simp
  -- The direct sum `J` is diagonal, so on pairs it acts as `J₁ × J₂`.
  have key : A.sobolevDifferentialOperatorProdCLM B A B h h₀ =
      (A.sobolevDifferentialOperatorCLM A h₁ h₀).prodMap
        (B.sobolevDifferentialOperatorCLM B h₂ h₀) :=
    continuousLinearMap_prod_ext fun v w ↦ by simp [prodAlmostComplexStructure_toLinearMap]
  rw [C.sobolevSpaceComplexStructure_apply h h₀,
    A.sobolevSpaceProdEquiv_sobolevDifferentialOperatorCLM B C A B C h h₀ u, key,
    AlmostComplexStructure.prod_apply, A.sobolevSpaceComplexStructure_apply h₁ h₀,
    B.sobolevSpaceComplexStructure_apply h₂ h₀]
  rfl

/-- **The isomorphism `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)` is complex linear when `W` is a complex vector
bundle**: the direct sum of an almost complex structure `J₁` of order zero on the smooth sections of
`V` and of multiplication by `i` on those of `W` corresponds to the direct sum of `J₁` on `H^s(V)`
and of multiplication by `i` on `H^s(W)`
(`TauCeti.SquareChartPartition.sobolevAlmostComplexStructure`). -/
theorem sobolevSpaceProdEquiv_sobolevSpaceComplexStructure_ofComplexModule
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [∀ x, ContinuousConstSMul ℂ (W x)] [VectorBundle ℂ G W]
    {J₁ : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
    {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, E); F × G, V ×ᵇ W⟯}
    (hJ : J = prodAlmostComplexStructure J₁ (.ofComplexModule Cₛ^∞⟮𝓘(ℝ, E); G, W⟯))
    (h₁ : J₁.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ 0)
    (h : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ 0)
    (u : C.sobolevSpace s) :
    A.sobolevSpaceProdEquiv B C s (C.sobolevSpaceComplexStructure h s u) =
      ((A.sobolevSpaceComplexStructure h₁ s).prod (B.sobolevAlmostComplexStructure s))
        (A.sobolevSpaceProdEquiv B C s u) := by
  rw [← B.sobolevSpaceComplexStructure_ofComplexModule
    ofComplexModule_mem_differentialOperators_zero s]
  exact A.sobolevSpaceProdEquiv_sobolevSpaceComplexStructure B C hJ h₁ _ h u

/-! ### Isomorphisms of the summands -/

variable {ι₁ κ₁ ι₁' κ₁' : Type*} [Fintype ι₁] [Fintype κ₁] [Fintype ι₁'] [Fintype κ₁']
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {W₁ : M → Type*} [TopologicalSpace (TotalSpace G₁ W₁)]
  [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)] [∀ x, TopologicalSpace (W₁ x)]
  [FiberBundle G₁ W₁] [VectorBundle ℝ G₁ W₁] [ContMDiffVectorBundle ∞ G₁ W₁ 𝓘(ℝ, E)]
  {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] [FiniteDimensional ℝ F₁']
  {V₁' : M → Type*} [TopologicalSpace (TotalSpace F₁' V₁')]
  [∀ x, AddCommGroup (V₁' x)] [∀ x, Module ℝ (V₁' x)] [∀ x, TopologicalSpace (V₁' x)]
  [FiberBundle F₁' V₁'] [VectorBundle ℝ F₁' V₁'] [ContMDiffVectorBundle ∞ F₁' V₁' 𝓘(ℝ, E)]
  {G₁' : Type*} [NormedAddCommGroup G₁'] [NormedSpace ℝ G₁'] [FiniteDimensional ℝ G₁']
  {W₁' : M → Type*} [TopologicalSpace (TotalSpace G₁' W₁')]
  [∀ x, AddCommGroup (W₁' x)] [∀ x, Module ℝ (W₁' x)] [∀ x, TopologicalSpace (W₁' x)]
  [FiberBundle G₁' W₁'] [VectorBundle ℝ G₁' W₁'] [ContMDiffVectorBundle ∞ G₁' W₁' 𝓘(ℝ, E)]
  (A₁ : SquareChartPartition ι₁ 𝓘(ℝ, E) (F₁ →L[ℝ] ℝ)
    (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) (G₁ →L[ℝ] ℝ)
    (fun x ↦ W₁ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (A₁' : SquareChartPartition ι₁' 𝓘(ℝ, E) (F₁' →L[ℝ] ℝ)
    (fun x ↦ V₁' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B₁' : SquareChartPartition κ₁' 𝓘(ℝ, E) (G₁' →L[ℝ] ℝ)
    (fun x ↦ W₁' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))

/-- **Intertwining relations of operators between direct sums extend to pairs of Sobolev sections.**
Let `e₁ × e₂` and `e₁' × e₂'` be isomorphisms of the sections of direct sums, linear over the smooth
functions, which intertwine the differential operators `P` and `P₁`. Then the isomorphisms of
Sobolev spaces which they induce intertwine the actions of `P` and `P₁` on pairs. -/
theorem sobolevDifferentialOperatorProdCLM_prodCongr_sobolevSpaceMapEquiv
    (e₁ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); F₁, V₁⟯)
    (e₂ : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); G₁, W₁⟯)
    (e₁' : Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); F₁', V₁'⟯)
    (e₂' : Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); G₁', W₁'⟯)
    {P₁ : Cₛ^∞⟮𝓘(ℝ, E); F₁ × G₁, V₁ ×ᵇ W₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F₁' × G₁', V₁' ×ᵇ W₁'⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m)
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ _ _ m) (h : t + m ≤ s)
    (he : ∀ u, P₁ (prodCongr e₁ e₂ u) = prodCongr e₁' e₂' (P u))
    (p : A.sobolevSpace s × B.sobolevSpace s) :
    A₁.sobolevDifferentialOperatorProdCLM B₁ A₁' B₁' hP₁ h
        ((A.sobolevSpaceMapEquiv A₁ e₁ s).prodCongr (B.sobolevSpaceMapEquiv B₁ e₂ s) p) =
      (A'.sobolevSpaceMapEquiv A₁' e₁' t).prodCongr (B'.sobolevSpaceMapEquiv B₁' e₂' t)
        (A.sobolevDifferentialOperatorProdCLM B A' B' hP h p) := by
  refine DFunLike.congr_fun (continuousLinearMap_prod_ext (A := A) (B := B)
    (L := A₁.sobolevDifferentialOperatorProdCLM B₁ A₁' B₁' hP₁ h ∘L
      ((A.sobolevSpaceMapEquiv A₁ e₁ s).prodCongr
        (B.sobolevSpaceMapEquiv B₁ e₂ s)).toContinuousLinearMap)
    (L' := ((A'.sobolevSpaceMapEquiv A₁' e₁' t).prodCongr
      (B'.sobolevSpaceMapEquiv B₁' e₂' t)).toContinuousLinearMap ∘L
        A.sobolevDifferentialOperatorProdCLM B A' B' hP h) fun u v ↦ ?_) p
  have huv : (prodLinearEquiv ℝ 𝓘(ℝ, E) F₁ G₁ ∞ V₁ W₁).symm (e₁ u, e₂ v) =
      prodCongr e₁ e₂ ((prodLinearEquiv ℝ 𝓘(ℝ, E) F G ∞ V W).symm (u, v)) :=
    prod_ext (𝕜' := ℝ) (by simp) (by simp)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.prodCongr_apply, sobolevSpaceMapEquiv_ofContMDiffSection,
    sobolevDifferentialOperatorProdCLM_ofContMDiffSection, huv, he, fstLinearMap_prodCongr,
    sndLinearMap_prodCongr]

end TauCeti.SquareChartPartition

/-! ### Elliptic operators between direct sums -/

namespace TauCeti.IsSectionElliptic

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, CoordinateSpace n)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] [∀ x, TopologicalSpace (W' x)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W']
  [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (A' : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) (F' →L[ℝ] ℝ)
    (fun x ↦ V' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (G' →L[ℝ] ℝ)
    (fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {m : ℕ} {s t : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F × G, V ×ᵇ W⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F' × G', V' ×ᵇ W'⟯}
  {hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ _ _ m}

/-- Through the isomorphisms `H^s(V ⊕ W) ≃ H^s(V) × H^s(W)` of some chart partitions, the action on
pairs is the action on sections of the direct sum. -/
private theorem exists_sobolevDifferentialOperatorProdCLM_eq_comp (h : t + m ≤ s) :
    ∃ (ν ν' : ℕ) (C : SquareChartPartition (Fin ν) 𝓘(ℝ, CoordinateSpace n) (F × G →L[ℝ] ℝ)
        (fun x : M ↦ (V ×ᵇ W) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
      (C' : SquareChartPartition (Fin ν') 𝓘(ℝ, CoordinateSpace n) (F' × G' →L[ℝ] ℝ)
        (fun x : M ↦ (V' ×ᵇ W') x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)),
      A.sobolevDifferentialOperatorProdCLM B A' B' hP h =
        (A'.sobolevSpaceProdEquiv B' C' t).toContinuousLinearMap ∘L
          C.sobolevDifferentialOperatorCLM C' hP h ∘L
            (A.sobolevSpaceProdEquiv B C s).symm.toContinuousLinearMap := by
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := F × G →L[ℝ] ℝ)
    (V := fun x : M ↦ (V ×ᵇ W) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  obtain ⟨_, ⟨C'⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := F' × G' →L[ℝ] ℝ)
    (V := fun x : M ↦ (V' ×ᵇ W') x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  exact ⟨_, _, C, C', ContinuousLinearMap.ext fun u ↦ by
    simp [A.sobolevSpaceProdEquiv_sobolevDifferentialOperatorCLM B C A' B' C']⟩

/-- **Elliptic operators between direct sums are Fredholm on pairs of Sobolev sections**, as
operators `H^(t + m)(V) × H^(t + m)(W) → H^t(V') × H^t(W')`. -/
theorem isFredholm_sobolevDifferentialOperatorProdCLM (hPe : IsSectionElliptic ⟨P, hP⟩)
    (h : t + m = s) : (A.sobolevDifferentialOperatorProdCLM B A' B' hP h.le).IsFredholm := by
  obtain ⟨_, _, C, C', hC⟩ :=
    exists_sobolevDifferentialOperatorProdCLM_eq_comp A B A' B' (hP := hP) h.le
  rw [hC]
  exact (ContinuousLinearEquiv.isFredholm _).comp
    ((hPe.isFredholm_sobolevDifferentialOperatorCLM C C' h).comp
      (ContinuousLinearEquiv.isFredholm _))

/-- **Injectivity on pairs of Sobolev sections.** An elliptic operator of order at most `m` between
direct sums is injective from `H^s(V) × H^s(W)` to `H^t(V') × H^t(W')`, `t + m ≤ s`, exactly when it
is injective on smooth sections. -/
theorem injective_sobolevDifferentialOperatorProdCLM_iff (hPe : IsSectionElliptic ⟨P, hP⟩)
    (h : t + m ≤ s) :
    Function.Injective (A.sobolevDifferentialOperatorProdCLM B A' B' hP h) ↔
      Function.Injective P := by
  obtain ⟨_, _, C, C', hC⟩ :=
    exists_sobolevDifferentialOperatorProdCLM_eq_comp A B A' B' (hP := hP) h
  rw [hC, ← hPe.injective_sobolevDifferentialOperatorCLM_iff C C' h]
  exact ((A'.sobolevSpaceProdEquiv B' C' t).injective.of_comp_iff _).trans
    (Function.Injective.of_comp_iff' _ (A.sobolevSpaceProdEquiv B C s).symm.bijective)

/-- **Surjectivity on pairs of Sobolev sections.** An elliptic operator of order at most `m` between
direct sums is surjective from `H^(t + m)(V) × H^(t + m)(W)` to `H^t(V') × H^t(W')` exactly when it
is surjective on smooth sections. -/
theorem surjective_sobolevDifferentialOperatorProdCLM_iff (hPe : IsSectionElliptic ⟨P, hP⟩)
    (h : t + m = s) :
    Function.Surjective (A.sobolevDifferentialOperatorProdCLM B A' B' hP h.le) ↔
      Function.Surjective P := by
  obtain ⟨_, _, C, C', hC⟩ :=
    exists_sobolevDifferentialOperatorProdCLM_eq_comp A B A' B' (hP := hP) h.le
  rw [hC, ← hPe.surjective_sobolevDifferentialOperatorCLM_iff C C' h]
  exact (Function.Surjective.of_comp_iff' (A'.sobolevSpaceProdEquiv B' C' t).bijective _).trans
    ((A.sobolevSpaceProdEquiv B C s).symm.surjective.of_comp_iff _)

/-- **Injective elliptic operators between direct sums are bounded below** on pairs of Sobolev
sections, as operators `H^(t + m)(V) × H^(t + m)(W) → H^t(V') × H^t(W')`, if they are injective on
smooth sections: they are bounded below on the Sobolev sections of the direct sums, and the
isomorphisms `sobolevSpaceProdEquiv` are bounded below. -/
theorem exists_antilipschitzWith_sobolevDifferentialOperatorProdCLM
    (hPe : IsSectionElliptic ⟨P, hP⟩) (h : t + m = s) (hinj : Function.Injective P) :
    ∃ K, AntilipschitzWith K (A.sobolevDifferentialOperatorProdCLM B A' B' hP h.le) := by
  obtain ⟨_, _, C, C', hC⟩ :=
    exists_sobolevDifferentialOperatorProdCLM_eq_comp A B A' B' (hP := hP) h.le
  obtain ⟨K, hK⟩ := hPe.exists_antilipschitzWith_sobolevDifferentialOperatorCLM C C' h hinj
  rw [hC]
  exact ⟨_, (A'.sobolevSpaceProdEquiv B' C' t).antilipschitzWith.comp
    (hK.comp (A.sobolevSpaceProdEquiv B C s).symm.antilipschitzWith)⟩

/-- **The elliptic bootstrap on pairs of Sobolev sections.** Let `P` be an elliptic operator between
direct sums, of positive order at most `m`, and let `u` be a pair of sections of class `H^s`,
`t + m ≤ s`. Suppose that `P u` is as regular as `u`: whenever `u` is of class `H^k`, `k ≥ s`, so is
`P u`. Then `u` is smooth. In applications `P u` is a nonlinear expression of order zero in `u`, and
the spaces `H^k` are closed under products. -/
theorem exists_ofContMDiffSection_prod_eq_of_forall_exists_inclusion_eq
    (hPe : IsSectionElliptic ⟨P, hP⟩) (hm : 0 < m) (h : t + m ≤ s)
    {u : A.sobolevSpace s × B.sobolevSpace s}
    (hu : ∀ (k : ℝ) (hk : s ≤ k) (w : A.sobolevSpace k × B.sobolevSpace k),
      (A.inclusion hk w.1, B.inclusion hk w.2) = u →
        ∃ (htk : t ≤ k) (g : A'.sobolevSpace k × B'.sobolevSpace k),
          A.sobolevDifferentialOperatorProdCLM B A' B' hP h u =
            (A'.inclusion htk g.1, B'.inclusion htk g.2)) :
    ∃ v w, (A.ofContMDiffSection s v, B.ofContMDiffSection s w) = u := by
  obtain ⟨_, _, C, C', hC⟩ :=
    exists_sobolevDifferentialOperatorProdCLM_eq_comp A B A' B' (hP := hP) h
  obtain ⟨u, rfl⟩ := (A.sobolevSpaceProdEquiv B C s).surjective u
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- Elliptic regularity gains `m ≥ 1` derivatives at each step.
  have hstep (j : ℕ) : ∃ (k : ℝ) (_ : s + j ≤ k) (hk : s ≤ k) (w : C.sobolevSpace k),
      C.inclusion hk w = u := by
    induction j with
    | zero => exact ⟨s, by simp, le_rfl, u, C.toDistribution_injective s (by simp)⟩
    | succ j ih =>
      obtain ⟨k, hjk, hk, w, rfl⟩ := ih
      obtain ⟨htk, g, hg⟩ := hu k hk (A.sobolevSpaceProdEquiv B C k w)
        (A.sobolevSpaceProdEquiv_inclusion B C hk w).symm
      obtain ⟨g, rfl⟩ := (A'.sobolevSpaceProdEquiv B' C' k).surjective g
      rw [← A'.sobolevSpaceProdEquiv_inclusion B' C' htk, hC, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply] at hg
      have hg' := (A'.sobolevSpaceProdEquiv B' C' t).injective hg
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hg'
      obtain ⟨w', hw', -⟩ := hPe.exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq C C' h
        htk rfl (by linarith) hg'
      exact ⟨k + m, by push_cast; linarith, by linarith, w', hw'⟩
  obtain ⟨v, rfl⟩ :=
    C.exists_ofContMDiffSection_eq_of_forall_exists_inclusion_eq (u := u) fun q ↦ by
      obtain ⟨j, hj⟩ := exists_nat_ge (q - s)
      obtain ⟨k, hjk, hk, w, hw⟩ := hstep j
      exact ⟨k, by linarith, hk, w, hw⟩
  exact ⟨_, _, (A.sobolevSpaceProdEquiv_ofContMDiffSection B C v).symm⟩

end TauCeti.IsSectionElliptic
