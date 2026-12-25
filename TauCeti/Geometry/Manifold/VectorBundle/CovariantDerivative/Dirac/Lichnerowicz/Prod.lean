/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Lichnerowicz
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Prod

/-!
# The Lichnerowicz formula of a graded Clifford module

Let `V = V₁ ⊕ V₂` be a bundle of Clifford modules over a Riemannian manifold `M` whose Clifford
multiplication exchanges the summands, `c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)`, with a direct-sum
connection `∇¹ ⊕ ∇²` compatible with `c`. For the spinor bundle `W = W⁺ ⊕ W⁻` of a four-manifold
these are the Clifford multiplications `W⁻ → W⁺` and `W⁺ → W⁻`. This file reads the curvature
compatibility and the Lichnerowicz formula of `V` on the summands, with the smoothness hypotheses
placed on the two pieces `c₁` and `c₂`:

* the curvature of `∇¹ ⊕ ∇²` is a derivation of `c`,
  `R(u, v) (c(w) e) = c(R(u, v) w) e + c(w) R(u, v) e`
  (`CovariantDerivative.IsCliffordCompatible.curvatureTensor_prod_leibniz`);
* the chiral Dirac operators `D⁺ = ∑ᵢ c₂(eᵢ) ∇¹_{eᵢ}` and `D⁻ = ∑ᵢ c₁(eᵢ) ∇²_{eᵢ}` satisfy

  `D⁻ D⁺ σ = ∇*∇ σ + (Scal / 4) σ + (1 / 2) (∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) (σ, 0))₁`

  for a smooth section `σ` of `V₁`, where `K` is the twisting curvature of `∇¹ ⊕ ∇²`
  (`CovariantDerivative.IsCliffordCompatible.diracOperator_diracOperator_eq_of_prod`).

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 and §8.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {cov₁ : _root_.CovariantDerivative I F₁ V₁} {cov₂ : _root_.CovariantDerivative I F₂ V₂}
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

section Curvature

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  {covW : _root_.CovariantDerivative I G W} [ContMDiffCovariantDerivative covW ∞]
  {c : Π x, W x →L[ℝ] V₁ x × V₂ x →L[ℝ] V₁ x × V₂ x}
  {c₁ : Π x, W x →L[ℝ] V₂ x →L[ℝ] V₁ x} {c₂ : Π x, W x →L[ℝ] V₁ x →L[ℝ] V₂ x}

/-- **Curvature compatibility of a direct sum with an odd Clifford multiplication.** Let
`c(w) (s₁, s₂) = (c₁(w) s₂, c₂(w) s₁)` with `c₁` and `c₂` smooth. If `∇¹ ⊕ ∇²` is Clifford
compatible with `c` and `∇ᵂ`, then its curvature acts on `c` as a derivation:
`R(u, v) (c(w) e) = c(Rᵂ(u, v) w) e + c(w) R(u, v) e`. This is
`CovariantDerivative.IsCliffordCompatible.curvatureTensor_leibniz`, with the smoothness of `c` read
on its two pieces. -/
theorem IsCliffordCompatible.curvatureTensor_prod_leibniz
    (h : (cov₁.prod cov₂).IsCliffordCompatible covW c)
    (hc : ∀ x w s, c x w s = (c₁ x w s.2, c₂ x w s.1))
    (hc₁ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F₂ →L[ℝ] F₁)) ∞ (fun y ↦ TotalSpace.mk'
      (G →L[ℝ] F₂ →L[ℝ] F₁) (E := fun z ↦ W z →L[ℝ] V₂ z →L[ℝ] V₁ z) y (c₁ y)))
    (hc₂ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F₁ →L[ℝ] F₂)) ∞ (fun y ↦ TotalSpace.mk'
      (G →L[ℝ] F₁ →L[ℝ] F₂) (E := fun z ↦ W z →L[ℝ] V₁ z →L[ℝ] V₂ z) y (c₂ y)))
    (x : M) (u v : TangentSpace I x) (w : W x) (e : V₁ x × V₂ x) :
    (cov₁.prod cov₂).curvatureTensor x u v (c x w e) =
      c x (covW.curvatureTensor x u v w) e +
        c x w ((cov₁.prod cov₂).curvatureTensor x u v e) := by
  refine h.curvatureTensor_leibniz (V := V₁ ×ᵇ V₂) ?_ x u v w e
  -- Smoothness is tested on smooth sections.
  exact (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Y hY ↦
    (TauCeti.Manifold.contMDiff_hom_iff (V := V₁ ×ᵇ V₂) (W := V₁ ×ᵇ V₂) _).2 fun s hs ↦
      contMDiff_apply_apply_of_eq_prod_swap hc hc₁ hc₂ hY hs

end Curvature

/-- **The Lichnerowicz formula of a graded Clifford module.** Let
`c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)` with `c₁` and `c₂` smooth be a Clifford multiplication of
`T M` on `V₁ ⊕ V₂`, with `c(v)² = -⟪v, v⟫` at `x`, and let `∇¹ ⊕ ∇²` be Clifford compatible with `c`
and the Levi-Civita connection. Then for a smooth section `σ` of `V₁` and every orthonormal basis
`eᵢ` of `T_x M`, at `x`,

`D⁻ D⁺ σ = ∇*∇ σ + (Scal / 4) σ + (1 / 2) (∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ) (σ, 0))₁`,

where `D⁺` is the Dirac operator of `(∇¹, c₂)`, `D⁻` that of `(∇², c₁)`, and `K` is the twisting
curvature of `∇¹ ⊕ ∇²`. -/
theorem IsCliffordCompatible.diracOperator_diracOperator_eq_of_prod
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : Π x : M, TangentSpace I x →L[ℝ] V₁ x × V₂ x →L[ℝ] V₁ x × V₂ x}
    {c₁ : Π x : M, TangentSpace I x →L[ℝ] V₂ x →L[ℝ] V₁ x}
    {c₂ : Π x : M, TangentSpace I x →L[ℝ] V₁ x →L[ℝ] V₂ x}
    (h : (cov₁.prod cov₂).IsCliffordCompatible (leviCivitaConnection I M) c)
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1))
    (hc₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₂ →L[ℝ] F₁)) ∞ (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] F₂ →L[ℝ] F₁) (E := fun z ↦ TangentSpace I z →L[ℝ] V₂ z →L[ℝ] V₁ z) y (c₁ y)))
    (hc₂ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₁ →L[ℝ] F₂)) ∞ (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] F₁ →L[ℝ] F₂) (E := fun z ↦ TangentSpace I z →L[ℝ] V₁ z →L[ℝ] V₂ z) y (c₂ y)))
    {x : M} (hcl : ∀ v s, c x v (c x v s) = -⟪v, v⟫ • s) {σ : Π y : M, V₁ y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F₁)) ∞ (fun y ↦ TotalSpace.mk' F₁ y (σ y)))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov₂.diracOperator c₁ (cov₁.diracOperator c₂ σ) x =
      cov₁.roughLaplacian (leviCivitaConnection I M) σ x +
        ((leviCivitaConnection I M).scalarCurvature x / 4) • σ x +
          ((2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j)
            ((cov₁.prod cov₂).twistingCurvature c x (b i) (b j) (σ x, 0)))).1 := by
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, F₁ × F₂)) ∞
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (σ y, 0)) := fun y ↦
    Bundle.contMDiffAt_section_prod_iff.2 ⟨hσ y, Bundle.contMDiff_zeroSection ℝ V₂ y⟩
  have hL := diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature_add
    (V := V₁ ×ᵇ V₂) (cov := cov₁.prod cov₂) hcl hσ'
    (fun hv hτ ↦ (contMDiff_apply_apply_of_eq_prod_swap hc hc₁ hc₂ hv hτ).mdifferentiableAt
      (by simp))
    (fun hv hτ w ↦ (isCliffordCompatibleAt_iff _ _ _).1 ((isCliffordCompatible_iff _ _ _).1 h x)
      (hv.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) w) b
  rw [diracOperator_diracOperator_prod_apply hc, roughLaplacian_prod_apply _ _ _ hσ'] at hL
  exact congrArg Prod.fst hL

end CovariantDerivative
