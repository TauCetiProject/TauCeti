/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification

/-!
# The smooth Hodge theory of a complexified real elliptic complex

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `V₀`, `V₁`, `V₂` smooth real vector bundles of finite rank over `M` with smooth
Riemannian metrics `g₀`, `g₁`, `g₂`. Consider real operators on smooth sections

`Γ(V₀) --P--> Γ(V₁) --Q--> Γ(V₂)`

with formal adjoints `P'` and `Q'` for `μ` and these metrics, in the sense of
`LinearMap.IsFormalAdjoint` for the copies `TauCeti.WithFiberMetric` of the bundles carrying the
metrics. The de Rham complex with the exterior derivative and the codifferential of a Riemannian
metric is the model example.

The analytic Hodge theory of elliptic complexes
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic`) is stated
for operators between complex bundles with Hermitian metrics. This file applies it to the
complexifications `P_ℂ`, `P'_ℂ`, `Q_ℂ`, `Q'_ℂ` (`ContMDiffSection.complexifyLinearMap`) acting
on the sections of the complexified bundles `ℂ ⊗ Vᵢ`, with the Hermitian metrics of the
complexifications of the `gᵢ`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`). For these, formal
adjunction of the real operators is the Hermitian adjoint identity of their complexifications
(`LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq`), and the real parts
of the Hermitian metrics form smooth Riemannian metrics. So if the complexified operators are
classical pseudodifferential operators of a common order `m > 0` and the Laplacian
`P_ℂ P'_ℂ + Q'_ℂ Q_ℂ` is elliptic of order `2 m`, then:

* every smooth section `f` of `ℂ ⊗ V₁` is `(P_ℂ P'_ℂ + Q'_ℂ Q_ℂ) w + h` for smooth sections `w` and
  `h` with `P'_ℂ h = 0` and `Q_ℂ h = 0`
  (`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker_of_isFormalAdjoint`);
* the smooth harmonic sections, killed by `P'_ℂ` and `Q_ℂ`, form a finite-dimensional space
  (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker_of_isFormalAdjoint`);
* if `Q ∘ P = 0`, every smooth section killed by `Q_ℂ` is the sum of an element of the range of
  `P_ℂ` and a smooth harmonic section
  (`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint`), and the
  cohomology `ker Q_ℂ ⧸ range P_ℂ` of the complexified complex of smooth sections is finite
  dimensional
  (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range_of_isFormalAdjoint`),
  of the dimension of the space of smooth harmonic sections
  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range_of_isFormalAdjoint`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {V₀ : M → Type*} [TopologicalSpace (TotalSpace F₀ V₀)] [∀ x, AddCommGroup (V₀ x)]
  [∀ x, Module ℝ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)] [∀ x, IsTopologicalAddGroup (V₀ x)]
  [∀ x, ContinuousSMul ℝ (V₀ x)] [FiberBundle F₀ V₀] [VectorBundle ℝ F₀ V₀]
  [ContMDiffVectorBundle ∞ F₀ V₀ 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V₀ x)] [∀ x, IsComplexificationTopology (V₀ x)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V₁ x)] [∀ x, IsComplexificationTopology (V₁ x)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V₂ x)] [∀ x, IsComplexificationTopology (V₂ x)]
  {g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F₀ V₀}
  {g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F₁ V₁}
  {g₂ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F₂ V₂}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯}
  {m : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

include hμ in
/-- All conclusions of the smooth Hodge theory
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic`) for the
complexified operators, with the Hermitian metrics of the complexified bundles. The work is to
install these metrics on the fibres `ℂ ⊗ Vᵢ` with the real structure that the smooth Hodge theory
reads off them, by restricting the complex scalars. -/
private theorem IsSectionClassicalElliptic.hodge_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic (2 * m)
      (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q))
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : complexifyLinearMap P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : complexifyLinearMap Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).toLinearMap ∘ₗ P' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQQ' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hm : 0 < m) :
    (∀ f : Cₛ^∞⟮I₀; Complexification F₁, fun x ↦ ℂ ⊗[ℝ] V₁ x⟯, ∃ w,
      f - (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q) w ∈
      LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q)) ∧
    FiniteDimensional ℂ
      ↥(LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q)) ∧
    (Q ∘ₗ P = 0 →
      LinearMap.ker (complexifyLinearMap Q) = LinearMap.range (complexifyLinearMap P) ⊔
        (LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q)) ∧
      FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap Q) ⧸
          (LinearMap.range (complexifyLinearMap P)).comap
            (LinearMap.ker (complexifyLinearMap Q)).subtype) ∧
      Module.finrank ℂ (LinearMap.ker (complexifyLinearMap Q) ⧸
          (LinearMap.range (complexifyLinearMap P)).comap
            (LinearMap.ker (complexifyLinearMap Q)).subtype) =
        Module.finrank ℂ
          ↥(LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q))) := by
  -- The real vector bundle structures of the complexified bundles, with their real scalars.
  have hV₀ : VectorBundle ℝ (Complexification F₀) (fun x ↦ ℂ ⊗[ℝ] V₀ x) := inferInstance
  have hV₁ : VectorBundle ℝ (Complexification F₁) (fun x ↦ ℂ ⊗[ℝ] V₁ x) := inferInstance
  have hV₂ : VectorBundle ℝ (Complexification F₂) (fun x ↦ ℂ ⊗[ℝ] V₂ x) := inferInstance
  have hS₀ : ContMDiffVectorBundle ∞ (Complexification F₀) (fun x ↦ ℂ ⊗[ℝ] V₀ x) I₀ :=
    inferInstance
  have hS₁ : ContMDiffVectorBundle ∞ (Complexification F₁) (fun x ↦ ℂ ⊗[ℝ] V₁ x) I₀ :=
    inferInstance
  have hS₂ : ContMDiffVectorBundle ∞ (Complexification F₂) (fun x ↦ ℂ ⊗[ℝ] V₂ x) I₀ :=
    inferInstance
  have hc₀ := g₀.continuousFiberNorm_complexification
  have hc₁ := g₁.continuousFiberNorm_complexification
  have hc₂ := g₂.continuousFiberNorm_complexification
  -- The Hermitian metrics of the complexifications, and the real scalars obtained from them by
  -- restricting the complex scalars, as the smooth Hodge theory reads them. These real
  -- structures agree definitionally with the ones above, which transfers the bundle instances.
  let := fun x ↦ g₀.complexificationNormedAddCommGroup x
  let := fun x ↦ g₀.complexificationInnerProductSpace x
  let := fun x ↦ g₁.complexificationNormedAddCommGroup x
  let := fun x ↦ g₁.complexificationInnerProductSpace x
  let := fun x ↦ g₂.complexificationNormedAddCommGroup x
  let := fun x ↦ g₂.complexificationInnerProductSpace x
  let : NormedSpace ℝ (Complexification F₀) := NormedSpace.complexToReal
  let : NormedSpace ℝ (Complexification F₁) := NormedSpace.complexToReal
  let : NormedSpace ℝ (Complexification F₂) := NormedSpace.complexToReal
  let : ∀ x, Module ℝ (ℂ ⊗[ℝ] V₀ x) := fun x ↦
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V₀ x)).toModule
  let : ∀ x, Module ℝ (ℂ ⊗[ℝ] V₁ x) := fun x ↦
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V₁ x)).toModule
  let : ∀ x, Module ℝ (ℂ ⊗[ℝ] V₂ x) := fun x ↦
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V₂ x)).toModule
  have : VectorBundle ℝ (Complexification F₀) (fun x ↦ ℂ ⊗[ℝ] V₀ x) := hV₀
  have : VectorBundle ℝ (Complexification F₁) (fun x ↦ ℂ ⊗[ℝ] V₁ x) := hV₁
  have : VectorBundle ℝ (Complexification F₂) (fun x ↦ ℂ ⊗[ℝ] V₂ x) := hV₂
  have : ContMDiffVectorBundle ∞ (Complexification F₀) (fun x ↦ ℂ ⊗[ℝ] V₀ x) I₀ := hS₀
  have : ContMDiffVectorBundle ∞ (Complexification F₁) (fun x ↦ ℂ ⊗[ℝ] V₁ x) I₀ := hS₁
  have : ContMDiffVectorBundle ∞ (Complexification F₂) (fun x ↦ ℂ ⊗[ℝ] V₂ x) I₀ := hS₂
  -- The real part of the Hermitian metric of `ℂ ⊗ V₁` is its smooth complexified metric.
  have hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (ℂ ⊗[ℝ] V₁ x)
      IsContMDiffRiemannianBundle I₀ ∞ (Complexification F₁) (fun x ↦ ℂ ⊗[ℝ] V₁ x) :=
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (ℂ ⊗[ℝ] V₁ x)
    ⟨⟨g₁.complexification.inner, g₁.complexification.contMDiff, fun x v w ↦
      (real_inner_eq_re_inner ℂ v w).trans (g₁.re_inner_complexificationInnerProductSpace x v w)⟩⟩
  -- Formal adjunction of the real operators is the Hermitian adjoint identity.
  have hPP'ℂ := LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPP'
  have hQQ'ℂ := LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hQQ'
  refine ⟨hΔ.exists_sub_mem_ker_inf_ker hμ hF hP hP' hQ hQ' hPP'ℂ hQQ'ℂ hm,
    hΔ.finiteDimensional_ker_inf_ker hμ hF hP hP' hQ hQ' hPP'ℂ hQQ'ℂ hm, fun hQP ↦ ?_⟩
  have hQPℂ : complexifyLinearMap Q ∘ₗ complexifyLinearMap P = 0 := by
    rw [← complexifyLinearMap_comp, hQP, map_zero]
  exact ⟨hΔ.ker_eq_range_sup_ker_inf_ker hμ hF hP hP' hQ hQ' hPP'ℂ hQQ'ℂ hQPℂ hm,
    hΔ.finiteDimensional_ker_quotient_range hμ hF hP hP' hQ hQ' hPP'ℂ hQQ'ℂ hQPℂ hm,
    hΔ.finrank_ker_quotient_range hμ hF hP hP' hQ hQ' hPP'ℂ hQQ'ℂ hQPℂ hm⟩

include hμ in
/-- **The smooth Hodge decomposition of a complexified elliptic complex.** Let `P' : Γ(V₁) → Γ(V₀)`
and `Q' : Γ(V₂) → Γ(V₁)` be formal adjoints of the real operators `P : Γ(V₀) → Γ(V₁)` and
`Q : Γ(V₁) → Γ(V₂)` for `μ` and smooth Riemannian metrics `g₀`, `g₁`, `g₂`. If their
complexifications are classical pseudodifferential operators of order `m > 0` and the Laplacian
`P_ℂ P'_ℂ + Q'_ℂ Q_ℂ` is elliptic of order `2 m`, then every smooth section `f` of `ℂ ⊗ V₁` is
`(P_ℂ P'_ℂ + Q'_ℂ Q_ℂ) w + h` for smooth sections `w` and `h` of `ℂ ⊗ V₁` with `P'_ℂ h = 0` and
`Q_ℂ h = 0`. -/
theorem IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic (2 * m)
      (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q))
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : complexifyLinearMap P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : complexifyLinearMap Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).toLinearMap ∘ₗ P' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQQ' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hm : 0 < m) (f : Cₛ^∞⟮I₀; Complexification F₁, fun x ↦ ℂ ⊗[ℝ] V₁ x⟯) :
    ∃ w, f - (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q) w ∈
      LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q) :=
  (hΔ.hodge_of_isFormalAdjoint hμ hP hP' hQ hQ' hPP' hQQ' hm).1 f

include hμ in
/-- **The smooth harmonic sections of a complexified elliptic complex form a finite-dimensional
space.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker_of_isFormalAdjoint`, the smooth
sections `h` of `ℂ ⊗ V₁` with `P'_ℂ h = 0` and `Q_ℂ h = 0` form a finite-dimensional complex
vector space. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic (2 * m)
      (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q))
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : complexifyLinearMap P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : complexifyLinearMap Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).toLinearMap ∘ₗ P' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQQ' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hm : 0 < m) :
    FiniteDimensional ℂ
      ↥(LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q)) :=
  (hΔ.hodge_of_isFormalAdjoint hμ hP hP' hQ hQ' hPP' hQQ' hm).2.1

include hμ in
/-- **Closed sections of a complexified elliptic complex are exact up to harmonic sections.**
Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker_of_isFormalAdjoint`, if moreover
`Q ∘ P = 0`, every smooth section of `ℂ ⊗ V₁` killed by `Q_ℂ` is the sum of an element
of the range of `P_ℂ` and a smooth harmonic section, killed by `P'_ℂ` and `Q_ℂ`. -/
theorem IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic (2 * m)
      (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q))
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : complexifyLinearMap P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : complexifyLinearMap Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).toLinearMap ∘ₗ P' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQQ' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQP : Q ∘ₗ P = 0) (hm : 0 < m) :
    LinearMap.ker (complexifyLinearMap Q) = LinearMap.range (complexifyLinearMap P) ⊔
      (LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q)) :=
  ((hΔ.hodge_of_isFormalAdjoint hμ hP hP' hQ hQ' hPP' hQQ' hm).2.2 hQP).1

include hμ in
/-- **The cohomology of a complexified elliptic complex is finite dimensional.** Under the
hypotheses of `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint`,
the cohomology `ker Q_ℂ ⧸ range P_ℂ` of the complexified complex of smooth sections at `ℂ ⊗ V₁` is
finite dimensional. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic (2 * m)
      (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q))
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : complexifyLinearMap P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : complexifyLinearMap Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).toLinearMap ∘ₗ P' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQQ' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQP : Q ∘ₗ P = 0) (hm : 0 < m) :
    FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap Q) ⧸
        (LinearMap.range (complexifyLinearMap P)).comap
          (LinearMap.ker (complexifyLinearMap Q)).subtype) :=
  ((hΔ.hodge_of_isFormalAdjoint hμ hP hP' hQ hQ' hPP' hQQ' hm).2.2 hQP).2.1


include hμ in
/-- **The cohomology of a complexified elliptic complex is represented by harmonic sections.**
Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint`, the
cohomology `ker Q_ℂ ⧸ range P_ℂ` of the complexified complex of smooth sections at `ℂ ⊗ V₁` has the
dimension of the space of smooth harmonic sections, killed by `P'_ℂ` and `Q_ℂ`, which is finite
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker_of_isFormalAdjoint`). -/
theorem IsSectionClassicalElliptic.finrank_ker_quotient_range_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic (2 * m)
      (complexifyLinearMap P ∘ₗ complexifyLinearMap P' +
        complexifyLinearMap Q' ∘ₗ complexifyLinearMap Q))
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : complexifyLinearMap P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : complexifyLinearMap Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₀.toContinuousRiemannianMetric).toLinearMap ∘ₗ P' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQQ' : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₁.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g₂.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQP : Q ∘ₗ P = 0) (hm : 0 < m) :
    Module.finrank ℂ (LinearMap.ker (complexifyLinearMap Q) ⧸
        (LinearMap.range (complexifyLinearMap P)).comap
          (LinearMap.ker (complexifyLinearMap Q)).subtype) =
      Module.finrank ℂ
        ↥(LinearMap.ker (complexifyLinearMap P') ⊓ LinearMap.ker (complexifyLinearMap Q)) :=
  ((hΔ.hodge_of_isFormalAdjoint hμ hP hP' hQ hQ' hPP' hQQ' hm).2.2 hQP).2.2

end TauCeti
