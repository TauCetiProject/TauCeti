/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Transport

/-!
# The index of a real Cauchy–Riemann operator does not see the model fibre

The same family of complex vector spaces `U x` over a complex curve `M` can carry several vector
bundle structures, for instance with model fibres `Fin 1 → ℂ` and `ℂ`, related by a change of the
model fibre (`VectorBundle.ofModelFiberContinuousLinearEquiv`). A real Cauchy–Riemann operator on
`U` is one in either structure
(`TauCeti.IsRealCauchyRiemannOperator.ofModelFiberContinuousLinearEquiv`), but its Sobolev
realizations are built on the charts of the structure. This file shows that the
two realizations have the same index whenever the preferred trivializations of the two structures
differ by a fixed linear map of model fibres
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_of_continuousLinearMapAt_trivializationAt`),
as they do after a change of the model fibre
(`FiberBundle.trivializationAt_ofModelFiberContinuousLinearEquiv_continuousLinearMapAt`). The
identity of the fibres is then a smooth isomorphism between the two bundle structures, and the
index is invariant under transport along smooth bundle isomorphisms
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_sectionTransport_of_atlas`).

Line subbundles are built with model fibre `Fin 1 → ℂ`, while the zero counts for line bundles are
stated with model fibre `ℂ`; this is what lets the index results of the latter apply to the former.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℝ G]
  {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, Module ℂ (U x)]
  [∀ x, IsScalarTower ℝ ℂ (U x)] [∀ x, TopologicalSpace (U x)] [∀ x, IsTopologicalAddGroup (U x)]
  [∀ x, ContinuousSMul ℝ (U x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℂ F U]
  [TopologicalSpace (TotalSpace G U)] [FiberBundle G U] [VectorBundle ℂ G U]

local instance instVectorBundleRealModelFiberF : VectorBundle ℝ F U :=
  VectorBundle.restrictScalars ℝ ℂ F U

local instance instVectorBundleRealModelFiberG : VectorBundle ℝ G U :=
  VectorBundle.restrictScalars ℝ ℂ G U

variable [ContMDiffVectorBundle ∞ F U 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ G U 𝓘(ℝ, ℂ)]
  {D : (Π x : M, U x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] U x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (hD' : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ M) D)
  (hD's : ContMDiffCovariantDerivativeOn G ∞ D univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

include hD hDs hD' hD's in
/-- **The index does not see the model fibre.** Let the same family `U` carry two vector bundle
structures, with model fibres `F` and `G`, whose preferred trivializations differ by a fixed linear
map `L : F → G`. Then a smooth real Cauchy–Riemann operator has the same index in the two
structures, for any atlases and finite `p ≥ 1`. -/
theorem index_sobolevL_eq_of_continuousLinearMapAt_trivializationAt (L : F →L[ℝ] G)
    (hL : ∀ x₀ x, x ∈ (trivializationAt F U x₀).baseSet →
      (trivializationAt G U x₀).continuousLinearMapAt ℝ x =
        L.comp ((trivializationAt F U x₀).continuousLinearMapAt ℝ x))
    (A : FiniteBundleAtlas ℂ M F U) (B : FiniteBundleAtlas ℂ M G U) (hp_top : p ≠ ⊤) :
    (hD'.sobolevL B hD's μ p).index = (hD.sobolevL A hDs μ p).index := by
  let Φ : ∀ x, U x ≃L[ℂ] U x := fun x ↦ ContinuousLinearEquiv.refl ℂ (U x)
  -- In the preferred charts the identity of the fibres reads as the constant map `L`.
  have hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ U x →L[ℝ] U x) x
        ((Φ x).restrictScalars' ℝ : U x →L[ℝ] U x) := by
    intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, contMDiffAt_const (c := L) |>.congr_of_eventuallyEq ?_⟩
    filter_upwards [(trivializationAt F U x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F U x₀)] with x hx
    ext v
    simp only [ContinuousLinearMap.inCoordinates, Φ, hL x₀ x hx, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_restrictScalars', ContinuousLinearEquiv.coe_refl', id_eq,
      Trivialization.continuousLinearMapAt_symmL _ hx]
  rw [← index_sobolevL_sectionTransport_of_atlas μ p hΦ A hD hDs B hp_top]
  -- Transport along the identity is the operator itself.
  exact congrArg ContinuousLinearMap.index
    (sobolevL_congr μ p B _ _ hD' hD's (fun _ ↦ by simp [Φ]) hp_top)

end IsRealCauchyRiemannOperator

end TauCeti
