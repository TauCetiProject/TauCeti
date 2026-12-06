/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual

/-!
# Density transposes of continuous linear maps between bundle tests

Let `M` and `N` be smooth manifolds with finite-dimensional models, with density lines `|Λ|_M` and
`|Λ|_N`, and let `V → M` and `W → N` be smooth real vector bundles. A **density transpose** of a
continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle tests is a continuous linear map
`B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` between the dual-density tests with

`∫ (B φ) (t) = ∫ φ (A t)`

for every dual-density test `φ` of `V` and every test `t` of `W`
(`ContinuousLinearMap.IsDensityTranspose`). The integrals are integrals of compactly supported
densities (`TauCeti.integralDensity`), with no choice of measure or metric. The density transpose
is the operator through which `A` acts on distributional sections of `W`, which are functionals on
the dual-density tests.

When `N` is a boundaryless Hausdorff `σ`-compact manifold and `W` has finite rank, a density
transpose is unique when it exists (`ContinuousLinearMap.IsDensityTranspose.unique`), since a
dual-density test is determined by its pairings with the bundle tests
(`TauCeti.BundleTest.ofSectionApplyCLM_injective`). The density transpose
`ContinuousLinearMap.densityTranspose` picks it, and is `0` if there is none. This mirrors
`LinearMap.IsDensityTranspose` and `LinearMap.densityTranspose` for operators on all smooth
sections.

## Main declarations

* `ContinuousLinearMap.IsDensityTranspose`: `B` is a density transpose of `A`.
* `ContinuousLinearMap.densityTranspose`: the density transpose of a continuous linear map between
  bundle tests, when there is one, and `0` otherwise.
* `ContinuousLinearMap.integralDensity_densityTranspose_apply`: its defining identity.
* `ContinuousLinearMap.IsDensityTranspose.unique`: a density transpose is unique.
* `ContinuousLinearMap.IsDensityTranspose.densityTranspose_eq_iff`: the defining identity
  characterizes the density transpose.
* `ContinuousLinearMap.IsDensityTranspose.comp`, `ContinuousLinearMap.densityTranspose_comp`:
  density transposition reverses composition.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (operators between sections of vector bundles and their transposes on
  dual-density sections).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace ContinuousLinearMap

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- A continuous linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` between the
dual-density tests is a *density transpose* of a continuous linear map `A : Γ_c(W) → Γ_c(V)`
between bundle tests if `∫ (B φ) (t) = ∫ φ (A t)` for every dual-density test `φ` of `V` and every
test `t` of `W`. The integrals are integrals of densities (`TauCeti.integralDensity`), with no
choice of measure or metric. This mirrors `LinearMap.IsDensityTranspose` for operators on all
smooth sections. -/
def IsDensityTranspose (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W) : Prop :=
  ∀ φ t, integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x)

open Classical in
/-- The **density transpose** `Aᵗ` of a continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle
tests: a continuous linear map between the dual-density tests with `∫ (Aᵗ φ) (t) = ∫ φ (A t)`
(`ContinuousLinearMap.IsDensityTranspose`), if there is one, and `0` otherwise. It is unique when
it exists (`ContinuousLinearMap.IsDensityTranspose.unique`). This mirrors
`LinearMap.densityTranspose`, the density transpose of an operator on all smooth sections. -/
def densityTranspose (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W :=
  if h : ∃ B, A.IsDensityTranspose B then h.choose else 0

variable {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
  {B B₁ : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}

/-- Unfolding `ContinuousLinearMap.IsDensityTranspose`: `B` is a density transpose of `A` if and
only if `∫ (B φ) (t) = ∫ φ (A t)` for every dual-density test `φ` of `V` and every test `t` of
`W`. -/
theorem isDensityTranspose_iff : A.IsDensityTranspose B ↔
    ∀ φ t, integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x) :=
  Iff.rfl

/-- A continuous linear map between bundle tests without a density transpose has density
transpose `0` by convention. -/
theorem densityTranspose_eq_zero_of_not_exists (h : ¬∃ B, A.IsDensityTranspose B) :
    A.densityTranspose = 0 := by
  simp only [densityTranspose, h, ↓reduceDIte]

/-- If `A` has a density transpose, then `ContinuousLinearMap.densityTranspose A` is one. -/
theorem IsDensityTranspose.isDensityTranspose_densityTranspose (h : A.IsDensityTranspose B) :
    A.IsDensityTranspose A.densityTranspose := by
  have h' : ∃ B, A.IsDensityTranspose B := ⟨B, h⟩
  simp only [densityTranspose, h', ↓reduceDIte]
  exact h'.choose_spec

/-- **The defining identity of the density transpose**: if `A` has a density transpose, then
`∫ (Aᵗ φ) (t) = ∫ φ (A t)` for every dual-density test `φ` of `V` and every test `t` of `W`. -/
theorem integralDensity_densityTranspose_apply (hA : ∃ B, A.IsDensityTranspose B)
    (φ : DualDensityTest I M F V) (t : BundleTest J F' W) :
    integralDensity (fun y ↦ A.densityTranspose φ y (t y)) =
      integralDensity fun x ↦ φ x (A t x) :=
  hA.choose_spec.isDensityTranspose_densityTranspose φ t

section Comp

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H'' L] [IsManifold K ∞ L]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [ContMDiffVectorBundle ∞ F'' U K]
  {R : BundleTest I F V →L[ℝ] BundleTest K F'' U}
  {S : DualDensityTest K L F'' U →L[ℝ] DualDensityTest I M F V}

/-- **Density transposition reverses composition.** If `B` is a density transpose of `A` and `S`
one of `R`, then `B ∘ S` is a density transpose of `R ∘ A`. Unlike
`LinearMap.IsDensityTranspose.comp`, no support condition is needed, since the pairings of
bundle tests with dual-density tests are always defined. -/
theorem IsDensityTranspose.comp (hR : R.IsDensityTranspose S) (hA : A.IsDensityTranspose B) :
    (R ∘L A).IsDensityTranspose (B ∘L S) := fun φ t ↦
  (hA (S φ) t).trans (hR φ (A t))

end Comp

end

section Uniqueness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
  {B B₁ B₂ : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}

/-- **Uniqueness of the density transpose**: a continuous linear map between bundle tests has at
most one density transpose, since a dual-density test is determined by its pairings with the
bundle tests (`TauCeti.BundleTest.ofSectionApplyCLM_injective`). -/
theorem IsDensityTranspose.unique (h₁ : A.IsDensityTranspose B₁) (h₂ : A.IsDensityTranspose B₂) :
    B₁ = B₂ := by
  refine ext fun φ ↦ BundleTest.ofSectionApplyCLM_injective (ext fun t ↦ ?_)
  rw [BundleTest.ofSectionApplyCLM_apply, BundleTest.ofSectionApplyCLM_apply,
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    h₁, h₂]

/-- A density transpose of `A` is `ContinuousLinearMap.densityTranspose A`. -/
theorem IsDensityTranspose.densityTranspose_eq (h : A.IsDensityTranspose B) :
    A.densityTranspose = B :=
  h.isDensityTranspose_densityTranspose.unique h

/-- If `A` has a density transpose, then `ContinuousLinearMap.densityTranspose A` is characterized
as the density transpose of `A`. -/
theorem IsDensityTranspose.densityTranspose_eq_iff (h : A.IsDensityTranspose B) :
    A.densityTranspose = B₁ ↔ A.IsDensityTranspose B₁ := by
  rw [h.densityTranspose_eq]
  exact ⟨fun h' ↦ h' ▸ h, h.unique⟩

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H'' L] [IsManifold K ∞ L]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [ContMDiffVectorBundle ∞ F'' U K] {R : BundleTest I F V →L[ℝ] BundleTest K F'' U}

/-- **Density transposition reverses composition.** If `A : Γ_c(W) → Γ_c(V)` and
`R : Γ_c(V) → Γ_c(U)` have density transposes, then the density transpose of `R ∘ A` is
`Aᵗ ∘ Rᵗ`. -/
theorem densityTranspose_comp (hR : ∃ S, R.IsDensityTranspose S)
    (hA : ∃ B, A.IsDensityTranspose B) :
    (R ∘L A).densityTranspose = A.densityTranspose ∘L R.densityTranspose :=
  (hR.choose_spec.isDensityTranspose_densityTranspose.comp
    hA.choose_spec.isDensityTranspose_densityTranspose).densityTranspose_eq

end Uniqueness

end ContinuousLinearMap
