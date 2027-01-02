/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.CompactSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Frechet

/-!
# Operators from bundle tests to smooth sections and compactly supported distributional sections

Let `M` and `N` be smooth manifolds with finite-dimensional models, with density lines `|Λ|_M` and
`|Λ|_N`, and let `V → M` and `W → N` be smooth real vector bundles. Consider a linear map
`A : Γ_c(W) → Γ(V)` from the bundle tests of `W` to the smooth sections of `V`. An example is an
integral operator with smooth kernel: its values need not have compact support. A **density
transpose** of `A` is a linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ(Hom(W, |Λ|_N))` with

`∫ (B φ) (t) = ∫ φ (A t)`

for every dual-density test `φ` of `V` and every test `t` of `W`
(`LinearMap.IsTestDensityTranspose`).
This is the analogue of `ContinuousLinearMap.IsDensityTranspose`, for operators between bundle
tests, and as there the integrals involve no choice of measure or metric.

The values of a density transpose need not have compact support, so a distributional section `T` of
`W`, a functional on the dual-density tests, cannot be applied to them in general. It can when `T`
has compact support: `A` sends `T` to the distributional section

`φ ↦ T (g Aᵗ φ)`

of `V`, where `g` is a smooth function with compact support equal to `1` near the support of `T`
(`LinearMap.extendCompactlySupportedBundleDistribution`). The choice of `g` does not matter.

No continuity is assumed of `A` or of its transpose. The transpose is automatically continuous after
a cutoff: for each `g` as above the map `φ ↦ g Aᵗ φ` between the dual-density tests is continuous
(`LinearMap.cutoffTestDensityTranspose`), by the closed graph theorem.

## Main declarations

* `LinearMap.IsTestDensityTranspose`, `LinearMap.testDensityTranspose`: density transposes of a
  linear map from bundle tests to smooth sections, and the chosen one, `0` if there is none, with
  its defining identity (`LinearMap.integralDensity_testDensityTranspose_apply`). It is unique
  (`LinearMap.IsTestDensityTranspose.unique`), since a smooth section of `Hom(W, |Λ|_N)` is
  determined by its pairings with the tests (`TauCeti.eq_of_forall_integralDensity_apply_eq`).
  It is compatible with sums, real multiples and composites on the left
  (`LinearMap.testDensityTranspose_add`, `LinearMap.testDensityTranspose_smul`,
  `LinearMap.testDensityTranspose_comp_left`).
* `LinearMap.exists_isTestDensityTranspose`: density transposes exist as soon as they exist on the
  tests supported in each compact set, since the local transposes glue
  (`TauCeti.exists_forall_integralDensity_apply_eq`).
* `LinearMap.cutoffTestDensityTranspose`: the continuous linear map `φ ↦ g Aᵗ φ`.
* `LinearMap.extendCompactlySupportedBundleDistribution`: the action of `A` on compactly supported
  distributional sections, computed by any cutoff
  (`LinearMap.extendCompactlySupportedBundleDistribution_apply`). After a cutoff it is the
  transpose of `φ ↦ g Aᵗ φ`
  (`LinearMap.extendCompactlySupportedBundleDistribution_cutoffDualCLM_apply`), so it is continuous
  on the distributional sections supported in a fixed compact set
  (`LinearMap.exists_forall_extendCompactlySupportedBundleDistribution_eq`). When `A` has a
  density transpose, it extends `A`
  (`LinearMap.extendCompactlySupportedBundleDistribution_ofSection`); when it has none, the action
  is `0` (`LinearMap.extendCompactlySupportedBundleDistribution_eq_zero_of_not_exists`). It is
  additive in operators with density transposes and homogeneous in all operators
  (`LinearMap.extendCompactlySupportedBundleDistribution_add`,
  `LinearMap.extendCompactlySupportedBundleDistribution_sub`,
  `LinearMap.extendCompactlySupportedBundleDistribution_smul`).
* `LinearMap.extendCompactlySupportedBundleDistribution_eq_extendBundleDistributionCLM`: for a map
  between bundle tests this is `ContinuousLinearMap.extendBundleDistributionCLM`.
* `LinearMap.smulLeftDualCLM_extendCompactlySupportedBundleDistribution`: `f (A T) = (f A g) T`,
  when `f A g` is a map between bundle tests.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.3 (distributions with compact support act on all smooth functions), §5.2 (the
  kernel of the transpose) and §6.3 (operators between sections of vector bundles and their
  transposes on dual-density sections).
-/

public section

noncomputable section

open Bundle Filter Set TauCeti Topology
open scoped Manifold ContDiff CompactConvergenceCLM

namespace LinearMap

section Defs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ(Hom(W, |Λ|_N))` is a *density transpose* of a linear
map `A : Γ_c(W) → Γ(V)` from the bundle tests to the smooth sections if
`∫ (B φ) (t) = ∫ φ (A t)` for every dual-density test `φ` of `V` and every test `t` of `W`. The
values of `A` and `B` need not have compact support, but in each integral one of the two factors
is a test. This is the analogue of `ContinuousLinearMap.IsDensityTranspose`, for operators between
bundle tests. -/
def IsTestDensityTranspose (A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (B : DualDensityTest I M F V →ₗ[ℝ]
      Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯) : Prop :=
  ∀ φ t, integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x)

open Classical in
/-- The **density transpose** `Aᵗ` of a linear map `A : Γ_c(W) → Γ(V)` from the bundle tests to the
smooth sections: a linear map from the dual-density tests of `V` to the smooth sections of
`Hom(W, |Λ|_N)` with `∫ (Aᵗ φ) (t) = ∫ φ (A t)` (`LinearMap.IsTestDensityTranspose`), if there is
one, and `0` otherwise. It is unique when it exists (`LinearMap.IsTestDensityTranspose.unique`). -/
def testDensityTranspose (A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) :
    DualDensityTest I M F V →ₗ[ℝ] Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯ :=
  if h : ∃ B, A.IsTestDensityTranspose B then h.choose else 0

variable {A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
  {B : DualDensityTest I M F V →ₗ[ℝ] Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯}

/-- Unfolding `LinearMap.IsTestDensityTranspose`. -/
theorem isTestDensityTranspose_iff : A.IsTestDensityTranspose B ↔
    ∀ φ t, integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x) :=
  Iff.rfl

/-- A linear map from bundle tests to smooth sections without a density transpose has density
transpose `0` by convention. -/
theorem testDensityTranspose_eq_zero_of_not_exists (h : ¬∃ B, A.IsTestDensityTranspose B) :
    A.testDensityTranspose = 0 := by
  simp only [testDensityTranspose, h, ↓reduceDIte]

/-- If `A` has a density transpose, then `LinearMap.testDensityTranspose A` is one. -/
theorem IsTestDensityTranspose.isTestDensityTranspose_testDensityTranspose
    (h : A.IsTestDensityTranspose B) : A.IsTestDensityTranspose A.testDensityTranspose := by
  have h' : ∃ B, A.IsTestDensityTranspose B := ⟨B, h⟩
  simp only [testDensityTranspose, h', ↓reduceDIte]
  exact h'.choose_spec

/-- **The defining identity of the density transpose**: if `A` has a density transpose, then
`∫ (Aᵗ φ) (t) = ∫ φ (A t)` for every dual-density test `φ` of `V` and every test `t` of `W`. -/
theorem integralDensity_testDensityTranspose_apply (hA : ∃ B, A.IsTestDensityTranspose B)
    (φ : DualDensityTest I M F V) (t : BundleTest J F' W) :
    integralDensity (fun y ↦ A.testDensityTranspose φ y (t y)) =
      integralDensity fun x ↦ φ x (A t x) :=
  hA.choose_spec.isTestDensityTranspose_testDensityTranspose φ t

/-- If the values of `A : Γ_c(W) → Γ(V)` are those of a continuous linear map `R : Γ_c(W) → Γ_c(V)`
between bundle tests which has a density transpose, then `A` has the same density transpose, with
values regarded as smooth sections. -/
theorem _root_.ContinuousLinearMap.IsDensityTranspose.exists_isTestDensityTranspose
    [ContMDiffVectorBundle ∞ F' W J] [ContMDiffVectorBundle ∞ F V I]
    {R : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {S : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W} (h : R.IsDensityTranspose S)
    (hA : ∀ t x, A t x = R t x) :
    ∃ B, A.IsTestDensityTranspose B ∧ ∀ φ y, B φ y = S φ y :=
  ⟨{ toFun φ := BundleTest.toSection ℝ J (F' →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) (S φ)
     map_add' φ ψ := by rw [map_add, map_add]
     map_smul' c φ := ContMDiffSection.ext fun y ↦ by simp },
    fun φ t ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BundleTest.toSection_apply, hA]
      exact ContinuousLinearMap.isDensityTranspose_iff.1 h φ t,
    fun φ y ↦ BundleTest.toSection_apply (S φ) y⟩

section Comp

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H'' L] [IsManifold K ∞ L]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]

/-- **The density transpose of a composite with an operator on all smooth sections.** Let
`Q : Γ(V) → Γ(U)` be a linear map with a transpose `S` between the dual-density tests, in the sense
that `∫ (S χ) (s) = ∫ χ (Q s)` for every smooth section `s` of `V`, compactly supported or not. If
`B` is a density transpose of `A : Γ_c(W) → Γ(V)`, then `B ∘ S` is one of `Q ∘ A`. -/
theorem IsTestDensityTranspose.comp_left (hA : A.IsTestDensityTranspose B)
    {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮K; F'', U⟯}
    {S : DualDensityTest K L F'' U →ₗ[ℝ] DualDensityTest I M F V}
    (hQ : ∀ χ s, integralDensity (fun x ↦ S χ x (s x)) = integralDensity fun z ↦ χ z (Q s z)) :
    (Q ∘ₗ A).IsTestDensityTranspose (B ∘ₗ S) := fun χ t ↦
  (hA (S χ) t).trans (hQ χ (A t))

end Comp

/-! ### Linearity -/

/-- Pairing the smooth sections of `Hom(W, |Λ|)` with a fixed test, as a linear map. -/
private def integralDensityPairing (t : BundleTest J F' W) :
    Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯ →ₗ[ℝ] ℝ where
  toFun σ := integralDensity fun y ↦ σ y (t y)
  map_add' σ τ := by
    have h (σ : Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯) :
        IntegrableDensity fun y ↦ σ y (t y) := by
      simpa only [BundleTest.toSection_apply] using
        (BundleTest.toSection ℝ J F' W t).integrableDensity_apply_apply σ
          (.inl (BundleTest.mem_range_toSection.1 (LinearMap.mem_range_self _ t)))
    rw [← integralDensity_add (h σ) (h τ)]
    exact congrArg integralDensity (funext fun y ↦ by simp)
  map_smul' c σ := by
    rw [RingHom.id_apply, smul_eq_mul, ← integralDensity_smul]
    exact congrArg integralDensity (funext fun y ↦ by simp)

private theorem integralDensityPairing_apply (t : BundleTest J F' W)
    (σ : Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯) :
    integralDensityPairing t σ = integralDensity fun y ↦ σ y (t y) :=
  rfl

/-- A real multiple `c • B` of a density transpose `B` of `A` is a density transpose of `c • A`. -/
theorem IsTestDensityTranspose.smul (h : A.IsTestDensityTranspose B) (c : ℝ) :
    (c • A).IsTestDensityTranspose (c • B) := fun φ t ↦ by
  have hl : (fun y ↦ (c • B) φ y (t y)) = c • fun y ↦ B φ y (t y) := by
    ext1 y; simp
  have hr : (fun x ↦ φ x ((c • A) t x)) = c • fun x ↦ φ x (A t x) := by
    ext1 x; simp
  rw [hl, hr, integralDensity_smul, integralDensity_smul, h φ t]

/-- **Density transposition is compatible with sums.** If `B` is a density transpose of `A` and `B'`
one of `A'`, then `B + B'` is a density transpose of `A + A'`. -/
theorem IsTestDensityTranspose.add {A' : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    {B' : DualDensityTest I M F V →ₗ[ℝ]
      Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯}
    (h : A.IsTestDensityTranspose B) (h' : A'.IsTestDensityTranspose B') :
    (A + A').IsTestDensityTranspose (B + B') := fun φ t ↦ by
  borelize E
  have hφ (s : Cₛ^∞⟮I; F, V⟯) :=
    (s.contMDiff.continuous.locallyIntegrableSection I).integrableDensity φ
  have hr : (fun x ↦ φ x ((A + A') t x)) = (fun x ↦ φ x (A t x)) + fun x ↦ φ x (A' t x) := by
    ext1 x; simp
  rw [← integralDensityPairing_apply, LinearMap.add_apply, map_add, integralDensityPairing_apply,
    integralDensityPairing_apply, h φ t, h' φ t, hr, integralDensity_add (hφ _) (hφ _)]

/-! ### The cut off transpose -/

variable (A) in
/-- The linear map `φ ↦ g Aᵗ φ` between the dual-density tests. -/
private def cutoffAux (g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯) (hg : HasCompactSupport g) :
    DualDensityTest I M F V →ₗ[ℝ] DualDensityTest J N F' W where
  toFun φ := BundleTest.cutoff (F' →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) g hg
    (A.testDensityTranspose φ)
  map_add' φ ψ := BundleTest.ext fun y ↦ by simp
  map_smul' c φ := BundleTest.ext fun y ↦ by simp [smul_comm c (g y)]

private theorem cutoffAux_apply (g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯) (hg : HasCompactSupport g)
    (φ : DualDensityTest I M F V) :
    cutoffAux A g hg φ = BundleTest.cutoff (F' →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) g hg
      (A.testDensityTranspose φ) :=
  rfl

end Defs

/-! ### Uniqueness -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [J.Boundaryless] [T2Space N] [SigmaCompactSpace N] [FiniteDimensional ℝ F']

variable {A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
  {B B₁ B₂ : DualDensityTest I M F V →ₗ[ℝ]
    Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯}

/-- **Uniqueness of the density transpose** of a linear map from bundle tests to smooth
sections. -/
theorem IsTestDensityTranspose.unique (h₁ : A.IsTestDensityTranspose B₁)
    (h₂ : A.IsTestDensityTranspose B₂) : B₁ = B₂ :=
  LinearMap.ext fun φ ↦ eq_of_forall_integralDensity_apply_eq fun t ↦ (h₁ φ t).trans (h₂ φ t).symm

/-- A density transpose of `A` is `LinearMap.testDensityTranspose A`. -/
theorem IsTestDensityTranspose.testDensityTranspose_eq (h : A.IsTestDensityTranspose B) :
    A.testDensityTranspose = B :=
  h.isTestDensityTranspose_testDensityTranspose.unique h

/-- **The density transpose of a sum** of operators with density transposes is the sum of their
density transposes: `(A + A')ᵗ = Aᵗ + A'ᵗ`. -/
theorem testDensityTranspose_add {A' : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    (hA : ∃ B, A.IsTestDensityTranspose B) (hA' : ∃ B, A'.IsTestDensityTranspose B) :
    (A + A').testDensityTranspose = A.testDensityTranspose + A'.testDensityTranspose :=
  (hA.choose_spec.isTestDensityTranspose_testDensityTranspose.add
    hA'.choose_spec.isTestDensityTranspose_testDensityTranspose).testDensityTranspose_eq

/-- **The density transpose of a real multiple**: `(c A)ᵗ = c Aᵗ`. If `A` has no density transpose,
both sides are `0`. -/
@[simp]
theorem testDensityTranspose_smul (c : ℝ) (A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) :
    (c • A).testDensityTranspose = c • A.testDensityTranspose := by
  by_cases hA : ∃ B, A.IsTestDensityTranspose B
  · exact (hA.choose_spec.isTestDensityTranspose_testDensityTranspose.smul
      c).testDensityTranspose_eq
  rw [testDensityTranspose_eq_zero_of_not_exists hA, smul_zero]
  obtain rfl | hc := eq_or_ne c 0
  · have h0 : (0 : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯).IsTestDensityTranspose
        (0 : DualDensityTest I M F V →ₗ[ℝ] _) := fun φ t ↦ by
      simp [← Pi.zero_def, integralDensity_zero]
    rw [zero_smul, h0.testDensityTranspose_eq]
  · -- A density transpose of `c • A` would give one of `A = c⁻¹ • c • A`.
    refine testDensityTranspose_eq_zero_of_not_exists fun ⟨B, hB⟩ ↦ hA ⟨c⁻¹ • B, ?_⟩
    simpa only [inv_smul_smul₀ hc] using hB.smul c⁻¹

/-- **The density transpose of a composite with an operator on all smooth sections**:
`(Q ∘ A)ᵗ = Aᵗ ∘ S`, if `A` has a density transpose and `S` is a transpose of `Q : Γ(V) → Γ(U)`
between the dual-density tests, in the sense that `∫ (S χ) (s) = ∫ χ (Q s)` for every smooth
section `s` of `V`, compactly supported or not. -/
theorem testDensityTranspose_comp_left
    {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
    [ChartedSpace H'' L] [IsManifold K ∞ L]
    {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
    [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
    (hA : ∃ B, A.IsTestDensityTranspose B) {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮K; F'', U⟯}
    {S : DualDensityTest K L F'' U →ₗ[ℝ] DualDensityTest I M F V}
    (hQ : ∀ χ s, integralDensity (fun x ↦ S χ x (s x)) = integralDensity fun z ↦ χ z (Q s z)) :
    (Q ∘ₗ A).testDensityTranspose = A.testDensityTranspose ∘ₗ S :=
  (hA.choose_spec.isTestDensityTranspose_testDensityTranspose.comp_left hQ).testDensityTranspose_eq

/-! ### Existence -/

/-- **Density transposes exist as soon as they exist locally.** Let `A : Γ_c(W) → Γ(V)` be a linear
map such that for every dual-density test `φ` of `V` and every compact set `L` there is a smooth
section `σ` of `Hom(W, |Λ|)` with `∫ σ (t) = ∫ φ (A t)` for the tests `t` supported in `L`. Then `A`
has a density transpose. -/
theorem exists_isTestDensityTranspose
    (h : ∀ (φ : DualDensityTest I M F V) (L : Set N), IsCompact L →
      ∃ σ : Cₛ^∞⟮J; F' →L[ℝ] ℝ, fun y ↦ W y →L[ℝ] DensityBundle J N y⟯,
        ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ L →
          integralDensity (fun y ↦ σ y (t y)) = integralDensity fun x ↦ φ x (A t x)) :
    ∃ B, A.IsTestDensityTranspose B := by
  choose B hB using fun φ ↦ exists_forall_integralDensity_apply_eq
    (fun t ↦ integralDensity fun x ↦ φ x (A t x)) (h φ)
  borelize E
  -- Linearity in `φ` follows from uniqueness, since the pairings with a test `t` and with the
  -- section `A t` are both linear.
  have key (φ : DualDensityTest I M F V) (t : BundleTest J F' W) :
      integralDensityPairing t (B φ) = BundleDistribution.ofSectionₗ
        ((A t).contMDiff.continuous.locallyIntegrableSection I) φ := by
    rw [integralDensityPairing_apply, hB, BundleDistribution.ofSectionₗ_apply]
  refine ⟨⟨⟨B, fun φ ψ ↦ eq_of_forall_integralDensity_apply_eq fun t ↦ ?_⟩,
    fun c φ ↦ eq_of_forall_integralDensity_apply_eq fun t ↦ ?_⟩, hB⟩
  · simp only [← integralDensityPairing_apply, key, map_add]
  · simp only [← integralDensityPairing_apply, key, map_smul, RingHom.id_apply]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ContMDiffVectorBundle ∞ F V I]

/-! ### Continuity of the cut off transpose -/

/-- The map `φ ↦ g Aᵗ φ` is continuous, by the closed graph theorem: its values are supported in
the support of `g`, and for each test `t` the pairing `∫ (g Aᵗ φ) (t) = ∫ φ (A (g t))` is
continuous in `φ`. -/
private theorem continuous_cutoffAux (g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯) (hg : HasCompactSupport g) :
    Continuous (cutoffAux A g hg) := by
  borelize E
  borelize E'
  by_cases h : ∃ B, A.IsTestDensityTranspose B
  · -- A dual-density test is determined by its pairings with the tests, which are continuous.
    refine BundleTest.continuous_linearMap_of_injective_comp_of_forall_tsupport_subset
      (cutoffAux A g hg) hg.isCompact (fun φ ↦ closure_mono fun y hy ↦ ?_)
      (BundleTest.ofSectionPairingCLM (I := J) (F := F') (V := W)).toLinearMap.toAddMonoidHom
      BundleTest.ofSectionPairingCLM.continuous BundleTest.ofSectionPairingCLM_injective
      (continuous_pi fun t ↦ ?_)
    · contrapose! hy
      simp [cutoffAux_apply, Function.notMem_support.1 hy]
    · refine (BundleDistribution.ofSection I F
        (⇑(A (BundleTest.smulLeftCLM g t)))).continuous.congr fun φ ↦ ?_
      refine (BundleDistribution.ofSection_apply
        ((A _).contMDiff.continuous.locallyIntegrableSection I) φ).trans (Eq.trans ?_
          ((BundleTest.ofSectionPairingCLM_apply _ t).trans (BundleDistribution.ofSection_apply
            (t.contMDiff.continuous.locallyIntegrableSection J) _)).symm)
      rw [cutoffAux_apply, BundleTest.integralDensity_cutoff_apply]
      exact (integralDensity_testDensityTranspose_apply h φ _).symm
  · have h0 : Continuous fun _ : DualDensityTest I M F V ↦ (0 : DualDensityTest J N F' W) :=
      continuous_const
    refine h0.congr fun φ ↦ BundleTest.ext fun y ↦ ?_
    simp [cutoffAux_apply, testDensityTranspose_eq_zero_of_not_exists h]

variable (A) in
/-- **The density transpose is automatically continuous after a cutoff.** For a linear map
`A : Γ_c(W) → Γ(V)` and a compactly supported smooth function `g`, the continuous linear map
`φ ↦ g Aᵗ φ` between the dual-density tests, where `Aᵗ` is the density transpose
`LinearMap.testDensityTranspose`. No continuity of `A` is assumed. If `A` has no density transpose,
this is `0`. If it has one, then `∫ (g Aᵗ φ) (t) = ∫ φ (A (g t))` for every test `t`
(`LinearMap.integralDensity_cutoffTestDensityTranspose_apply`). -/
def cutoffTestDensityTranspose (g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯) (hg : HasCompactSupport g) :
    DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W :=
  ⟨cutoffAux A g hg, continuous_cutoffAux g hg⟩

/-- The cut off density transpose sends `φ` to the cutoff `TauCeti.BundleTest.cutoff` by `g` of the
smooth section `Aᵗ φ`. -/
theorem cutoffTestDensityTranspose_eq_cutoff {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯}
    (hg : HasCompactSupport g) (φ : DualDensityTest I M F V) :
    A.cutoffTestDensityTranspose g hg φ = BundleTest.cutoff (F' →L[ℝ] ℝ)
      (fun y ↦ W y →L[ℝ] DensityBundle J N y) g hg (A.testDensityTranspose φ) :=
  (rfl)

/-- The value of `g Aᵗ φ` at `y` is `g y • Aᵗ φ y`. -/
@[simp]
theorem cutoffTestDensityTranspose_apply {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯} (hg : HasCompactSupport g)
    (φ : DualDensityTest I M F V) (y : N) :
    A.cutoffTestDensityTranspose g hg φ y = g y • A.testDensityTranspose φ y := by
  rw [cutoffTestDensityTranspose_eq_cutoff, BundleTest.cutoff_apply]

/-- **The defining identity of the cut off density transpose**: if `A` has a density transpose, then
`∫ (g Aᵗ φ) (t) = ∫ φ (A (g t))` for every dual-density test `φ` of `V` and every test `t` of
`W`. -/
theorem integralDensity_cutoffTestDensityTranspose_apply (hA : ∃ B, A.IsTestDensityTranspose B)
    {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯} (hg : HasCompactSupport g) (φ : DualDensityTest I M F V)
    (t : BundleTest J F' W) :
    integralDensity (fun y ↦ A.cutoffTestDensityTranspose g hg φ y (t y)) =
      integralDensity fun x ↦ φ x (A (BundleTest.smulLeftCLM g t) x) := by
  rw [cutoffTestDensityTranspose_eq_cutoff, BundleTest.integralDensity_cutoff_apply]
  exact integralDensity_testDensityTranspose_apply hA φ _

/-! ### The action on compactly supported distributional sections -/

variable (A) in
/-- The functional `φ ↦ T (g Aᵗ φ)` for a chosen cutoff `g` equal to `1` near the support of `T`. -/
private def extendAux (T : BundleDistribution.compactlySupported J N F' W) :
    BundleDistribution I M F V :=
  have hT := BundleTest.mem_compactlySupportedDual.1 T.property
  (A.cutoffTestDensityTranspose _
    (hT.exists_contMDiffMap_one_nhds_hasCompactSupport J).choose_spec.1
    ).precompCompactConvergenceCLM ℝ T.val

private theorem extendAux_apply (T : BundleDistribution.compactlySupported J N F' W)
    {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯} (hg : HasCompactSupport g)
    (hg1 : ∀ᶠ y in 𝓝ˢ (BundleTest.dsupport T.val), g y = 1) (φ : DualDensityTest I M F V) :
    extendAux A T φ = T.val (A.cutoffTestDensityTranspose g hg φ) := by
  have hT := BundleTest.mem_compactlySupportedDual.1 T.property
  have h := (hT.exists_contMDiffMap_one_nhds_hasCompactSupport J).choose_spec
  rw [extendAux, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    cutoffTestDensityTranspose_eq_cutoff, cutoffTestDensityTranspose_eq_cutoff]
  exact BundleTest.map_cutoff_eq_map_cutoff T.val h.1 hg h.2 hg1 _

variable (A) in
/-- **The action of an operator without proper support on compactly supported distributional
sections.** A linear map `A : Γ_c(W) → Γ(V)` sends a compactly supported distributional section `T`
of `W` to the distributional section `φ ↦ T (g Aᵗ φ)` of `V`, where `Aᵗ` is the density transpose of
`A` (`LinearMap.testDensityTranspose`) and `g` is any compactly supported smooth function equal to
`1` near the support of `T` (`LinearMap.extendCompactlySupportedBundleDistribution_apply`). When `A`
has a density transpose this extends `A`
(`LinearMap.extendCompactlySupportedBundleDistribution_ofSection`). -/
def extendCompactlySupportedBundleDistribution :
    BundleDistribution.compactlySupported J N F' W →ₗ[ℝ] BundleDistribution I M F V where
  toFun := extendAux A
  map_add' S T := by
    -- A cutoff equal to `1` near both supports computes all three values.
    obtain ⟨g, hg, hg1⟩ := ((BundleTest.mem_compactlySupportedDual.1 S.property).union
      (BundleTest.mem_compactlySupportedDual.1
        T.property)).exists_contMDiffMap_one_nhds_hasCompactSupport J
    refine DFunLike.ext _ _ fun φ ↦ ?_
    have hS := extendAux_apply (A := A) S hg (hg1.filter_mono (nhdsSet_mono subset_union_left)) φ
    have hT := extendAux_apply (A := A) T hg (hg1.filter_mono (nhdsSet_mono subset_union_right)) φ
    have hsub : BundleTest.dsupport (S + T).val ⊆
        BundleTest.dsupport S.val ∪ BundleTest.dsupport T.val := by
      simpa only [Submodule.coe_add, FunLike.coe_add] using
        BundleTest.dsupport_add_subset ⇑S.val ⇑T.val
    have hST := extendAux_apply (A := A) (S + T) hg
      (hg1.filter_mono (nhdsSet_mono hsub)) φ
    rw [hST, _root_.add_apply, hS, hT, Submodule.coe_add, _root_.add_apply]
  map_smul' c T := by
    obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
      T.property).exists_contMDiffMap_one_nhds_hasCompactSupport J
    refine DFunLike.ext _ _ fun φ ↦ ?_
    have hT := extendAux_apply (A := A) T hg hg1 φ
    have hsub : BundleTest.dsupport (c • T).val ⊆ BundleTest.dsupport T.val := by
      simpa only [Submodule.coe_smul, FunLike.coe_smul] using
        BundleTest.dsupport_smul_subset c ⇑T.val
    have hcT := extendAux_apply (A := A) (c • T) hg
      (hg1.filter_mono (nhdsSet_mono hsub)) φ
    rw [hcT, RingHom.id_apply, _root_.smul_apply, hT, Submodule.coe_smul, _root_.smul_apply]

/-- The action of `A` on a compactly supported distributional section `T` is computed by any
compactly supported smooth function `g` equal to `1` near the support of `T`:
`(A T) φ = T (g Aᵗ φ)`. -/
theorem extendCompactlySupportedBundleDistribution_apply
    (T : BundleDistribution.compactlySupported J N F' W) {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯}
    (hg : HasCompactSupport g) (hg1 : ∀ᶠ y in 𝓝ˢ (BundleTest.dsupport T.val), g y = 1)
    (φ : DualDensityTest I M F V) :
    A.extendCompactlySupportedBundleDistribution T φ =
      T.val (A.cutoffTestDensityTranspose g hg φ) :=
  extendAux_apply T hg hg1 φ

/-- **The action after a cutoff.** For a compactly supported smooth function `g` and a
distributional section `T`, compactly supported or not, `(A (g T)) φ = T (g Aᵗ φ)`. In particular
`(A (g T)) φ` depends continuously on `T`. -/
theorem extendCompactlySupportedBundleDistribution_cutoffDualCLM_apply
    {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯} (hg : HasCompactSupport g) (T : BundleDistribution J N F' W)
    (φ : DualDensityTest I M F V) :
    A.extendCompactlySupportedBundleDistribution (BundleTest.cutoffDualCLM g hg T) φ =
      T (A.cutoffTestDensityTranspose g hg φ) := by
  -- Compute with a cutoff `h` equal to `1` near the support of `g`; then `g h = g`.
  obtain ⟨h, hh, hh1⟩ := hg.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport J
  rw [extendCompactlySupportedBundleDistribution_apply _ hh (hh1.filter_mono (nhdsSet_mono
    (BundleTest.dsupport_cutoffDualCLM_subset hg T))), BundleTest.coe_cutoffDualCLM,
    BundleTest.smulLeftDualCLM_apply]
  refine congrArg T (BundleTest.ext fun y ↦ ?_)
  simp only [BundleTest.smulLeftCLM_apply, cutoffTestDensityTranspose_apply]
  by_cases hy : y ∈ tsupport g
  · rw [hh1.self_of_nhdsSet y hy, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]

/-- The action of an operator without a density transpose is `0` by convention. -/
theorem extendCompactlySupportedBundleDistribution_eq_zero_of_not_exists
    (h : ¬∃ B, A.IsTestDensityTranspose B) :
    A.extendCompactlySupportedBundleDistribution = 0 := by
  refine LinearMap.ext fun T ↦ DFunLike.ext _ _ fun φ ↦ ?_
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport J
  have h0 : A.cutoffTestDensityTranspose g hg φ = 0 :=
    BundleTest.ext fun y ↦ by simp [testDensityTranspose_eq_zero_of_not_exists h]
  rw [extendCompactlySupportedBundleDistribution_apply T hg hg1, h0, map_zero,
    LinearMap.zero_apply, _root_.zero_apply]

/-- **The action of a sum** of operators with density transposes is the sum of their actions. -/
theorem extendCompactlySupportedBundleDistribution_add
    {A' : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯} (hA : ∃ B, A.IsTestDensityTranspose B)
    (hA' : ∃ B, A'.IsTestDensityTranspose B) :
    (A + A').extendCompactlySupportedBundleDistribution =
      A.extendCompactlySupportedBundleDistribution +
        A'.extendCompactlySupportedBundleDistribution := by
  refine LinearMap.ext fun T ↦ DFunLike.ext _ _ fun φ ↦ ?_
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport J
  rw [LinearMap.add_apply, _root_.add_apply,
    extendCompactlySupportedBundleDistribution_apply T hg hg1,
    extendCompactlySupportedBundleDistribution_apply T hg hg1,
    extendCompactlySupportedBundleDistribution_apply T hg hg1, ← map_add]
  exact congrArg _ (BundleTest.ext fun y ↦ by simp [testDensityTranspose_add hA hA'])

/-- **The action of a real multiple** of an operator is the multiple of its action. -/
theorem extendCompactlySupportedBundleDistribution_smul (c : ℝ)
    (A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) :
    (c • A).extendCompactlySupportedBundleDistribution =
      c • A.extendCompactlySupportedBundleDistribution := by
  refine LinearMap.ext fun T ↦ DFunLike.ext _ _ fun φ ↦ ?_
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport J
  rw [LinearMap.smul_apply, _root_.smul_apply,
    extendCompactlySupportedBundleDistribution_apply T hg hg1,
    extendCompactlySupportedBundleDistribution_apply T hg hg1, ← map_smul]
  exact congrArg _ (BundleTest.ext fun y ↦ by simp [smul_comm c (g y)])

/-- **The action of a difference** of operators with density transposes is the difference of their
actions. -/
theorem extendCompactlySupportedBundleDistribution_sub
    {A' : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯} (hA : ∃ B, A.IsTestDensityTranspose B)
    (hA' : ∃ B, A'.IsTestDensityTranspose B) :
    (A - A').extendCompactlySupportedBundleDistribution =
      A.extendCompactlySupportedBundleDistribution -
        A'.extendCompactlySupportedBundleDistribution := by
  obtain ⟨B', hB'⟩ := hA'
  rw [sub_eq_add_neg, ← neg_one_smul ℝ A',
    extendCompactlySupportedBundleDistribution_add hA ⟨_, hB'.smul (-1)⟩,
    extendCompactlySupportedBundleDistribution_smul, neg_one_smul, ← sub_eq_add_neg]

variable (A) in
/-- **Continuity of the action on the distributional sections supported in a fixed compact set.**
For every compact set `K` the action of `A` agrees, on the distributional sections supported in `K`,
with a continuous linear map between the spaces of all distributional sections. -/
theorem exists_forall_extendCompactlySupportedBundleDistribution_eq {K : Set N}
    (hK : IsCompact K) :
    ∃ L : BundleDistribution J N F' W →L[ℝ] BundleDistribution I M F V,
      ∀ T : BundleDistribution.compactlySupported J N F' W, BundleTest.dsupport T.val ⊆ K →
        A.extendCompactlySupportedBundleDistribution T = L T.val := by
  obtain ⟨g, hg, hg1⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport J
  refine ⟨(A.cutoffTestDensityTranspose g hg).precompCompactConvergenceCLM ℝ, fun T hT ↦
    DFunLike.ext _ _ fun φ ↦ ?_⟩
  rw [extendCompactlySupportedBundleDistribution_apply T hg (hg1.filter_mono (nhdsSet_mono hT)),
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]

/-- **The action on compactly supported distributional sections extends the operator.** If
`A : Γ_c(W) → Γ(V)` has a density transpose, it sends the distributional section of a test `t` to
the distributional section of the smooth section `A t`. -/
theorem extendCompactlySupportedBundleDistribution_ofSection [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace E'] [BorelSpace E'] (hA : ∃ B, A.IsTestDensityTranspose B)
    (t : BundleTest J F' W) :
    A.extendCompactlySupportedBundleDistribution ⟨BundleDistribution.ofSection J F' (⇑t),
      BundleDistribution.ofSection_mem_compactlySupported t.isCompact_tsupport⟩ =
      BundleDistribution.ofSection I F (⇑(A t)) := by
  obtain ⟨g, hg, hg1⟩ := t.isCompact_tsupport.exists_contMDiffMap_one_nhds_hasCompactSupport J
  refine DFunLike.ext _ _ fun φ ↦ ?_
  refine (extendCompactlySupportedBundleDistribution_apply ⟨BundleDistribution.ofSection J F' (⇑t),
    BundleDistribution.ofSection_mem_compactlySupported t.isCompact_tsupport⟩ hg (hg1.filter_mono
      (nhdsSet_mono (BundleDistribution.dsupport_ofSection_subset_tsupport _))) φ).trans ?_
  refine (BundleDistribution.ofSection_apply
    (t.contMDiff.continuous.locallyIntegrableSection J) _).trans ?_
  rw [integralDensity_cutoffTestDensityTranspose_apply hA,
    BundleTest.smulLeftCLM_eq_self_of_forall_ne_zero fun y hy ↦
      hg1.self_of_nhdsSet y (subset_closure hy)]
  exact (BundleDistribution.ofSection_apply
    ((A t).contMDiff.continuous.locallyIntegrableSection I) φ).symm

/-- **Localization of the action.** Let `A : Γ_c(W) → Γ(V)` have a density transpose, and let `f`
and `g` be smooth functions, `g` compactly supported. Suppose that `t ↦ f A (g t)` takes its values
in the bundle tests, where it is a continuous linear map `R` with a density transpose. Then
`f (A T) = R T` for every distributional section `T` of `W` near whose compact support `g = 1`. So
the germs of `A T` are those of the images of `T` under maps between bundle tests. -/
theorem smulLeftDualCLM_extendCompactlySupportedBundleDistribution
    (hA : ∃ B, A.IsTestDensityTranspose B) {R : BundleTest J F' W →L[ℝ] BundleTest I F V}
    (hR : ∃ S, R.IsDensityTranspose S) {f : C^∞⟮I, M; ℝ⟯} {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯}
    (hg : HasCompactSupport g) (hAR : ∀ t x, R t x = f x • A (BundleTest.smulLeftCLM g t) x)
    (T : BundleDistribution.compactlySupported J N F' W)
    (hg1 : ∀ᶠ y in 𝓝ˢ (BundleTest.dsupport T.val), g y = 1) :
    BundleTest.smulLeftDualCLM f (A.extendCompactlySupportedBundleDistribution T) =
      R.extendBundleDistributionCLM T.val := by
  refine DFunLike.ext _ _ fun φ ↦ ?_
  rw [BundleTest.smulLeftDualCLM_apply, extendCompactlySupportedBundleDistribution_apply T hg hg1,
    ContinuousLinearMap.extendBundleDistributionCLM_apply]
  -- Both tests represent the functional `t ↦ ∫ φ (f A (g t))`.
  refine congrArg _ (BundleTest.ext_integralDensity fun t ↦ ?_)
  rw [integralDensity_cutoffTestDensityTranspose_apply hA,
    ContinuousLinearMap.integralDensity_densityTranspose_apply hR]
  simp only [hAR, BundleTest.smulLeftCLM_apply, map_smul, _root_.smul_apply]

/-- **The action agrees with that of maps between bundle tests.** If the values of
`A : Γ_c(W) → Γ(V)` are those of a continuous linear map `R : Γ_c(W) → Γ_c(V)` with a density
transpose, then `A T = R T` for every compactly supported distributional section `T`, where `R` acts
on all distributional sections by `ContinuousLinearMap.extendBundleDistributionCLM`. -/
theorem extendCompactlySupportedBundleDistribution_eq_extendBundleDistributionCLM
    {R : BundleTest J F' W →L[ℝ] BundleTest I F V} (hR : ∃ S, R.IsDensityTranspose S)
    (hAR : ∀ t x, A t x = R t x) (T : BundleDistribution.compactlySupported J N F' W) :
    A.extendCompactlySupportedBundleDistribution T = R.extendBundleDistributionCLM T.val := by
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport J
  obtain ⟨B, hB, hBR⟩ :=
    hR.choose_spec.isDensityTranspose_densityTranspose.exists_isTestDensityTranspose hAR
  refine DFunLike.ext _ _ fun φ ↦ ?_
  rw [extendCompactlySupportedBundleDistribution_apply T hg hg1,
    ContinuousLinearMap.extendBundleDistributionCLM_apply]
  refine BundleTest.map_eq_map_of_eventuallyEq T.val ?_
  filter_upwards [hg1] with y hy
  rw [cutoffTestDensityTranspose_apply, hy, one_smul, hB.testDensityTranspose_eq, hBR]

end LinearMap
