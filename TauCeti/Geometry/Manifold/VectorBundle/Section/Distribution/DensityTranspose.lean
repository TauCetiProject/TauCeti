/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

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

The density transpose is what extends `A` to distributional sections, the continuous linear
functionals on the dual-density tests (`TauCeti.BundleDistribution`): the continuous linear map
`ContinuousLinearMap.extendBundleDistributionCLM A` sends `T` to `T ∘ Aᵗ`. When `A` has a density
transpose this extends `A`: the distributional section of a test `t` goes to that of `A t`
(`ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`), through the
criterion that `T ↦ T ∘ Aᵗ` sends the distributional section of `u` to that of `v` when
`∫ (Aᵗ φ) (u) = ∫ φ (v)` for every `φ`
(`ContinuousLinearMap.extendBundleDistributionCLM_ofSection_of_integralDensity_eq`).
If `Aᵗ` has finite propagation, so that for each compact `L ⊆ N` the values of `Aᵗ φ` on `L` only
depend on `φ` near a fixed compact set, then `T ↦ T ∘ Aᵗ` sends distributional sections of compact
support to distributional sections of compact support
(`ContinuousLinearMap.isCompact_dsupport_extendBundleDistributionCLM`).

## Main declarations

* `ContinuousLinearMap.IsDensityTranspose`: `B` is a density transpose of `A`.
* `ContinuousLinearMap.densityTranspose`: the density transpose of a continuous linear map between
  bundle tests, when there is one, and `0` otherwise.
* `ContinuousLinearMap.integralDensity_densityTranspose_apply`: its defining identity.
* `ContinuousLinearMap.IsDensityTranspose.apply_congr`: the value of a density transpose at `φ`
  only depends on the values of the operator where `φ ≠ 0`.
* `ContinuousLinearMap.IsDensityTranspose.unique`: a density transpose is unique.
* `ContinuousLinearMap.IsDensityTranspose.densityTranspose_eq_iff`: the defining identity
  characterizes the density transpose.
* `ContinuousLinearMap.IsDensityTranspose.comp`, `ContinuousLinearMap.densityTranspose_comp`:
  density transposition reverses composition.
* `ContinuousLinearMap.IsDensityTranspose.add`, `ContinuousLinearMap.densityTranspose_add`,
  `ContinuousLinearMap.IsDensityTranspose.sub`, `ContinuousLinearMap.densityTranspose_sub`,
  `ContinuousLinearMap.IsDensityTranspose.smul`, `ContinuousLinearMap.densityTranspose_smul`:
  density transposition is compatible with sums, differences and real multiples.
* `ContinuousLinearMap.extendBundleDistributionCLM`: the action `T ↦ T ∘ Aᵗ` of `A` on
  distributional sections, compatible with composition, sums, differences and real multiples
  (`ContinuousLinearMap.extendBundleDistributionCLM_comp`,
  `ContinuousLinearMap.extendBundleDistributionCLM_add`,
  `ContinuousLinearMap.extendBundleDistributionCLM_sub`,
  `ContinuousLinearMap.extendBundleDistributionCLM_smul`).
* `ContinuousLinearMap.densityTranspose_densityTranspose_of_comp_eq`,
  `ContinuousLinearMap.extendBundleDistributionCLM_extendBundleDistributionCLM_of_comp_eq`: a
  commuting square of operators gives commuting squares of density transposes and of actions on
  distributional sections.
* `ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`: when `A` has a
  density transpose, this action extends `A` from tests to distributional sections.
* `ContinuousLinearMap.isCompact_dsupport_extendBundleDistributionCLM`: when `Aᵗ` has finite
  propagation, this action preserves compactly supported distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (properly supported kernels and their action on distributions of compact
  support) and §6.3 (operators between sections of vector bundles and their transposes on
  dual-density sections).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff CompactConvergenceCLM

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

/-- The identity is its own density transpose. -/
theorem isDensityTranspose_id :
    (ContinuousLinearMap.id ℝ (BundleTest I F V)).IsDensityTranspose
      (ContinuousLinearMap.id ℝ (DualDensityTest I M F V)) := fun _ _ ↦ rfl

/-! ### The action on distributional sections -/

/-- **The action of an operator between bundle tests on distributional sections.** A continuous
linear map `A : Γ_c(W) → Γ_c(V)` sends a distributional section `T` of `W`, a continuous linear
functional on the dual-density tests of `W`, to the distributional section `T ∘ Aᵗ` of `V`, where
`Aᵗ` is its density transpose (`ContinuousLinearMap.densityTranspose`). When `A` has a density
transpose this extends `A`
(`ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`). -/
def extendBundleDistributionCLM (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    BundleDistribution J N F' W →L[ℝ] BundleDistribution I M F V :=
  A.densityTranspose.precompCompactConvergenceCLM ℝ

/-- The action of `A` on a distributional section `T` evaluates `T` at the density transpose of the
test. -/
@[simp]
theorem extendBundleDistributionCLM_apply (T : BundleDistribution J N F' W)
    (φ : DualDensityTest I M F V) :
    A.extendBundleDistributionCLM T φ = T (A.densityTranspose φ) :=
  precompCompactConvergenceCLM_apply_apply _ _ _

variable [T2Space M] [T2Space N] in
open BundleTest Filter Topology in
/-- **An operator whose density transpose has finite propagation preserves compactly supported
distributional sections.** Let `A : Γ_c(W) → Γ_c(V)` be a continuous linear map between bundle
tests, and suppose that for every compact `L ⊆ N` there is a compact `L' ⊆ M` such that `Aᵗ φ`
vanishes on `L` whenever the dual-density test `φ` vanishes near `L'`. Then its action
`T ↦ T ∘ Aᵗ` on distributional sections (`ContinuousLinearMap.extendBundleDistributionCLM`) sends a
distributional section of compact support to one of compact support. -/
theorem isCompact_dsupport_extendBundleDistributionCLM
    (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (hA : ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ ∀ φ : DualDensityTest I M F V,
      (∀ᶠ x in 𝓝ˢ L', φ x = 0) → ∀ y ∈ L, A.densityTranspose φ y = 0)
    {T : BundleDistribution J N F' W} (hT : IsCompact (dsupport T)) :
    IsCompact (dsupport (A.extendBundleDistributionCLM T)) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  -- A compact neighbourhood `L` of the support of `T`, and the compact `L' ⊆ M` such that `Aᵗ φ`
  -- vanishes on `L` whenever `φ` vanishes near `L'`.
  obtain ⟨L, hL, hTL⟩ := exists_compact_superset hT
  obtain ⟨L', hL', hAL'⟩ := hA L hL
  refine hL'.of_isClosed_subset (isClosed_dsupport _) fun x hx ↦ by_contra fun hxL' ↦ ?_
  -- `A T` vanishes off `L'`: a dual-density test `φ` supported off `L'` vanishes near `L'`, so
  -- `Aᵗ φ` vanishes on `L`, a neighbourhood of the support of `T`.
  refine (notMem_dsupport_iff.2 ⟨L'ᶜ, hL'.isClosed.isOpen_compl, hxL',
    isVanishingOn_iff.2 fun φ hφ ↦ ?_⟩) hx
  have hAφ : ∀ y ∈ L, A.densityTranspose φ y = 0 := hAL' φ <| mem_nhdsSet_iff_exists.2
    ⟨(closure {x | φ x ≠ 0})ᶜ, isClosed_closure.isOpen_compl, Set.subset_compl_comm.1 hφ,
      fun x hx ↦ not_not.1 fun h ↦ hx (subset_closure h)⟩
  rw [extendBundleDistributionCLM_apply]
  refine map_eq_zero_of_disjoint_dsupport T (Set.disjoint_of_subset_right hTL
    (Set.subset_compl_iff_disjoint_right.1 ?_))
  exact closure_minimal (fun y hy hyL ↦ hy (hAφ y (interior_subset hyL)))
    isOpen_interior.isClosed_compl

section Extension

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]

/-- The action of `A` on distributional sections sends the distributional section of a locally
integrable section `u` of `W` to that of a locally integrable section `v` of `V` as soon as
`∫ (Aᵗ φ) (u) = ∫ φ (v)` for every dual-density test `φ` of `V`. -/
theorem extendBundleDistributionCLM_ofSection_of_integralDensity_eq {u : (y : N) → W y}
    {v : (x : M) → V x} (hu : LocallyIntegrableSection J F' u)
    (hv : LocallyIntegrableSection I F v)
    (h : ∀ φ, integralDensity (fun y ↦ A.densityTranspose φ y (u y)) =
      integralDensity fun x ↦ φ x (v x)) :
    A.extendBundleDistributionCLM (BundleDistribution.ofSection J F' u) =
      BundleDistribution.ofSection I F v := by
  refine DFunLike.ext _ _ fun φ ↦ ?_
  rw [extendBundleDistributionCLM_apply, BundleDistribution.ofSection_apply hu,
    BundleDistribution.ofSection_apply hv]
  exact h φ

/-- **Operators with a density transpose extend to distributional sections.** If `A` has a
density transpose, its action on distributional sections sends the distributional section of a
test `t` of `W` to the distributional section of `A t`. -/
theorem IsDensityTranspose.extendBundleDistributionCLM_ofSection (h : A.IsDensityTranspose B)
    (t : BundleTest J F' W) :
    A.extendBundleDistributionCLM (BundleDistribution.ofSection J F' (⇑t)) =
      BundleDistribution.ofSection I F (⇑(A t)) :=
  extendBundleDistributionCLM_ofSection_of_integralDensity_eq
    (t.contMDiff.continuous.locallyIntegrableSection J)
    ((A t).contMDiff.continuous.locallyIntegrableSection I) fun φ ↦
      h.isDensityTranspose_densityTranspose φ t

end Extension

/-- **Density transposition is compatible with differences.** If `B` is a density transpose of
`A` and `B'` one of `A'`, then `B - B'` is a density transpose of `A - A'`. -/
theorem IsDensityTranspose.sub {A' : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {B' : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}
    (hA : A.IsDensityTranspose B) (hA' : A'.IsDensityTranspose B') :
    (A - A').IsDensityTranspose (B - B') := fun φ t ↦ by
  borelize E
  borelize E'
  have hl : (fun y ↦ (B - B') φ y (t y) : RoughDensity J N (Module.finrank ℝ E')) =
      (fun y ↦ B φ y (t y)) - fun y ↦ B' φ y (t y) := by
    funext y
    rw [_root_.sub_apply, BundleTest.sub_apply, _root_.sub_apply, Pi.sub_apply]
  have hr : (fun x ↦ φ x ((A - A') t x) : RoughDensity I M (Module.finrank ℝ E)) =
      (fun x ↦ φ x (A t x)) - fun x ↦ φ x (A' t x) := by
    funext x
    rw [_root_.sub_apply, BundleTest.sub_apply, map_sub, Pi.sub_apply]
  -- The pairings of dual-density tests with bundle tests are integrable, so the defining
  -- identity of a density transpose is additive.
  have ht := t.contMDiff.continuous.locallyIntegrableSection J
  rw [hl, hr, integralDensity_sub (ht.integrableDensity _) (ht.integrableDensity _),
    integralDensity_sub
      ((A t).contMDiff.continuous.locallyIntegrableSection I |>.integrableDensity φ)
      ((A' t).contMDiff.continuous.locallyIntegrableSection I |>.integrableDensity φ),
    hA φ t, hA' φ t]

/-- **Density transposition is compatible with sums.** If `B` is a density transpose of `A` and
`B'` one of `A'`, then `B + B'` is a density transpose of `A + A'`. -/
theorem IsDensityTranspose.add {A' : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {B' : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}
    (hA : A.IsDensityTranspose B) (hA' : A'.IsDensityTranspose B') :
    (A + A').IsDensityTranspose (B + B') := by
  -- `A + A' = A - ((A' - A') - A')`, and likewise for the transposes.
  simpa using hA.sub ((hA'.sub hA').sub hA')

/-- **Density transposition is compatible with real multiples.** If `B` is a density transpose of
`A`, then `c • B` is a density transpose of `c • A`. -/
theorem IsDensityTranspose.smul (hA : A.IsDensityTranspose B) (c : ℝ) :
    (c • A).IsDensityTranspose (c • B) := fun φ t ↦ by
  have hl : (fun y ↦ (c • B) φ y (t y) : RoughDensity J N (Module.finrank ℝ E')) =
      c • fun y ↦ B φ y (t y) := by
    funext y
    rw [_root_.smul_apply, BundleTest.smul_apply, _root_.smul_apply, Pi.smul_apply]
  have hr : (fun x ↦ φ x ((c • A) t x) : RoughDensity I M (Module.finrank ℝ E)) =
      c • fun x ↦ φ x (A t x) := by
    funext x
    rw [_root_.smul_apply, BundleTest.smul_apply, map_smul, Pi.smul_apply]
  rw [hl, hr, integralDensity_smul, integralDensity_smul, hA φ t]

end

section Uniqueness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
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

/-- **A density transpose at `φ` only depends on the values of the operator where `φ ≠ 0`.** If `B₁`
and `B₂` are density transposes of `A₁` and `A₂`, and `A₁ t` and `A₂ t` agree at the points where
the dual-density test `φ` does not vanish, for every test `t`, then `B₁ φ = B₂ φ`. -/
theorem IsDensityTranspose.apply_congr {A₁ A₂ : BundleTest J F' W →L[ℝ] BundleTest I F V}
    (h₁ : A₁.IsDensityTranspose B₁) (h₂ : A₂.IsDensityTranspose B₂) {φ : DualDensityTest I M F V}
    (h : ∀ t x, φ x ≠ 0 → A₁ t x = A₂ t x) : B₁ φ = B₂ φ := by
  refine BundleTest.ext_integralDensity fun t ↦ ?_
  rw [h₁, h₂]
  congr 1
  funext x
  by_cases hx : φ x = 0
  · simp [hx]
  · rw [h t x hx]

/-- **Uniqueness of the density transpose**: a continuous linear map between bundle tests has at
most one density transpose, since a dual-density test is determined by its pairings with the
bundle tests (`TauCeti.BundleTest.ofSectionApplyCLM_injective`). -/
theorem IsDensityTranspose.unique (h₁ : A.IsDensityTranspose B₁) (h₂ : A.IsDensityTranspose B₂) :
    B₁ = B₂ :=
  ext fun _ ↦ h₁.apply_congr h₂ fun _ _ _ ↦ rfl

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

/-- `B` is a density transpose of `A` exactly when `A` has one and `B` is `A.densityTranspose`. -/
theorem isDensityTranspose_iff_densityTranspose_eq :
    A.IsDensityTranspose B ↔ (∃ B', A.IsDensityTranspose B') ∧ A.densityTranspose = B :=
  ⟨fun h ↦ ⟨⟨B, h⟩, h.densityTranspose_eq⟩, fun ⟨⟨_, h⟩, hB⟩ ↦
    hB ▸ h.isDensityTranspose_densityTranspose⟩

/-- The density transpose of the identity is the identity. -/
@[simp]
theorem densityTranspose_id :
    (ContinuousLinearMap.id ℝ (BundleTest J F' W)).densityTranspose =
      ContinuousLinearMap.id ℝ (DualDensityTest J N F' W) :=
  isDensityTranspose_id.densityTranspose_eq

/-- The action on distributional sections of the identity is the identity. -/
@[simp]
theorem extendBundleDistributionCLM_id :
    (ContinuousLinearMap.id ℝ (BundleTest J F' W)).extendBundleDistributionCLM =
      ContinuousLinearMap.id ℝ (BundleDistribution J N F' W) := by
  ext T φ
  simp

section AddSub

variable {A' : BundleTest J F' W →L[ℝ] BundleTest I F V}

/-- **The density transpose of a difference** of operators with density transposes is the
difference of their density transposes. -/
theorem densityTranspose_sub (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) :
    (A - A').densityTranspose = A.densityTranspose - A'.densityTranspose :=
  (hA.choose_spec.isDensityTranspose_densityTranspose.sub
    hA'.choose_spec.isDensityTranspose_densityTranspose).densityTranspose_eq

/-- **The action on distributional sections of a difference** is the difference of the actions,
when both operators have density transposes. -/
theorem extendBundleDistributionCLM_sub (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) :
    (A - A').extendBundleDistributionCLM =
      A.extendBundleDistributionCLM - A'.extendBundleDistributionCLM := by
  ext T φ
  simp [densityTranspose_sub hA hA']

/-- **The density transpose of a sum** of operators with density transposes is the sum of their
density transposes. -/
theorem densityTranspose_add (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) :
    (A + A').densityTranspose = A.densityTranspose + A'.densityTranspose :=
  (hA.choose_spec.isDensityTranspose_densityTranspose.add
    hA'.choose_spec.isDensityTranspose_densityTranspose).densityTranspose_eq

/-- **The action on distributional sections of a sum** is the sum of the actions, when both
operators have density transposes. -/
theorem extendBundleDistributionCLM_add (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) :
    (A + A').extendBundleDistributionCLM =
      A.extendBundleDistributionCLM + A'.extendBundleDistributionCLM := by
  ext T φ
  simp [densityTranspose_add hA hA']

/-- **The density transpose of a real multiple** of an operator is the multiple of its density
transpose. When `A` has no density transpose, neither does `c • A` for `c ≠ 0`, and both sides
vanish. -/
theorem densityTranspose_smul (c : ℝ) : (c • A).densityTranspose = c • A.densityTranspose := by
  by_cases hA : ∃ B, A.IsDensityTranspose B
  · exact (hA.choose_spec.isDensityTranspose_densityTranspose.smul c).densityTranspose_eq
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul]
    exact IsDensityTranspose.densityTranspose_eq fun φ t ↦ by simp [← Pi.zero_def]
  · rw [densityTranspose_eq_zero_of_not_exists hA, smul_zero]
    refine densityTranspose_eq_zero_of_not_exists fun ⟨B, hB⟩ ↦ hA ⟨c⁻¹ • B, ?_⟩
    simpa [smul_smul, inv_mul_cancel₀ hc] using hB.smul c⁻¹

/-- **The action on distributional sections of a real multiple** is the multiple of the action. -/
theorem extendBundleDistributionCLM_smul (c : ℝ) :
    (c • A).extendBundleDistributionCLM = c • A.extendBundleDistributionCLM := by
  ext T φ
  simp [densityTranspose_smul c]

end AddSub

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

/-- **The action on distributional sections of a composite** is the composite of the actions, when
both operators have density transposes. The operators may pass through bundle tests over a third
manifold. -/
theorem extendBundleDistributionCLM_comp (hR : ∃ S, R.IsDensityTranspose S)
    (hA : ∃ B, A.IsDensityTranspose B) :
    (R ∘L A).extendBundleDistributionCLM =
      R.extendBundleDistributionCLM ∘L A.extendBundleDistributionCLM := by
  ext T φ
  simp [densityTranspose_comp hR hA]

section CommSq

variable {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M₁ → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I₁]
  {A' : BundleTest I₁ F₁ V₁ →L[ℝ] BundleTest K F'' U}
  {R' : BundleTest J F' W →L[ℝ] BundleTest I₁ F₁ V₁}

/-- **Density transposition reverses commuting squares.** If `R ∘ A = A' ∘ R'` for operators between
bundle tests with density transposes, then `Aᵗ (Rᵗ φ) = R'ᵗ (A'ᵗ φ)`. -/
theorem densityTranspose_densityTranspose_of_comp_eq (h : R ∘L A = A' ∘L R')
    (hR : ∃ S, R.IsDensityTranspose S) (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) (hR' : ∃ S, R'.IsDensityTranspose S)
    (φ : DualDensityTest K L F'' U) :
    A.densityTranspose (R.densityTranspose φ) = R'.densityTranspose (A'.densityTranspose φ) := by
  rw [← ContinuousLinearMap.comp_apply, ← densityTranspose_comp hR hA, h,
    densityTranspose_comp hA' hR', ContinuousLinearMap.comp_apply]

/-- **Commuting squares of operators act as commuting squares on distributional sections.** If
`R ∘ A = A' ∘ R'` for operators between bundle tests with density transposes, then
`R (A T) = A' (R' T)` for every distributional section `T`. -/
theorem extendBundleDistributionCLM_extendBundleDistributionCLM_of_comp_eq
    (h : R ∘L A = A' ∘L R')
    (hR : ∃ S, R.IsDensityTranspose S) (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) (hR' : ∃ S, R'.IsDensityTranspose S)
    (T : BundleDistribution J N F' W) :
    R.extendBundleDistributionCLM (A.extendBundleDistributionCLM T) =
      A'.extendBundleDistributionCLM (R'.extendBundleDistributionCLM T) := by
  ext φ
  simp [densityTranspose_densityTranspose_of_comp_eq h hR hA hA' hR']

end CommSq

end Uniqueness

end ContinuousLinearMap
