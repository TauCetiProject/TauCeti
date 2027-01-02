/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Complexification
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual

/-!
# Real pseudodifferential operators on distributional sections

Let `V` and `W` be smooth real vector bundles of finite rank over a `σ`-compact manifold `M` of
positive dimension modelled on `ℝⁿ`. The symbol calculus lives on the complexified bundles, and a
classical pseudodifferential operator `P : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` acts on their distributional
sections through its density transpose (`ContinuousLinearMap.extendBundleDistributionCLM`). This
file recovers from this action the action of real operators on the distributional sections of the
real bundles `V` and `W`.

**Conjugation.** The action of the conjugate operator `Pᶜ s = conj (P (conj s))`
(`ContMDiffSection.intrinsicConj`) on distributional sections is

`Pᶜ ū = (P u)‾`

(`TauCeti.BundleTest.extendBundleDistributionCLM_intrinsicConj_conjCLM`), for the conjugation
`TauCeti.BundleDistribution.conjCLM` of distributional sections.

**Real operators.** Let `D : Γ(V) → Γ(W)` be a real operator whose complexification `D_ℂ` is a
classical pseudodifferential operator of order `m`. It maps bundle tests of `V` to bundle tests of
`W` continuously (`TauCeti.BundleTest.realSectionPseudodifferentialCLM`), and this map has a density
transpose, so `D` acts on the distributional sections of `V`. Since `D_ℂ` is its own conjugate, its
action commutes with conjugation
(`TauCeti.BundleTest.extendBundleDistributionCLM_complexifyLinearMap_conjCLM`), so it preserves the
distributional sections fixed by conjugation, and on them it is the action of `D`:

`D_ℂ (1 ⊗ v) = 1 ⊗ D v`

(`TauCeti.BundleTest.extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM`). The action
of `D` extends `D` from smooth sections, compactly supported or not, is compatible with composition,
and is the usual action when `D` is a differential operator. It does not enlarge wave front sets,
since neither `D_ℂ` nor the passage between `v` and `1 ⊗ v` does, and microlocal elliptic
regularity holds for it with the characteristic set of `D_ℂ`.

**Formal adjoints.** If `M` and the bundles carry Riemannian metrics and `D'` is a formal adjoint of
`D`, then for the Riemannian density `ρ` the density transpose of `D` sends the dual-density test
`⟪w, ·⟫ ρ` of a smooth section `w` to `⟪D' w, ·⟫ ρ`
(`TauCeti.BundleTest.densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE`).

## Main definitions

* `TauCeti.BundleTest.realSectionPseudodifferentialCLM`: the action on bundle tests of a real
  operator whose complexification is a classical pseudodifferential operator.

## Main results

* `TauCeti.BundleTest.extendBundleDistributionCLM_intrinsicConj_conjCLM`: conjugation intertwines
  the actions of `P` and `Pᶜ` on distributional sections.
* `TauCeti.BundleTest.extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM`,
  `TauCeti.BundleTest.realPartCLM_extendBundleDistributionCLM_complexifyLinearMap`,
  `TauCeti.BundleTest.imaginaryPartCLM_extendBundleDistributionCLM_complexifyLinearMap`:
  `D_ℂ (1 ⊗ v) = 1 ⊗ D v`, `Re (D_ℂ u) = D (Re u)` and `Im (D_ℂ u) = D (Im u)`.
* `TauCeti.BundleTest.extendBundleDistributionCLM_realSectionPseudodifferentialCLM_ofSection`: the
  action of `D` on distributional sections extends `D`.
* `waveFrontSet_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset`,
  `sobolevWaveFrontSet_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset`,
  `singularSupport_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset`, in the
  namespace `TauCeti.BundleTest`: `WF(D v) ⊆ WF(v)`, `WF_{s - m}(D v) ⊆ WF_s(v)`, and the singular
  support of `D v` lies in that of `v`.
* `waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_real_union`,
  `sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_real_union`, in the
  namespace `TauCeti.BundleTest`: **microlocal elliptic regularity**,
  `WF(v) ⊆ WF(D v) ∪ Char(D_ℂ) ∪ -Char(D_ℂ)`, and its `H^s` form.
* `densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE`,
  `densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE_eq_zero_iff`, in the namespace
  `TauCeti.BundleTest`: the density transpose of `D` through a formal adjoint `D'`, and its kernel
  on the tests `⟪w, ·⟫ ρ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter III,
  §16 (real operators as the operators commuting with conjugation).
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct CompactConvergenceCLM

namespace TauCeti.BundleTest

open BundleDistribution

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {m : ℝ}
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

/-! ### Real operators on bundle tests -/

variable (D) in
/-- **The action of a real pseudodifferential operator on bundle tests.** A real operator
`D : Γ(V) → Γ(W)` whose complexification is a classical pseudodifferential operator is properly
supported, so it maps bundle tests of `V` to bundle tests of `W`. It is continuous, as the real part
of the action of the complexification on the tests `1 ⊗ s`. -/
def realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleTest 𝓘(ℝ, CoordinateSpace n) F V →L[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) G W :=
  realPartCLM ∘L sectionPseudodifferentialCLM (complexifyLinearMap D) hD ∘L oneTmulCLM

/-- The action of `D` on a bundle test is the action of `D` on its underlying section. -/
theorem realSectionPseudodifferentialCLM_apply
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) F V) (x : M) :
    realSectionPseudodifferentialCLM D hD s x = D ((ofCompactlySupported _ F V).symm s).val x := by
  simp [realSectionPseudodifferentialCLM]

/-- The section underlying the action of `D` on a bundle test is `D` applied to the section
underlying the test. -/
@[simp]
theorem coe_ofCompactlySupported_symm_realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) F V) :
    ((ofCompactlySupported _ G W).symm (realSectionPseudodifferentialCLM D hD s)).val =
      D ((ofCompactlySupported _ F V).symm s).val :=
  ContMDiffSection.ext (realSectionPseudodifferentialCLM_apply hD s)

/-- The action of `D` on bundle tests does not depend on the order assigned to `D`. -/
theorem realSectionPseudodifferentialCLM_eq_of_mem {m' : ℝ}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m') :
    realSectionPseudodifferentialCLM D hD = realSectionPseudodifferentialCLM D hD' := by
  ext
  simp

/-- The identity acts on bundle tests as the identity. -/
@[simp]
theorem realSectionPseudodifferentialCLM_id
    (h : complexifyLinearMap (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] _) ∈
      sectionClassicalPseudodifferentialOperators m) :
    realSectionPseudodifferentialCLM LinearMap.id h =
      ContinuousLinearMap.id ℝ (BundleTest 𝓘(ℝ, CoordinateSpace n) F V) := by
  ext
  simp

/-- On a compact manifold, a real pseudodifferential operator acts on the bundle test of a smooth
section as it acts on the section. -/
@[simp]
theorem realSectionPseudodifferentialCLM_ofCompactSpace [CompactSpace M]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
    realSectionPseudodifferentialCLM D hD (ofCompactSpace _ F V s) = ofCompactSpace _ G W (D s) :=
  BundleTest.ext fun x ↦ by simp

/-- The zero operator acts on bundle tests as zero. -/
@[simp]
theorem realSectionPseudodifferentialCLM_zero
    (h : complexifyLinearMap (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯) ∈ sectionClassicalPseudodifferentialOperators m) :
    realSectionPseudodifferentialCLM 0 h = 0 := by
  ext
  simp

/-- The action on bundle tests of a sum of real operators, of any orders, is the sum of the
actions. -/
theorem realSectionPseudodifferentialCLM_add {m' m'' : ℝ}
    {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D + D') ∈ sectionClassicalPseudodifferentialOperators m'') :
    realSectionPseudodifferentialCLM (D + D') hDD' =
      realSectionPseudodifferentialCLM D hD + realSectionPseudodifferentialCLM D' hD' := by
  ext
  simp

/-- The action on bundle tests of a difference of real operators, of any orders, is the difference
of the actions. -/
theorem realSectionPseudodifferentialCLM_sub {m' m'' : ℝ}
    {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D - D') ∈ sectionClassicalPseudodifferentialOperators m'') :
    realSectionPseudodifferentialCLM (D - D') hDD' =
      realSectionPseudodifferentialCLM D hD - realSectionPseudodifferentialCLM D' hD' := by
  ext
  simp

/-- The action on bundle tests of a real multiple of a real operator is the multiple of the action,
at any orders. -/
theorem realSectionPseudodifferentialCLM_smul (c : ℝ) {m' : ℝ}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hcD : complexifyLinearMap (c • D) ∈ sectionClassicalPseudodifferentialOperators m') :
    realSectionPseudodifferentialCLM (c • D) hcD = c • realSectionPseudodifferentialCLM D hD := by
  ext
  simp

/-- If `D` is local, meaning that `D s` vanishes at `x` whenever `s` vanishes near `x`, its action
on bundle tests is its action as a local operator, `TauCeti.BundleTest.localOperatorCLM`. This
applies to differential operators. -/
theorem realSectionPseudodifferentialCLM_eq_localOperatorCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (x : M),
      (∀ᶠ y in nhds x, s y = 0) → D s x = 0) :
    realSectionPseudodifferentialCLM D hD = localOperatorCLM D hloc := by
  ext s x
  rw [realSectionPseudodifferentialCLM_apply, localOperatorCLM_apply]

section Comp

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [∀ x, IsTopologicalAddGroup (U x)]
  [∀ x, ContinuousSMul ℝ (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
  [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯}
  {m' m'' : ℝ}

/-- The action on bundle tests of a composite of real operators is the composite of the actions. -/
theorem realSectionPseudodifferentialCLM_comp
    (hR : complexifyLinearMap R ∈ sectionClassicalPseudodifferentialOperators m')
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hRD : complexifyLinearMap (R ∘ₗ D) ∈ sectionClassicalPseudodifferentialOperators m'') :
    realSectionPseudodifferentialCLM (R ∘ₗ D) hRD =
      realSectionPseudodifferentialCLM R hR ∘L realSectionPseudodifferentialCLM D hD := by
  ext s x
  simp

end Comp

/-! ### Conjugation and the action on distributional sections -/

variable [NeZero n]

section Conj

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯ →ₗ[ℂ]
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯}

/-- **The conjugate operator on distributional sections.** For a classical pseudodifferential
operator `P : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` and its conjugate `Pᶜ s = conj (P (conj s))`, the actions on
distributional sections satisfy `Pᶜ ū = (P u)‾`. -/
theorem extendBundleDistributionCLM_intrinsicConj_conjCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPc : ContMDiffSection.intrinsicConj P ∈ sectionClassicalPseudodifferentialOperators m :=
      intrinsicConj_mem_sectionClassicalPseudodifferentialOperators hP)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    (sectionPseudodifferentialCLM (ContMDiffSection.intrinsicConj P)
        hPc).extendBundleDistributionCLM (BundleDistribution.conjCLM u) =
      BundleDistribution.conjCLM
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) := by
  -- On bundle tests, `Pᶜ ∘ conj = conj ∘ P`.
  have key : sectionPseudodifferentialCLM (ContMDiffSection.intrinsicConj P) hPc ∘L conjCLM =
      conjCLM ∘L sectionPseudodifferentialCLM P hP := by
    ext s x
    simp
  simpa only [extendBundleDistributionCLM_conjCLM] using
    ContinuousLinearMap.extendBundleDistributionCLM_extendBundleDistributionCLM_of_comp_eq key
      ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hPc⟩
      ⟨_, isDensityTranspose_conjCLM⟩ ⟨_, isDensityTranspose_conjCLM⟩
      ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP⟩ u

end Conj

/-- **Real pseudodifferential operators have density transposes.** -/
theorem isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) :
    (realSectionPseudodifferentialCLM D hD).IsDensityTranspose
      (realSectionPseudodifferentialCLM D hD).densityTranspose :=
  (isDensityTranspose_realPartCLM.comp
    ((isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hD).comp
      isDensityTranspose_oneTmulCLM)).isDensityTranspose_densityTranspose

/-- **The complexification of a real operator commutes with conjugation of distributional
sections.** -/
@[simp]
theorem extendBundleDistributionCLM_complexifyLinearMap_conjCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    (sectionPseudodifferentialCLM (complexifyLinearMap D) hD).extendBundleDistributionCLM
        (BundleDistribution.conjCLM u) =
      BundleDistribution.conjCLM ((sectionPseudodifferentialCLM (complexifyLinearMap D)
        hD).extendBundleDistributionCLM u) := by
  simpa only [intrinsicConj_complexifyLinearMap] using
    extendBundleDistributionCLM_intrinsicConj_conjCLM hD
      (by rwa [intrinsicConj_complexifyLinearMap]) u

omit [NeZero n] in
/-- On bundle tests, `D_ℂ (1 ⊗ s) = 1 ⊗ D s`. -/
theorem sectionPseudodifferentialCLM_comp_oneTmulCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionPseudodifferentialCLM (complexifyLinearMap D) hD ∘L oneTmulCLM =
      oneTmulCLM ∘L realSectionPseudodifferentialCLM D hD := by
  ext s x
  simp

/-- **Real operators on real distributional sections.** For a real operator `D : Γ(V) → Γ(W)` whose
complexification `D_ℂ` is a classical pseudodifferential operator, `D_ℂ (1 ⊗ v) = 1 ⊗ D v` for every
distributional section `v` of `V`. -/
@[simp]
theorem extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    (sectionPseudodifferentialCLM (complexifyLinearMap D) hD).extendBundleDistributionCLM
        (BundleDistribution.oneTmulCLM v) =
      BundleDistribution.oneTmulCLM
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) := by
  simpa only [extendBundleDistributionCLM_oneTmulCLM] using
    ContinuousLinearMap.extendBundleDistributionCLM_extendBundleDistributionCLM_of_comp_eq
      (sectionPseudodifferentialCLM_comp_oneTmulCLM hD)
      ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_oneTmulCLM⟩ ⟨_, isDensityTranspose_oneTmulCLM⟩
      ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩ v

/-- **The density transpose of the complexification**: restricting `D_ℂᵗ ψ` to the real bundle `V`
is applying `Dᵗ` to the restriction of `ψ` to `W`, for every dual-density test `ψ` of `ℂ ⊗ W`. -/
theorem precompCLM_oneTmulCLM_densityTranspose_complexifyLinearMap
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M (Complexification G) fun x ↦ ℂ ⊗[ℝ] W x) :
    precompCLM contMDiff_oneTmulCLM_bundle
        ((sectionPseudodifferentialCLM (complexifyLinearMap D) hD).densityTranspose ψ) =
      (realSectionPseudodifferentialCLM D hD).densityTranspose
        (precompCLM contMDiff_oneTmulCLM_bundle ψ) := by
  simpa only [isDensityTranspose_oneTmulCLM.densityTranspose_eq] using
    ContinuousLinearMap.densityTranspose_densityTranspose_of_comp_eq
      (sectionPseudodifferentialCLM_comp_oneTmulCLM hD)
      ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_oneTmulCLM⟩ ⟨_, isDensityTranspose_oneTmulCLM⟩
      ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩ ψ

omit [NeZero n] in
/-- On bundle tests, `Re (D_ℂ s) = D (Re s)`. -/
theorem realPartCLM_comp_sectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) :
    realPartCLM ∘L sectionPseudodifferentialCLM (complexifyLinearMap D) hD =
      realSectionPseudodifferentialCLM D hD ∘L realPartCLM := by
  ext s x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BundleTest.realPartCLM_apply, sectionPseudodifferentialCLM_apply,
    realSectionPseudodifferentialCLM_apply, coe_ofCompactlySupported_symm_realPartCLM,
    ← realPartLinearMap_apply, realPartLinearMap_complexifyLinearMap]

/-- **The action of the complexification on real parts**: `Re (D_ℂ u) = D (Re u)` for every
distributional section `u` of `ℂ ⊗ V`. -/
@[simp]
theorem realPartCLM_extendBundleDistributionCLM_complexifyLinearMap
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    BundleDistribution.realPartCLM ((sectionPseudodifferentialCLM (complexifyLinearMap D)
        hD).extendBundleDistributionCLM u) =
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM
        (BundleDistribution.realPartCLM u) := by
  simpa only [extendBundleDistributionCLM_realPartCLM] using
    ContinuousLinearMap.extendBundleDistributionCLM_extendBundleDistributionCLM_of_comp_eq
      (realPartCLM_comp_sectionPseudodifferentialCLM hD) ⟨_, isDensityTranspose_realPartCLM⟩
      ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_realPartCLM⟩ u

/-- **The density transpose of the complexification on real parts**: `D_ℂᵗ (φ ∘ Re)` is
`(Dᵗ φ) ∘ Re` for every dual-density test `φ` of `W`. -/
theorem precompCLM_realPartCLM_densityTranspose_realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W) :
    precompCLM contMDiff_realPartCLM_bundle
        ((realSectionPseudodifferentialCLM D hD).densityTranspose φ) =
      (sectionPseudodifferentialCLM (complexifyLinearMap D) hD).densityTranspose
        (precompCLM contMDiff_realPartCLM_bundle φ) := by
  simpa only [isDensityTranspose_realPartCLM.densityTranspose_eq] using
    (ContinuousLinearMap.densityTranspose_densityTranspose_of_comp_eq
      (realPartCLM_comp_sectionPseudodifferentialCLM hD) ⟨_, isDensityTranspose_realPartCLM⟩
      ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_realPartCLM⟩ φ).symm

omit [NeZero n] in
/-- On bundle tests, `Im (D_ℂ s) = D (Im s)`. -/
theorem imaginaryPartCLM_comp_sectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) :
    imaginaryPartCLM ∘L sectionPseudodifferentialCLM (complexifyLinearMap D) hD =
      realSectionPseudodifferentialCLM D hD ∘L imaginaryPartCLM := by
  ext s x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BundleTest.imaginaryPartCLM_apply, sectionPseudodifferentialCLM_apply,
    realSectionPseudodifferentialCLM_apply, coe_ofCompactlySupported_symm_imaginaryPartCLM,
    ← imaginaryPartLinearMap_apply, imaginaryPartLinearMap_complexifyLinearMap]

/-- **The action of the complexification on imaginary parts**: `Im (D_ℂ u) = D (Im u)` for every
distributional section `u` of `ℂ ⊗ V`. -/
@[simp]
theorem imaginaryPartCLM_extendBundleDistributionCLM_complexifyLinearMap
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    BundleDistribution.imaginaryPartCLM ((sectionPseudodifferentialCLM (complexifyLinearMap D)
        hD).extendBundleDistributionCLM u) =
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM
        (BundleDistribution.imaginaryPartCLM u) := by
  simpa only [extendBundleDistributionCLM_imaginaryPartCLM] using
    ContinuousLinearMap.extendBundleDistributionCLM_extendBundleDistributionCLM_of_comp_eq
      (imaginaryPartCLM_comp_sectionPseudodifferentialCLM hD)
      ⟨_, isDensityTranspose_imaginaryPartCLM⟩
      ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩
      ⟨_, isDensityTranspose_imaginaryPartCLM⟩ u

/-- The action of a real operator on distributional sections extends the operator: it sends the
distributional section of a smooth section `s` of `V`, compactly supported or not, to that of
`D s`. -/
@[simp]
theorem extendBundleDistributionCLM_realSectionPseudodifferentialCLM_ofSection
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM (ofSection _ F s) =
      ofSection _ G (D s) := by
  apply BundleDistribution.oneTmulCLM_injective
  rw [← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM, oneTmulCLM_ofSection,
    oneTmulCLM_ofSection,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection,
    complexifyLinearMap_oneTmulLinearMap]

/-- **The action on distributional sections of a composite** of real operators `D : Γ(V) → Γ(W)`
and `R : Γ(W) → Γ(U)` is the composite of their actions. -/
theorem extendBundleDistributionCLM_realSectionPseudodifferentialCLM_comp
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
    [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [∀ x, IsTopologicalAddGroup (U x)]
    [∀ x, ContinuousSMul ℝ (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
    [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯}
    {m' m'' : ℝ}
    (hR : complexifyLinearMap R ∈ sectionClassicalPseudodifferentialOperators m')
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hRD : complexifyLinearMap (R ∘ₗ D) ∈ sectionClassicalPseudodifferentialOperators m'') :
    (realSectionPseudodifferentialCLM (R ∘ₗ D) hRD).extendBundleDistributionCLM =
      (realSectionPseudodifferentialCLM R hR).extendBundleDistributionCLM ∘L
        (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM := by
  rw [realSectionPseudodifferentialCLM_comp hR hD hRD]
  exact ContinuousLinearMap.extendBundleDistributionCLM_comp
    ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hR⟩
    ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩

/-- **The action on distributional sections of a sum** of real operators
`D, D' : Γ(V) → Γ(W)`, of any orders, is the sum of their actions. -/
theorem extendBundleDistributionCLM_realSectionPseudodifferentialCLM_add {m' m'' : ℝ}
    {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D + D') ∈ sectionClassicalPseudodifferentialOperators m'') :
    (realSectionPseudodifferentialCLM (D + D') hDD').extendBundleDistributionCLM =
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM +
        (realSectionPseudodifferentialCLM D' hD').extendBundleDistributionCLM := by
  rw [realSectionPseudodifferentialCLM_add hD hD' hDD']
  exact ContinuousLinearMap.extendBundleDistributionCLM_add
    ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩
    ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD'⟩

/-- **The action on distributional sections of a difference** of real operators
`D, D' : Γ(V) → Γ(W)`, of any orders, is the difference of their actions. -/
theorem extendBundleDistributionCLM_realSectionPseudodifferentialCLM_sub {m' m'' : ℝ}
    {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D - D') ∈ sectionClassicalPseudodifferentialOperators m'') :
    (realSectionPseudodifferentialCLM (D - D') hDD').extendBundleDistributionCLM =
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM -
        (realSectionPseudodifferentialCLM D' hD').extendBundleDistributionCLM := by
  rw [realSectionPseudodifferentialCLM_sub hD hD' hDD']
  exact ContinuousLinearMap.extendBundleDistributionCLM_sub
    ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD⟩
    ⟨_, isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD'⟩

omit [NeZero n] in
/-- **The action on distributional sections of a real multiple** `c • D` of a real operator, at
any orders, is the multiple of the action of `D`. -/
theorem extendBundleDistributionCLM_realSectionPseudodifferentialCLM_smul (c : ℝ) {m' : ℝ}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hcD : complexifyLinearMap (c • D) ∈ sectionClassicalPseudodifferentialOperators m') :
    (realSectionPseudodifferentialCLM (c • D) hcD).extendBundleDistributionCLM =
      c • (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM := by
  rw [realSectionPseudodifferentialCLM_smul c hD hcD,
    ContinuousLinearMap.extendBundleDistributionCLM_smul]

omit [NeZero n] in
/-- For a differential operator `D : Γ(V) → Γ(W)`, the action on distributional sections as a real
pseudodifferential operator is `TauCeti.BundleDistribution.differentialOperatorCLM`. -/
theorem extendBundleDistributionCLM_realSectionPseudodifferentialCLM_eq_differentialOperatorCLM
    {k : ℕ} (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDk : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k) :
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM =
      differentialOperatorCLM hDk := by
  ext v φ
  rw [realSectionPseudodifferentialCLM_eq_localOperatorCLM hD fun _ _ ↦
      differentialOperators_section_apply_eq_zero_of_eventuallyEq hDk,
    ContinuousLinearMap.extendBundleDistributionCLM_apply,
    (isDensityTranspose_localOperatorCLM_densityTranspose hDk).densityTranspose_eq,
    differentialOperatorCLM_apply]

/-! ### Microlocality -/

/-- **Real pseudodifferential operators do not enlarge wave front sets**: `WF(D v) ⊆ WF(v)` for
every distributional section `v` of the real bundle `V`. -/
theorem waveFrontSet_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) v := by
  rw [← waveFrontSet_oneTmulCLM, ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    ← waveFrontSet_oneTmulCLM v]
  exact waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hD _

/-- **The order shift of the `H^s` wave front set for real operators**: `WF_{s - m}(D v) ⊆ WF_s(v)`
for a real operator `D` of order `m` and a distributional section `v` of `V`. -/
theorem sobolevWaveFrontSet_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s v := by
  rw [← sobolevWaveFrontSet_oneTmulCLM,
    ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    ← sobolevWaveFrontSet_oneTmulCLM s v]
  exact sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hD s _

/-- **Real operators are pseudolocal on distributional sections**: the singular support of `D v`
lies in that of `v`. -/
theorem singularSupport_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    singularSupport 𝓘(ℝ, CoordinateSpace n)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ⊆
      singularSupport 𝓘(ℝ, CoordinateSpace n) v := by
  rw [← singularSupport_oneTmulCLM, ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    ← singularSupport_oneTmulCLM v]
  exact singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hD _

/-- **Microlocal elliptic regularity for real operators.** For a real operator `D : Γ(V) → Γ(W)`
whose complexification `D_ℂ` is a classical pseudodifferential operator, and a distributional
section `v` of `V`, `WF(v) ⊆ WF(D v) ∪ Char(D_ℂ) ∪ -Char(D_ℂ)`, where `-Char(D_ℂ)` consists of the
covectors `ξ` with `-ξ ∈ Char(D_ℂ)`. -/
theorem waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_real_union
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) v ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ∪
        sectionClassicalCharacteristicSet m (complexifyLinearMap D) ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈
            sectionClassicalCharacteristicSet m (complexifyLinearMap D)} := by
  rw [← waveFrontSet_oneTmulCLM v,
    ← waveFrontSet_oneTmulCLM
      ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v),
    ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM]
  exact waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union hD _

/-- **Microlocal Sobolev elliptic regularity for real operators.** For a real operator
`D : Γ(V) → Γ(W)` whose complexification `D_ℂ` is a classical pseudodifferential operator of order
`m`, a distributional section `v` of `V` and every real `s`,
`WF_{s + m}(v) ⊆ WF_s(D v) ∪ Char(D_ℂ) ∪ -Char(D_ℂ)`. -/
theorem sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_real_union
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) v ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ∪
        sectionClassicalCharacteristicSet m (complexifyLinearMap D) ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈
            sectionClassicalCharacteristicSet m (complexifyLinearMap D)} := by
  rw [← sobolevWaveFrontSet_oneTmulCLM (s + m) v,
    ← sobolevWaveFrontSet_oneTmulCLM s
      ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v),
    ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM]
  exact sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union hD s _

end TauCeti.BundleTest

/-! ### Formal adjoints -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.BundleTest

-- A smooth Riemannian metric on `M` is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  (gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  (hgV : ∀ x (v w : V x), gV.inner x v w = ⟪v, w⟫)
  (gW : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W)
  (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)
  (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
  {m : ℝ} (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)

include hgV hgW hDD' in
/-- **The density transpose of a real operator through a formal adjoint.** Let `D` be a real
operator whose complexification is a classical pseudodifferential operator, and let `D'` be a formal
adjoint of `D` for the Riemannian volume. For the Riemannian density `ρ`, the density transpose of
`D` sends the dual-density test `⟪w, ·⟫ ρ` of a smooth section `w` of `W` to `⟪D' w, ·⟫ ρ`. Nothing
is assumed of `D'` beyond being a formal adjoint. -/
theorem densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯) :
    (realSectionPseudodifferentialCLM D hD).densityTranspose
        (dualDensityCLE gW riemannianDensitySection_ne_zero (ofCompactSpace _ G W w)) =
      dualDensityCLE gV riemannianDensitySection_ne_zero (ofCompactSpace _ F V (D' w)) := by
  -- Both sides pair with a smooth section `u` to `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV`.
  have hw : IsCompact w.tsupport := w.isClosed_tsupport.isCompact
  have : IsContinuousRiemannianBundle F V :=
    ⟨gV.inner, gV.contMDiff.continuous, fun x v w ↦ (hgV x v w).symm⟩
  have : IsContinuousRiemannianBundle G W :=
    ⟨gW.inner, gW.contMDiff.continuous, fun x v w ↦ (hgW x v w).symm⟩
  refine ext_integralDensity fun t ↦ ?_
  obtain ⟨u, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) F V).surjective t
  rw [ContinuousLinearMap.isDensityTranspose_iff.1
      (isDensityTranspose_densityTranspose_realSectionPseudodifferentialCLM hD),
    realSectionPseudodifferentialCLM_ofCompactSpace]
  simp only [ofCompactSpace_apply]
  rw [integralDensity_dualDensityCLE_riemannianDensitySection gW hgW,
    integralDensity_dualDensityCLE_riemannianDensitySection gV hgV]
  simpa only [ofCompactSpace_apply, real_inner_comm] using hDD'.integral_inner_eq (s := u) (.inr hw)

include hgV hgW hDD' in
/-- The dual-density test `⟪w, ·⟫ ρ` of a smooth section `w` is killed by the density transpose of
`D` exactly when `D' w = 0`, for a formal adjoint `D'` of `D`. -/
theorem densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE_eq_zero_iff
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯) :
    (realSectionPseudodifferentialCLM D hD).densityTranspose
        (dualDensityCLE gW riemannianDensitySection_ne_zero (ofCompactSpace _ G W w)) = 0 ↔
      D' w = 0 := by
  rw [densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE gV hgV gW hgW hDD' hD]
  simp

end TauCeti.BundleTest
