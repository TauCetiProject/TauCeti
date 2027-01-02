/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Topology.Covering.AutomorphyBundle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse

/-!
# Smooth transitions and sections of automorphy bundles

For a smooth quotient covering, smoothness of an automorphy factor gives smoothness of the
bundle transitions. The regularity of a section is the regularity of its equivariant function
on the cover, tested in the chart through each lift. This also holds for regularity over a smaller
field, for instance for the real regularity of sections of a complex automorphy bundle.
-/

public section

open Bundle Set Topology VectorBundleCore
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section SectionRegularityRestrictScalars

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
  VectorBundleCore.vectorBundleRestrictScalars

variable {𝕜₀ : Type*} [NontriviallyNormedField 𝕜₀] [NormedAlgebra 𝕜₀ 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜₀ EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜₀ EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜₀ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜₀ EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {m n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜₀ F] [IsScalarTower 𝕜₀ 𝕜 F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ) (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  [hbundle : ContMDiffVectorBundle m F (hp.automorphyCore J hJ).Fiber IB]

/-- Let `𝕜` be a normed algebra over `𝕜₀`, for instance `𝕜₀ = ℝ` and `𝕜 = ℂ`. If `p` is a `C^n`
local diffeomorphism over `𝕜₀` at `y` and `m ≤ n`, a section of the automorphy bundle, whose fibres
are spaces over `𝕜`, is `C^m` over `𝕜₀` at `p y` exactly when the corresponding equivariant function
is `C^m` over `𝕜₀` at `y`. -/
theorem contMDiffAt_section_automorphyCore_iff_restrictScalars {y : E}
    (hpd : IsLocalDiffeomorphAt IE IB n p y) (hm : m ≤ n)
    {σ : ∀ x, (hp.automorphyCore J hJ).Fiber x} :
    ContMDiffAt IB (IB.prod 𝓘(𝕜₀, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) (p y) ↔
      ContMDiffAt IE 𝓘(𝕜₀, F) m (hp.automorphySectionEquiv J hJ σ : E → F) y := by
  have : MemTrivializationAtlas ((hp.automorphyCore J hJ).localTriv y) := ⟨⟨y, rfl⟩⟩
  rw [Trivialization.contMDiffAt_section_iff ((hp.automorphyCore J hJ).localTriv y)
      (hp.mem_automorphyCore_baseSet_self J hJ y),
    ← hpd.contMDiffAt_comp_iff hm]
  exact (hp.eventuallyEq_localTriv_automorphySectionEquiv J hJ σ y).contMDiffAt_iff

end SectionRegularityRestrictScalars

section SmoothCore

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}

/-- The transitions of a continuous automorphy factor are `C^n` when the factor and the
local diffeomorphism defining the cover are `C^n`. -/
theorem isContMDiff_automorphyCore {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ) (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJn : ∀ g, ContMDiff IE 𝓘(𝕜, F →L[𝕜] F) n fun y ↦ (J g y).val) :
    (hp.automorphyCore J hJ).IsContMDiff IB n where
  contMDiffOn_coordChange i j x hx := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    simp only [automorphyCore_baseSet] at hx
    have hinv := (hp.isLocalHomeomorph.isLocalDiffeomorphAt_localInverseAt hp_diff i hx.1)
    have hinv := hinv.contMDiffAt
    refine ((hJn (hp.deckChange i j x)).contMDiffAt.comp x hinv).congr_of_eventuallyEq ?_
    filter_upwards [hp.eventually_deckChange_eq hx] with z hz
    simp only [automorphyCore_coordChange, Function.comp_apply, hz]

section SectionRegularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ) (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  {m : ℕ∞ω} [hcore : (hp.automorphyCore J hJ).IsContMDiff IB m]

/-- If `p` is a `C^n` local diffeomorphism at `y` and `m ≤ n`, a section of the automorphy bundle
is `C^m` at `p y` exactly when the corresponding equivariant function is `C^m` at `y`. -/
theorem contMDiffAt_section_automorphyCore_iff {y : E}
    (hpd : IsLocalDiffeomorphAt IE IB n p y) (hm : m ≤ n)
    {σ : ∀ x, (hp.automorphyCore J hJ).Fiber x} :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) (p y) ↔
      ContMDiffAt IE 𝓘(𝕜, F) m (hp.automorphySectionEquiv J hJ σ : E → F) y :=
  -- The general lemma asks for a smooth bundle with the fibre action
  -- `VectorBundleCore.moduleFiberRestrictScalars 𝕜`. For `𝕜₀ = 𝕜` this is by definition the
  -- action `VectorBundleCore.moduleFiber` of the core, for which the instance is known: both are
  -- the action of `𝕜` on `F`. Instance search does not unfold the two actions far enough to
  -- identify them, so the instance is given explicitly.
  hp.contMDiffAt_section_automorphyCore_iff_restrictScalars (𝕜₀ := 𝕜) J hJ hpd hm
    (hbundle := inferInstanceAs (ContMDiffVectorBundle m F (hp.automorphyCore J hJ).Fiber IB))

/-- If `p` is a `C^n` local diffeomorphism and `m ≤ n`, a section of the automorphy bundle is
`C^m` exactly when the corresponding equivariant function is `C^m`. -/
theorem contMDiff_section_automorphyCore_iff (hpd : IsLocalDiffeomorph IE IB n p)
    (hm : m ≤ n)
    {σ : ∀ x, (hp.automorphyCore J hJ).Fiber x} :
    ContMDiff IB (IB.prod 𝓘(𝕜, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) ↔
      ContMDiff IE 𝓘(𝕜, F) m (hp.automorphySectionEquiv J hJ σ : E → F) := by
  refine ⟨fun h y ↦ (hp.contMDiffAt_section_automorphyCore_iff J hJ (hpd y) hm).1 (h (p y)),
    fun h x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hp.surjective x
  exact (hp.contMDiffAt_section_automorphyCore_iff J hJ (hpd y) hm).2 (h y)

end SectionRegularity

end SmoothCore

end IsQuotientCoveringMap
