/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Topology.VectorBundle.Smul

/-!
# The support of the distributional section of a section

Let `u` be a section of a smooth vector bundle `W → M`, and
`TauCeti.BundleDistribution.ofSection I G u` its distributional section, the functional
`φ ↦ ∫ φ (u)` on the dual-density tests. Its support (`TauCeti.BundleTest.dsupport`) lies in the
closed support of `u`
(`TauCeti.BundleDistribution.dsupport_ofSection_subset_tsupport`): a test supported where `u`
vanishes pairs with `u` to a zero density. For a continuous section the two supports agree
(`TauCeti.BundleDistribution.dsupport_ofSection`), so `u` vanishes at every point outside the
support of its distributional section
(`TauCeti.BundleDistribution.eq_zero_of_notMem_dsupport_ofSection`). Indeed, if `ofSection u`
vanishes on an open set `U` containing `x`, then for a cutoff `ρ` supported in `U` and equal to
`1` near `x` the distributional section of `ρ u` is zero, since `∫ φ (ρ u) = ∫ (ρ φ) (u)`. As
`ofSection` is injective on continuous sections
(`TauCeti.BundleDistribution.ofSection_injective_of_continuous`), `ρ u = 0`, so `u x = 0`.

The product of the distributional section of a continuous section `u` with a smooth function `f` is
the distributional section of `f u`
(`TauCeti.BundleDistribution.smulLeftDualCLM_ofSection_of_continuous`, and
`TauCeti.BundleDistribution.smulLeftDualCLM_ofSection` for smooth sections). So multiplication by
`f` preserves agreement near a point with a smooth section
(`TauCeti.BundleDistribution.notMem_dsupport_smulLeftDualCLM_sub_ofSection`).

The description of the support is the bundle form of the scalar statements
`Distribution.dsupport_ofFun_subset_tsupport` and
`Distribution.ae_eq_zero_of_notMem_dsupport_ofFun`. It turns statements about the support of a
distributional section into pointwise statements about a continuous section, for instance for the
outputs of an operator described by its Schwartz kernel.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution

section NormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {u : (x : M) → W x}

omit [FiniteDimensional ℝ G] in
/-- The distributional section of a section `u` is supported in the closed support of `u`. -/
theorem dsupport_ofSection_subset_tsupport (u : (x : M) → W x) :
    BundleTest.dsupport (ofSection I G u) ⊆ closure {x | u x ≠ 0} := by
  by_cases hu : LocallyIntegrableSection I G u
  · intro x hx
    by_contra hxu
    refine BundleTest.notMem_dsupport_iff.2 ⟨(closure {x | u x ≠ 0})ᶜ,
      isClosed_closure.isOpen_compl, hxu, BundleTest.isVanishingOn_iff.2 fun φ hφ ↦ ?_⟩ hx
    -- The paired density `y ↦ φ y (u y)` vanishes everywhere.
    have h0 : (fun y ↦ φ y (u y)) = 0 := by
      funext y
      by_cases hy : φ y = 0
      · simp [hy]
      · have : u y = 0 := not_not.1 fun h ↦ hφ (subset_closure hy) (subset_closure h)
        simp [this]
    rw [ofSection_apply hu, h0, integralDensity_zero]
  · simp [ofSection_eq_zero_of_not_locallyIntegrableSection hu]

open BundleTest

omit [FiniteDimensional ℝ G] in
/-- The product of the distributional section of a continuous section `u` with a smooth function
`f` is the distributional section of `f u`: `∫ φ (f u) = ∫ (f φ) (u)`. -/
theorem smulLeftDualCLM_ofSection_of_continuous (f : C^∞⟮I, M; ℝ⟯)
    (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x)) :
    smulLeftDualCLM f (ofSection I G u) = ofSection I G fun x ↦ f x • u x := by
  have hfu : Continuous fun x ↦ TotalSpace.mk' G x (f x • u x) :=
    (f.contMDiff.continuous.smul_totalSpace hu :)
  ext φ
  rw [smulLeftDualCLM_apply, ofSection_apply (hu.locallyIntegrableSection I),
    ofSection_apply (hfu.locallyIntegrableSection I)]
  congr 1
  funext x
  simp

omit [FiniteDimensional ℝ G] in
/-- The product of the distributional section of a smooth section `u` with a smooth function `f` is
the distributional section of `f u`. -/
@[simp]
theorem smulLeftDualCLM_ofSection (f : C^∞⟮I, M; ℝ⟯) (u : Cₛ^∞⟮I; G, W⟯) :
    smulLeftDualCLM f (ofSection I G u) = ofSection I G ⇑(f • u) := by
  rw [smulLeftDualCLM_ofSection_of_continuous f u.contMDiff.continuous]
  congr 1
  funext x
  simp

omit [FiniteDimensional ℝ G] in
/-- If a distributional section `T` agrees near `x` with the distributional section of the smooth
section `u`, then `f T`, for a smooth function `f`, agrees near `x` with that of `f u`. -/
theorem notMem_dsupport_smulLeftDualCLM_sub_ofSection {T : BundleDistribution I M G W} {x : M}
    {u : Cₛ^∞⟮I; G, W⟯} (hx : x ∉ dsupport ⇑(T - ofSection I G u)) (f : C^∞⟮I, M; ℝ⟯) :
    x ∉ dsupport ⇑(smulLeftDualCLM f T - ofSection I G ⇑(f • u)) := by
  rw [← smulLeftDualCLM_ofSection, ← map_sub]
  exact fun h ↦ hx (dsupport_smulLeftDualCLM_subset f _ h).1

end NormedSpace

section InnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {u : (x : M) → W x}

/-- A continuous section vanishes at every point outside the support of its distributional
section. -/
theorem eq_zero_of_notMem_dsupport_ofSection (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x))
    {x : M} (hx : x ∉ BundleTest.dsupport (ofSection I G u)) : u x = 0 := by
  obtain ⟨U, hU, hxU, hUu⟩ := BundleTest.notMem_dsupport_iff.1 hx
  obtain ⟨ρ, hρ, hρ1, -, hρU, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset I hU (singleton_subset_iff.2 hxU)
  let ρ' : C^∞⟮I, M; ℝ⟯ := ⟨ρ, hρ⟩
  have hρu : Continuous fun y ↦ TotalSpace.mk' G y (ρ' y • u y) :=
    (ρ'.contMDiff.continuous.smul_totalSpace hu :)
  -- The distributional section of `ρ u` is `ρ (ofSection u)`, which is zero: for a test `φ`,
  -- `ρ φ` is a test supported in `U`.
  have h0 : ofSection I G (fun y ↦ ρ' y • u y) = ofSection I G (fun y ↦ (0 : W y)) := by
    rw [← smulLeftDualCLM_ofSection_of_continuous ρ' hu, ofSection_zero]
    ext φ
    rw [BundleTest.smulLeftDualCLM_apply, zero_apply]
    exact BundleTest.isVanishingOn_iff.1 hUu (BundleTest.smulLeftCLM ρ' φ)
      (((BundleTest.tsupport_smulLeftCLM_subset ρ' φ).trans inter_subset_left).trans hρU)
  have h := congrFun (ofSection_injective_of_continuous hρu
    (Trivialization.continuous_zeroSection ℝ) h0) x
  simpa [ρ', hρ1.self_of_nhdsSet x rfl] using h

/-- **The support of the distributional section of a continuous section** is the closed support of
the section. -/
theorem dsupport_ofSection (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x)) :
    BundleTest.dsupport (ofSection I G u) = closure {x | u x ≠ 0} :=
  (dsupport_ofSection_subset_tsupport u).antisymm <| closure_minimal
    (fun _ hx ↦ not_not.1 fun hx' ↦ hx (eq_zero_of_notMem_dsupport_ofSection hu hx'))
    (BundleTest.isClosed_dsupport _)

end InnerProductSpace

end TauCeti.BundleDistribution
