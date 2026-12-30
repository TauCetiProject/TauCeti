/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Density of smooth sections in the distributional Sobolev spaces

A square chart partition of the dual-density bundle defines the Sobolev spaces `H^s` of
distributional sections of a finite-rank real vector bundle on a compact manifold without
boundary. A smooth section determines an element of each of these spaces, and the resulting
real-linear map has dense range for every real order `s`.

Reconstructions of tuples of Schwartz functions lie in every Sobolev order, so their singular
supports are empty. A locally finite smooth partition of unity, subordinate to the
neighbourhoods where the reconstruction agrees with a smooth section, combines these local smooth
representatives into smooth sections with exactly the reconstructed distributions. The density
of the Schwartz reconstructions gives density of the smooth sections.

## Main declarations

* `TauCeti.SquareChartPartition.forall_memSobolev_iff_singularSupport_eq_empty`: a distributional
  section lies in every Sobolev order exactly when its singular support is empty.
* `TauCeti.SquareChartPartition.exists_contMDiffSection_reconstruction_schwartzMap`:
  a Schwartz reconstruction is the distributional section of a smooth section.
* `TauCeti.SquareChartPartition.ofContMDiffSection`: the canonical linear map of smooth sections
  into the distributional Sobolev space.
* `TauCeti.SquareChartPartition.tendsto_ofContMDiffSection_of_le`: convergence of smooth sections
  in `H^s` implies convergence in `H^r` for `r ≤ s`.
* `TauCeti.SquareChartPartition.exists_ofContMDiffSection_eq_of_forall_exists_inclusion_eq`: an
  element of `H^r` that lifts to arbitrarily high orders is a smooth section.
* `TauCeti.SquareChartPartition.denseRange_ofContMDiffSection`: that map has dense range.
* `TauCeti.SquareChartPartition.eq_of_forall_ofContMDiffSection`: continuous functions on
  `H^s × H^t` are determined by their values on pairs of smooth sections.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology Distributions SchwartzMap CompactConvergenceCLM
  BesselPotentialSpace

namespace TauCeti.SquareChartPartition

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]

variable (A : SquareChartPartition ι I (G →L[ℝ] ℝ)
  (fun x ↦ W x →L[ℝ] DensityBundle I M x))

omit [SigmaCompactSpace M] in
/-- A distributional section lies in every real Sobolev order exactly when its singular support is
empty. -/
theorem forall_memSobolev_iff_singularSupport_eq_empty {T} :
    (∀ s, A.MemSobolev s T) ↔ BundleTest.singularSupport I T = ∅ := by
  simp only [A.memSobolev_iff_forall_isLocallySobolevAt, eq_empty_iff_forall_notMem,
    BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt]
  exact ⟨fun h _ ↦ .of_forall fun y s ↦ h s y, fun h s x ↦ (h x).self_of_nhds s⟩

/-- A reconstruction of Schwartz functions on the charts represents an actual smooth section. -/
theorem exists_contMDiffSection_reconstruction_schwartzMap
    (f : ι × Fin (Module.finrank ℝ (G →L[ℝ] ℝ)) → 𝓢(E, ℂ)) :
    ∃ u : Cₛ^∞⟮I; G, W⟯,
      A.reconstruction (fun k ↦ (f k : 𝓢'(E, ℂ))) = BundleDistribution.ofSection I G u :=
  BundleDistribution.singularSupport_eq_empty_iff_exists_contMDiffSection.1 <|
    A.forall_memSobolev_iff_singularSupport_eq_empty.1 fun t ↦
      A.memSobolev_reconstruction_schwartzMap t f

/-- The distributional section represented by a smooth section is in every real Sobolev order. -/
theorem memSobolev_ofSection (s : ℝ) (u : Cₛ^∞⟮I; G, W⟯) :
    A.MemSobolev s (BundleDistribution.ofSection I G u) :=
  A.forall_memSobolev_iff_singularSupport_eq_empty.2
    (BundleDistribution.singularSupport_ofSection_eq_empty u.contMDiff) s

/-- The canonical real-linear map from smooth sections to the distributional Sobolev space. -/
def ofContMDiffSection (s : ℝ) : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] A.sobolevSpace s where
  toFun u := A.ofMemSobolev s (A.memSobolev_ofSection s u)
  map_add' u v := by
    apply A.toDistribution_injective s
    rw [map_add, toDistribution_ofMemSobolev, toDistribution_ofMemSobolev,
      toDistribution_ofMemSobolev]
    exact BundleDistribution.ofSection_add (u.contMDiff.continuous.locallyIntegrableSection I)
      (v.contMDiff.continuous.locallyIntegrableSection I)
  map_smul' a u := by
    apply A.toDistribution_injective s
    rw [map_smul, RingHom.id_apply, toDistribution_ofMemSobolev, toDistribution_ofMemSobolev]
    exact BundleDistribution.ofSection_smul u a

/-- The smooth-section inclusion represents its native distributional section. -/
@[simp]
theorem toDistribution_ofContMDiffSection (s : ℝ) (u : Cₛ^∞⟮I; G, W⟯) :
    A.toDistribution s (A.ofContMDiffSection s u) = BundleDistribution.ofSection I G u :=
  A.toDistribution_ofMemSobolev s (A.memSobolev_ofSection s u)

/-- Lowering the order commutes with the smooth-section inclusion. -/
@[simp]
theorem inclusion_ofContMDiffSection {r s : ℝ} (h : r ≤ s) (u : Cₛ^∞⟮I; G, W⟯) :
    A.inclusion h (A.ofContMDiffSection s u) = A.ofContMDiffSection r u :=
  A.toDistribution_injective r (by simp)

/-- Smooth sections that converge in `H^s` converge in `H^r` for every `r ≤ s`. -/
theorem tendsto_ofContMDiffSection_of_le {r s : ℝ} (h : r ≤ s) {J : Type*} {l : Filter J}
    {u : J → Cₛ^∞⟮I; G, W⟯} {v : Cₛ^∞⟮I; G, W⟯}
    (hu : Tendsto (fun j ↦ A.ofContMDiffSection s (u j)) l (𝓝 (A.ofContMDiffSection s v))) :
    Tendsto (fun j ↦ A.ofContMDiffSection r (u j)) l (𝓝 (A.ofContMDiffSection r v)) := by
  simpa only [Function.comp_def, inclusion_ofContMDiffSection] using
    ((A.inclusion h).continuous.tendsto _).comp hu

/-- An element of a Sobolev space that lifts to arbitrarily high orders is a smooth section. -/
theorem exists_ofContMDiffSection_eq_of_forall_exists_inclusion_eq {r : ℝ} {u : A.sobolevSpace r}
    (hu : ∀ q, ∃ (t : ℝ) (_ : q ≤ t) (h : r ≤ t) (w : A.sobolevSpace t), A.inclusion h w = u) :
    ∃ v, A.ofContMDiffSection r v = u := by
  have h : BundleTest.singularSupport I (A.toDistribution r u) = ∅ :=
    A.forall_memSobolev_iff_singularSupport_eq_empty.1 fun q ↦ by
      obtain ⟨t, hqt, h, w, rfl⟩ := hu q
      rw [toDistribution_inclusion]
      exact (A.memSobolev_toDistribution t w).mono hqt
  obtain ⟨v, hv⟩ := BundleDistribution.singularSupport_eq_empty_iff_exists_contMDiffSection.1 h
  exact ⟨v, A.toDistribution_injective r (by simp [hv])⟩

/-- The identification of the Sobolev spaces of two square chart partitions fixes smooth
sections. -/
@[simp]
theorem sobolevSpaceCongr_ofContMDiffSection {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ I (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)) (s : ℝ)
    (u : Cₛ^∞⟮I; G, W⟯) :
    A.sobolevSpaceCongr B s (A.ofContMDiffSection s u) = B.ofContMDiffSection s u :=
  B.toDistribution_injective s (by simp)

/-- Distinct smooth sections give distinct elements of the Sobolev space. -/
theorem ofContMDiffSection_injective (s : ℝ) : Function.Injective (A.ofContMDiffSection s) := by
  intro u v h
  have heq : BundleDistribution.ofSection I G u = BundleDistribution.ofSection I G v := by
    simpa using congrArg (A.toDistribution s) h
  ext x
  exact congrFun (BundleDistribution.ofSection_injective_of_continuous
    u.contMDiff.continuous v.contMDiff.continuous heq) x

/-- Smooth sections are norm dense in the distributional Sobolev space at every real order. -/
theorem denseRange_ofContMDiffSection (s : ℝ) : DenseRange (A.ofContMDiffSection s) :=
  (A.denseRange_sobolevReconstruction_toBesselPotentialSpaceCLM s).mono <| by
    rintro _ ⟨f, rfl⟩
    obtain ⟨u, hu⟩ := A.exists_contMDiffSection_reconstruction_schwartzMap f
    refine ⟨u, A.toDistribution_injective s ?_⟩
    simpa only [toDistribution_ofContMDiffSection, sobolevReconstruction_toBesselPotentialSpaceCLM,
      toDistribution_ofMemSobolev] using hu.symm

/-- Two continuous functions on `H^s × H^t` that agree on pairs of smooth sections are equal. -/
theorem eq_of_forall_ofContMDiffSection {κ : Type*} [Fintype κ]
    (C : SquareChartPartition κ I (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)) {s t : ℝ}
    {X : Type*} [TopologicalSpace X] [T2Space X] {f f' : A.sobolevSpace s → C.sobolevSpace t → X}
    (hf : Continuous fun p : A.sobolevSpace s × C.sobolevSpace t ↦ f p.1 p.2)
    (hf' : Continuous fun p : A.sobolevSpace s × C.sobolevSpace t ↦ f' p.1 p.2)
    (hff' : ∀ φ ψ : Cₛ^∞⟮I; G, W⟯, f (A.ofContMDiffSection s φ) (C.ofContMDiffSection t ψ) =
      f' (A.ofContMDiffSection s φ) (C.ofContMDiffSection t ψ))
    (u : A.sobolevSpace s) (v : C.sobolevSpace t) : f u v = f' u v :=
  congrFun (((A.denseRange_ofContMDiffSection s).prodMap
    (C.denseRange_ofContMDiffSection t)).equalizer hf hf' (funext fun p ↦ hff' p.1 p.2)) (u, v)

end TauCeti.SquareChartPartition
