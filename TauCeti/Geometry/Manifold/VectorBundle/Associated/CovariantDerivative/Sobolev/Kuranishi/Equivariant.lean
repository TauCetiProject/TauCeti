/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction

/-!
# Kuranishi's chart on a neighbourhood invariant under the stabilizer

Let `P` be a principal `G`-bundle over a connected compact Riemannian manifold `M`, with an
`Ad`-invariant inner product on the Lie algebra `𝔤`, and let `Θ` be a smooth connection form on `P`.
The stabilizer `Z_Θ` of `Θ` in the gauge group acts linearly on the space `H^s(T*M ⊗ ad P)` of
one-forms of class `H^s`. If the curvature of `Θ` is central, Kuranishi's chart straightens the
connections near `Θ` with `d_Θ^* η = 0` and `d_Θ^* (F_{Θ + η} - F_Θ) = 0` onto the harmonic
one-forms, and it commutes with `Z_Θ`
(`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`). This file shows
that its domain can be taken invariant under `Z_Θ`, using the invariant neighbourhoods of `0` of
`TauCeti.AssociatedBundle.exists_isOpen_forall_sobolevGaugeTransform_mem_subset`. The chart then
identifies the `Z_Θ`-orbits in the thickening near `Θ`, and their stabilizers, with those of the
linear action of `Z_Θ` on the finite-dimensional space of harmonic one-forms.

## Main results

* `sobolevStabilizerRepresentation_mem_sobolevHarmonicOneForms`, in the namespace
  `TauCeti.AssociatedBundle`: the stabilizer preserves the harmonic one-forms in `H^s`.
* `exists_openPartialHomeomorph_forall_sobolevGaugeTransform_mem_source`, in the namespace
  `TauCeti.AssociatedBundle`: Kuranishi's chart with invariant source and target.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Kuranishi models for moduli spaces of connections).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module MulOpposite
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

section Chart

open SmoothBundleForm

variable {κ : Type*} [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/- The quadratic term `(a, b) ↦ ½ [a ∧ b]` of the curvature, on `ad(P)`-valued one-forms. -/
local notation "Q₀" => wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀)

variable (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

omit [IsIsometricSMul G (AdjointModule IG G)] in
/-- The representation of the stabilizer of `Θ` on `H^s` preserves the space `ℋ¹_Θ` of harmonic
one-forms. -/
theorem sobolevStabilizerRepresentation_mem_sobolevHarmonicOneForms (u : gaugeStabilizer Θ)
    (a : B.sobolevSpace s) (ha : a ∈ sobolevHarmonicOneForms hΘ B s) :
    sobolevStabilizerRepresentation hΘ B s u a ∈ sobolevHarmonicOneForms hΘ B s := by
  obtain ⟨η, hη, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 ha
  rw [sobolevStabilizerRepresentation_apply, sobolevGaugeTransform_ofContMDiffSection,
    ofContMDiffSection_mem_sobolevHarmonicOneForms_iff, gaugeTransform_eq_gaugePullback_inv_add,
    (gaugeTransform_zero_eq_zero_iff hΘ).2 u.property, add_zero]
  exact (gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer hΘ _
    (inv_mem u.property)).2 hη

variable [PreconnectedSpace M]

include hβ in
/-- **Kuranishi's chart on an invariant neighbourhood.** Let `Θ` be a connection form with central
curvature on a principal `G`-bundle `P` over a connected compact Riemannian manifold `M`, with an
`Ad`-invariant inner product on the Lie algebra, and let `dim M < 2 s`. Kuranishi's chart `φ` of
`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`, which straightens
the thickening of the connections with curvature `F_Θ` onto the harmonic one-forms and commutes with
the stabilizer of `Θ` in the gauge group, can be chosen with source and target invariant under this
stabilizer. -/
theorem exists_openPartialHomeomorph_forall_sobolevGaugeTransform_mem_source
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ φ.source, sobolevGaugeTransform hΘ B s u a ∈ φ.source) ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ φ.target, sobolevGaugeTransform hΘ B s u a ∈ φ.target) ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a, φ (sobolevGaugeTransform hΘ B s u a) =
        sobolevGaugeTransform hΘ B s u (φ a)) ∧
      φ ⁻¹' (((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
          (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
        B.ofContMDiffSection s '' (covariantDerivative (F := AdjointModule IG G)
          Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφu, hφk, -⟩ :=
    exists_openPartialHomeomorph_preimage_harmonicOneForms hβ hΘ hcentral B hs
  obtain ⟨W, hWo, hW0, hW, hWφ⟩ := exists_isOpen_forall_sobolevGaugeTransform_mem_subset hΘ B s
    (φ.open_source.mem_nhds h0)
  have hsource : (φ.restrOpen W hWo).source = W := by
    rw [φ.restrOpen_source W hWo, Set.inter_eq_right.2 hWφ]
  -- The target is the image of the invariant source.
  have htarget : (φ.restrOpen W hWo).target = φ '' W := by
    rw [← (φ.restrOpen W hWo).image_source_eq_target, hsource, φ.coe_restrOpen hWo]
  refine ⟨φ.restrOpen W hWo, ?_⟩
  simp only [OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.coe_restrOpen_symm,
    hsource, htarget]
  refine ⟨hW0, hφ0, hφ', hφ, hφs.mono ?_, hW, fun u hu b hb ↦ ?_, hφu, hφk⟩
  · rw [← φ.image_source_eq_target]
    exact Set.image_mono hWφ
  · obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨_, hW u hu a ha, hφu u hu a⟩

end Chart

end TauCeti.AssociatedBundle
