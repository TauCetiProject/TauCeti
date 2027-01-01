/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.StabilizerType
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Gauge.Stabilizer

/-!
# One-forms of class `H^s` fixed by the stabilizer of a connection

Let `P` be a principal `G`-bundle over a compact manifold `M`, `Θ` a smooth connection form on `P`,
and `Z_Θ` its stabilizer in the gauge group. It acts linearly on the space `H^s(T^*M ⊗ ad P)` of
one-forms of class `H^s`, in which the connections `Θ + a` are modelled. This file defines the
subspace `H^s(T^*M ⊗ ad P)^{Z_Θ}` of fixed vectors
(`TauCeti.AssociatedBundle.sobolevStabilizerInvariants`).

A smooth one-form `η` is fixed if and only if `Φ_u^* η = η` for all `u ∈ Z_Θ`, and if and only if
`Z_Θ ⊆ Z_{Θ + η}`. So the fixed one-forms are the directions in which the stabilizer does not become
smaller.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevStabilizerInvariants`: the one-forms of class `H^s` fixed by the
  stabilizer of `Θ`.

## Main results

* `TauCeti.AssociatedBundle.mem_sobolevStabilizerInvariants_iff_mem_fixedPoints`: these are the
  fixed points of the stabilizer of `Θ` in the group of Sobolev gauge transformations.
* `TauCeti.AssociatedBundle.ofContMDiffSection_mem_sobolevStabilizerInvariants_iff_le`: a smooth
  one-form `η` is fixed if and only if the stabilizer of `Θ` fixes `Θ + η`.
* `flatModuliStabilizerType_mk_eq_mk_iff_mem_sobolevStabilizerInvariants`, in the namespace
  `TauCeti.AssociatedBundle`: for compact `G`, a flat connection `Θ + η` with `Z_{Θ + η} ⊆ Z_Θ` has
  the stabilizer type of the flat connection `Θ` if and only if `Z_Θ` fixes `η`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2 (the action of
  the stabilizer on the local model).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, E) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x))

local notation "I₀" => 𝓘(ℝ, E)

/-- **The one-forms of class `H^s` fixed by the stabilizer of `Θ`** in the gauge group, a subspace
of `H^s(T^*M ⊗ ad P)`. -/
def sobolevStabilizerInvariants (s : ℝ) : Submodule ℝ (B.sobolevSpace s) where
  carrier := {a | ∀ u ∈ gaugeStabilizer Θ, sobolevGaugeTransform hΘ B s u a = a}
  add_mem' {a b} ha hb u hu := by
    have ha := ha u hu
    have hb := hb u hu
    rw [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu] at ha hb ⊢
    rw [ContinuousLinearMap.map_add, ha, hb]
  zero_mem' u hu := by
    rw [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu,
      ContinuousLinearMap.map_zero]
  smul_mem' c a ha u hu := by
    have ha := ha u hu
    rw [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu] at ha ⊢
    rw [ContinuousLinearMap.map_smul, ha]

variable {s : ℝ}

omit [IG.Boundaryless] in
/-- A one-form of class `H^s` is in the subspace if and only if every gauge transformation fixing
`Θ` fixes it. -/
theorem mem_sobolevStabilizerInvariants {a : B.sobolevSpace s} :
    a ∈ sobolevStabilizerInvariants hΘ B s ↔
      ∀ u ∈ gaugeStabilizer Θ, sobolevGaugeTransform hΘ B s u a = a :=
  .rfl

omit [IG.Boundaryless] in
/-- A smooth one-form is fixed by the stabilizer of `Θ` in `H^s` if and only if its pullbacks by the
gauge transformations fixing `Θ` are equal to it. -/
theorem ofContMDiffSection_mem_sobolevStabilizerInvariants_iff {η : adTensorialForms G P I₀ IG 1} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevStabilizerInvariants hΘ B s ↔
      ∀ u ∈ gaugeStabilizer Θ, gaugePullback u η = η := by
  have h (u : gaugeGroup G P I₀ IG) (hu : u ∈ gaugeStabilizer Θ) :
      sobolevGaugeTransform hΘ B s u (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ↔
        gaugePullback u⁻¹ η = η := by
    rw [sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s hu,
      (B.ofContMDiffSection_injective s).eq_iff, adTensorialOneFormsEquivSection.injective.eq_iff]
  rw [mem_sobolevStabilizerInvariants]
  exact ⟨fun H u hu ↦ by simpa using (h _ (inv_mem hu)).1 (H _ (inv_mem hu)),
    fun H u hu ↦ (h u hu).2 (H _ (inv_mem hu))⟩

omit [IG.Boundaryless] in
/-- A smooth one-form `η` is fixed by the stabilizer of `Θ` if and only if this stabilizer is
contained in the stabilizer of the connection form `Θ + η`. -/
theorem ofContMDiffSection_mem_sobolevStabilizerInvariants_iff_le
    {η : adTensorialForms G P I₀ IG 1} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevStabilizerInvariants hΘ B s ↔ gaugeStabilizer Θ ≤ gaugeStabilizer (Θ + η.val) := by
  rw [ofContMDiffSection_mem_sobolevStabilizerInvariants_iff]
  refine forall₂_congr fun u hu ↦ ?_
  rw [mem_gaugeStabilizer_iff, map_add, mem_gaugeStabilizer_iff.1 hu, add_right_inj,
    ← coe_gaugePullback, Subtype.coe_inj]

/-- Let `Θ` and `Θ + η` be flat, and let the stabilizer of `Θ + η` be contained in that of `Θ`, as
for the points of a slice at `Θ`. Then `Θ + η` has the stabilizer type of `Θ` if and only if the
stabilizer of `Θ` fixes `η`. -/
theorem flatModuliStabilizerType_mk_eq_mk_iff_mem_sobolevStabilizerInvariants [CompactSpace G]
    [PreconnectedSpace M] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (y₀ : ManifoldTotalSpace G P)
    {α₀ α : flatConnectionForms G P I₀ IG hβ} {η : adTensorialForms G P I₀ IG 1}
    (hα₀ : α₀.val = Θ) (hα : α.val = Θ + η.val)
    (h : gaugeStabilizer (Θ + η.val) ≤ gaugeStabilizer Θ) :
    flatModuliStabilizerType hβ y₀ (Quotient.mk'' α) =
        flatModuliStabilizerType hβ y₀ (Quotient.mk'' α₀) ↔
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevStabilizerInvariants hΘ B s := by
  rw [← hα, ← hα₀] at h
  rw [flatModuliStabilizerType_mk_eq_mk_iff_of_gaugeStabilizer_le hβ h,
    ofContMDiffSection_mem_sobolevStabilizerInvariants_iff_le, ← hα, ← hα₀]
  exact ⟨fun h' ↦ h'.ge, h.antisymm⟩

variable (hs : finrank ℝ E < 2 * s)

/-- The one-forms of class `H^s` fixed by the stabilizer of `Θ` in the smooth gauge group are the
fixed points of the stabilizer of `Θ` in the group of Sobolev gauge transformations. -/
theorem mem_sobolevStabilizerInvariants_iff_mem_fixedPoints {a : B.sobolevSpace s} :
    a ∈ sobolevStabilizerInvariants hΘ B s ↔ a ∈ MulAction.fixedPoints (MulAction.stabilizer
      (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) (B.sobolevSpace s) := by
  refine ⟨fun h g ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u, hu, hug⟩ :=
      (mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff hΘ A B hs).1 g.property
    exact (sobolevGaugeTransformationGroup_smul_def hΘ A B g.val a).trans
      ((DFunLike.congr_fun hug a).symm.trans
        ((sobolevGaugeHomeomorph_apply hΘ B s u a).trans (h u hu)))
  · let g : sobolevGaugeTransformationGroup hΘ A B hs :=
      ⟨_, sobolevGaugeHomeomorph_mem_sobolevGaugeTransformationGroup hΘ A B hs u⟩
    have hg : g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
        (0 : B.sobolevSpace s) :=
      (mem_stabilizer_sobolevGaugeTransformationGroup_zero_iff hΘ A B hs).2 ⟨u, hu, rfl⟩
    exact (sobolevGaugeHomeomorph_apply hΘ B s u a).symm.trans
      ((sobolevGaugeTransformationGroup_smul_def hΘ A B g a).symm.trans (h ⟨g, hg⟩))

end TauCeti.AssociatedBundle
