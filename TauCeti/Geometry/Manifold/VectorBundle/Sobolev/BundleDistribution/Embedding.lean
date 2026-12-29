/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Zygmund
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# The Sobolev embedding of `H^s` sections into continuous sections

Let `V` be a smooth real vector bundle over a compact manifold `M` without boundary, and let
`H^s(V)` be the Sobolev space of distributional sections of a square chart partition of the
dual-density bundle (`TauCeti.SquareChartPartition.sobolevSpace`). For `dim M < 2 s` every element
`w` of `H^s(V)` is a continuous section
(`TauCeti.SquareChartPartition.continuousSection`): this is the unique continuous section with the
distributional section represented by `w`.

A manifold carries no canonical norm on the fibres of `V`, so the boundedness of the embedding is
stated without one: `(w, x) ↦ w x` is continuous from `H^s(V) × M` to the total space of `V`
(`TauCeti.SquareChartPartition.continuous_totalSpace_continuousSection`). If `w n → w` in `H^s(V)`,
then `w n x → w x` jointly in `n` and `x`, that is, locally uniformly.

The representative is a Hölder section. By the Bernstein embedding
`H^s ⊆ B^s_{2,∞} ⊆ B^(s - n/2)_{∞,∞}`, `n = dim M`, the elements of `H^s(V)` lie in a
Hölder–Zygmund space of positive order, and these consist of the distributional sections of Hölder
sections (`TauCeti.FiniteBundleAtlas.exists_memHolderSection_ofSection_eq`). The resulting linear
map from `H^s(V)` to a Hölder space of sections is bounded by the closed graph theorem, and Hölder
sections depend jointly continuously on the section and the point
(`TauCeti.HolderSection.continuous_totalSpace_toSection`).

## Main definitions

* `TauCeti.SquareChartPartition.continuousSection`: the continuous representative.

## Main results

* `TauCeti.SquareChartPartition.continuous_totalSpace_continuousSection`: joint continuity.
* `TauCeti.SquareChartPartition.continuousSection_ofContMDiffSection`: on smooth sections the
  embedding is the identity.
* `TauCeti.SquareChartPartition.ofSection_continuousSection`,
  `TauCeti.SquareChartPartition.continuousSection_eq_of_ofSection_eq`: the characterization by
  distributional sections.
* `TauCeti.SquareChartPartition.continuousSection_injective`,
  `TauCeti.SquareChartPartition.continuousSection_inclusion`,
  `TauCeti.SquareChartPartition.continuousSection_sobolevSpaceCongr`: the representative determines
  the element of `H^s(V)`, and does not depend on `s` or on the square chart partition.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §§1, 3
  (the embedding `H^s ⊆ C⁰` for `s > n / 2`, on `ℝⁿ` and on compact manifolds).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff NNReal

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {s : ℝ}

/-- For `dim M < 2 s`, the elements of `H^s(V)` are `α`-Hölder sections for some `α > 0`, by the
Bernstein embedding `H^s ⊆ B^s_{2,∞} ⊆ B^(s - n/2)_{∞,∞}`. -/
private theorem exists_toBundleDistribution_eq (A : FiniteBundleAtlas E M F V)
    (hs : finrank ℝ E < 2 * s) :
    ∃ α : ℝ≥0, ∀ w : B.sobolevSpace s, ∃ v : HolderSection A 0 α,
      HolderSection.toBundleDistribution A 0 α v = B.toDistribution s w := by
  obtain ⟨α, hα0, hα⟩ := exists_between (lt_min one_pos (by linarith : 0 < s - finrank ℝ E / 2))
  lift α to ℝ≥0 using hα0.le
  refine ⟨α, fun w ↦ ?_⟩
  let φ : ContDiffBump (0 : E) := default
  have h := (((B.memSobolev_toDistribution s w).memBesov φ).mono_exponent le_top).mono
    (s' := ((0 : ℕ) : ℝ) + α) (by simpa [div_eq_mul_inv] using (hα.trans_le (min_le_right _ _)).le)
    le_rfl
  obtain ⟨v, hv, hvw⟩ := FiniteBundleAtlas.exists_memHolderSection_ofSection_eq (A := A) B φ
    (mod_cast hα0) (mod_cast hα.trans_le (min_le_left _ _)) h
  exact ⟨HolderSection.ofSection v hv, by
    rw [HolderSection.toBundleDistribution_apply, HolderSection.toSection_ofSection, hvw]⟩

/-- The continuous representatives of the elements of `H^s(V)`: the inclusion of `H^s(V)` in a
Hölder space is linear and bounded, by the closed graph theorem. -/
private theorem exists_continuousSection (hs : finrank ℝ E < 2 * s) :
    ∃ r : B.sobolevSpace s →ₗ[ℝ] ∀ x, V x,
      (Continuous fun p : B.sobolevSpace s × M ↦ TotalSpace.mk' F p.2 (r p.1 p.2)) ∧
        ∀ w, BundleDistribution.ofSection 𝓘(ℝ, E) F (r w) = B.toDistribution s w := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  obtain ⟨α, hα⟩ := B.exists_toBundleDistribution_eq A hs
  let J := HolderSection.toBundleDistribution A 0 α
  have hJ : Function.Injective J := HolderSection.toBundleDistribution_injective
  let L : B.sobolevSpace s →ₗ[ℝ] HolderSection A 0 α :=
    (LinearEquiv.ofInjective J hJ).symm.toLinearMap ∘ₗ (B.toDistribution s).codRestrict J.range hα
  have hL (w) : J (L w) = B.toDistribution s w :=
    congrArg Subtype.val ((LinearEquiv.ofInjective J hJ).apply_symm_apply ⟨_, hα w⟩)
  have hc : Continuous L := L.continuous_of_injective_comp_eq
    (continuous_pi (B.continuous_toDistribution_apply s))
    (continuous_pi HolderSection.continuous_toBundleDistribution_apply)
    (DFunLike.coe_injective.comp hJ) fun w ↦ congrArg DFunLike.coe (hL w)
  exact ⟨HolderSection.toSection ∘ₗ L,
    HolderSection.continuous_totalSpace_toSection.comp (hc.prodMap continuous_id),
    fun w ↦ (HolderSection.toBundleDistribution_apply _).symm.trans (hL w)⟩

/-- **The Sobolev embedding `H^s(V) ⊆ C⁰(V)`**, `dim M < 2 s`: the continuous representative of an
element of the Sobolev space of distributional sections, as a linear map to the sections of `V`. It
is characterized by `TauCeti.SquareChartPartition.continuousSection_eq_of_ofSection_eq`. -/
def continuousSection (hs : finrank ℝ E < 2 * s) : B.sobolevSpace s →ₗ[ℝ] ∀ x, V x :=
  (B.exists_continuousSection hs).choose

/-- **The Sobolev embedding is continuous**, in the form that `(w, x) ↦ w x` is continuous from
`H^s(V) × M` to the total space of `V`. In particular each `continuousSection hs w` is a continuous
section, and convergence in `H^s` implies locally uniform convergence. -/
theorem continuous_totalSpace_continuousSection (hs : finrank ℝ E < 2 * s) :
    Continuous fun p : B.sobolevSpace s × M ↦
      TotalSpace.mk' F p.2 (B.continuousSection hs p.1 p.2) :=
  (B.exists_continuousSection hs).choose_spec.1

/-- The continuous representative of `w` has the distributional section represented by `w`. -/
@[simp]
theorem ofSection_continuousSection (hs : finrank ℝ E < 2 * s) (w : B.sobolevSpace s) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F (B.continuousSection hs w) = B.toDistribution s w :=
  (B.exists_continuousSection hs).choose_spec.2 w

/-- The continuous representative of `w ∈ H^s(V)` is the only continuous section with the
distributional section represented by `w`. -/
theorem continuousSection_eq_of_ofSection_eq (hs : finrank ℝ E < 2 * s) {w : B.sobolevSpace s}
    {v : ∀ x, V x} (hv : Continuous fun x ↦ TotalSpace.mk' F x (v x))
    (h : BundleDistribution.ofSection 𝓘(ℝ, E) F v = B.toDistribution s w) :
    B.continuousSection hs w = v :=
  BundleDistribution.ofSection_injective_of_continuous
    ((B.continuous_totalSpace_continuousSection hs).comp (Continuous.prodMk_right w)) hv
    ((B.ofSection_continuousSection hs w).trans h.symm)

/-- An element of `H^s(V)` is determined by its continuous representative. -/
theorem continuousSection_injective (hs : finrank ℝ E < 2 * s) :
    Function.Injective (B.continuousSection hs) := fun w w' h ↦
  B.toDistribution_injective s <| by
    rw [← B.ofSection_continuousSection hs, h, B.ofSection_continuousSection hs]

/-- The continuous representative of the class of a smooth section is the section. -/
@[simp]
theorem continuousSection_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) : B.continuousSection hs (B.ofContMDiffSection s σ) = σ :=
  B.continuousSection_eq_of_ofSection_eq hs σ.contMDiff.continuous
    (B.toDistribution_ofContMDiffSection s σ).symm

/-- The inclusion `H^s(V) ⊆ H^r(V)`, `r ≤ s`, does not change the continuous representative. -/
@[simp]
theorem continuousSection_inclusion {r : ℝ} (hr : finrank ℝ E < 2 * r) (h : r ≤ s)
    (w : B.sobolevSpace s) :
    B.continuousSection hr (B.inclusion h w) =
      B.continuousSection (hr.trans_le (mul_le_mul_of_nonneg_left h zero_le_two)) w :=
  B.continuousSection_eq_of_ofSection_eq hr
    ((B.continuous_totalSpace_continuousSection _).comp (Continuous.prodMk_right w)) <| by
      rw [ofSection_continuousSection, toDistribution_inclusion]

/-- The continuous representative does not depend on the square chart partition. -/
@[simp]
theorem continuousSection_sobolevSpaceCongr {ι : Type*} [Fintype ι]
    (C : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hs : finrank ℝ E < 2 * s) (w : B.sobolevSpace s) :
    C.continuousSection hs (B.sobolevSpaceCongr C s w) = B.continuousSection hs w :=
  C.continuousSection_eq_of_ofSection_eq hs
    ((B.continuous_totalSpace_continuousSection hs).comp (Continuous.prodMk_right w)) <| by
      rw [ofSection_continuousSection, toDistribution_sobolevSpaceCongr_apply]
end TauCeti.SquareChartPartition
