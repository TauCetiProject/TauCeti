/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent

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

The representative is a Hölder section: it is the section of the bounded embedding of
`H^s(V) = H^{s,2}(V)` into a Hölder space of sections
(`TauCeti.SquareChartPartition.besselPotentialToHolderSection`,
`TauCeti.SquareChartPartition.toSection_besselPotentialToHolderSection_two`), and Hölder sections
depend jointly continuously on the section and the point
(`TauCeti.HolderSection.continuous_totalSpace_toSection`).

## Main definitions

* `TauCeti.SquareChartPartition.continuousSection`: the continuous representative.
* `TauCeti.SquareChartPartition.evalL`: evaluation at a point, as a continuous linear map.
* `TauCeti.SquareChartPartition.projKerEvalL`: for functions, the continuous projection
  `w ↦ w - w x₀` onto the functions which vanish at `x₀`.

## Main results

* `TauCeti.SquareChartPartition.continuous_totalSpace_continuousSection`: joint continuity.
  In particular the value at each point is continuous on `H^s(V)`
  (`TauCeti.SquareChartPartition.continuous_continuousSection_apply`). For functions, see
  `TauCeti.SquareChartPartition.continuous_continuousSection_trivial`.
* `TauCeti.SquareChartPartition.continuousSection_ofContMDiffSection`: on smooth sections the
  embedding is the identity.
* `TauCeti.SquareChartPartition.ofSection_continuousSection`,
  `TauCeti.SquareChartPartition.continuousSection_eq_of_ofSection_eq`: the characterization by
  distributional sections.
* `TauCeti.SquareChartPartition.toSection_besselPotentialToHolderSection_two`: it is the section of
  the Hölder embedding of `H^{s,2}(V)`.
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
open scoped Manifold ContDiff ENNReal NNReal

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

/-- The continuous representatives of the elements of `H^s(V)`: the sections of the Hölder embedding
of `H^s(V) = H^{s,2}(V)` into `C^{0,α}(V)`, for a small `α > 0`. -/
private theorem exists_continuousSection (hs : finrank ℝ E < 2 * s) :
    ∃ r : B.sobolevSpace s →ₗ[ℝ] ∀ x, V x,
      (Continuous fun p : B.sobolevSpace s × M ↦ TotalSpace.mk' F p.2 (r p.1 p.2)) ∧
        ∀ w, BundleDistribution.ofSection 𝓘(ℝ, E) F (r w) = B.toDistribution s w := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  obtain ⟨α, hα0, hα⟩ := exists_between (lt_min one_pos (by linarith : 0 < s - finrank ℝ E / 2))
  lift α to ℝ≥0 using hα0.le
  let L : B.sobolevSpace s →L[ℝ] HolderSection A 0 α :=
    B.besselPotentialToHolderSection A 0 (mod_cast hα0) (mod_cast hα.trans_le (min_le_left _ _))
      (by simpa using (hα.trans_le (min_le_right _ _)).le) ∘L
        (B.besselPotentialSpaceTwoEquivSobolevSpace s).symm.toContinuousLinearMap
  exact ⟨HolderSection.toSection ∘ₗ L.toLinearMap,
    HolderSection.continuous_totalSpace_toSection.comp (L.continuous.prodMap continuous_id),
    fun w ↦ by simp [L]⟩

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

/-- The value at a fixed point of the continuous representative is continuous on `H^s(V)`. -/
theorem continuous_continuousSection_apply (hs : finrank ℝ E < 2 * s) (x : M) :
    Continuous fun w : B.sobolevSpace s ↦ B.continuousSection hs w x :=
  (FiberBundle.totalSpaceMk_isInducing F V x).continuous_iff.2
    ((B.continuous_totalSpace_continuousSection hs).comp (Continuous.prodMk_left x))

/-- **Evaluation at a point** of the elements of `H^s(V)`, `dim M < 2 s`, as a continuous linear
map to the fibre. -/
def evalL (hs : finrank ℝ E < 2 * s) (x : M) : B.sobolevSpace s →L[ℝ] V x where
  toLinearMap := LinearMap.proj x ∘ₗ B.continuousSection hs
  cont := B.continuous_continuousSection_apply hs x

/-- Evaluation at `x` is the value at `x` of the continuous representative. -/
@[simp]
theorem evalL_apply (hs : finrank ℝ E < 2 * s) (x : M) (w : B.sobolevSpace s) :
    B.evalL hs x w = B.continuousSection hs w x :=
  (rfl)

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

/-- The section of the Hölder embedding of `u ∈ H^{s,2}(V)` is the continuous representative of `u`
as an element of `H^s(V)`. -/
theorem toSection_besselPotentialToHolderSection_two (A : FiniteBundleAtlas E M F V) {k : ℕ}
    {α : ℝ≥0} {hα0 : 0 < α} {hα1 : α < 1} {h : k + α ≤ s - finrank ℝ E / (2 : ℝ≥0∞).toReal}
    (hs : finrank ℝ E < 2 * s) (u : B.besselPotentialSpace s 2) :
    HolderSection.toSection (B.besselPotentialToHolderSection A k hα0 hα1 h u) =
      B.continuousSection hs (B.besselPotentialSpaceTwoEquivSobolevSpace s u) :=
  (B.continuousSection_eq_of_ofSection_eq hs (HolderSection.continuous_toSection _)
    (by simp)).symm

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

/-- For functions, that is, sections of a trivial bundle, `(w, x) ↦ w x` is continuous from
`H^s × M` to the fibre. -/
theorem continuous_continuousSection_trivial
    (C : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x : M ↦ Trivial M F x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hs : finrank ℝ E < 2 * s) :
    Continuous fun p : C.sobolevSpace s × M ↦ (C.continuousSection hs p.1 p.2 : F) :=
  (Trivial.homeomorphProd M F).continuous.snd.comp (C.continuous_totalSpace_continuousSection hs)

/-- **Normalization at a base point**: for functions, that is, sections of a trivial bundle, the
continuous linear projection `w ↦ w - w x₀` of `H^s`, `dim M < 2 s`, onto the closed subspace of the
functions which vanish at `x₀`. -/
def projKerEvalL
    (C : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x : M ↦ Trivial M F x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hs : finrank ℝ E < 2 * s) (x₀ : M) : C.sobolevSpace s →L[ℝ] (C.evalL hs x₀).ker :=
  (C.evalL hs x₀).projKerOfRightInverse
    (C.ofContMDiffSection s ∘ₗ ContMDiffSection.trivialConst 𝓘(ℝ, E) M ∞).toContinuousLinearMap
    fun t ↦ by simp

/-- The normalization of `w` at the base point `x₀` is `w` minus the constant section with value
`w x₀`, in `H^s`. -/
theorem coe_projKerEvalL_apply
    (C : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x : M ↦ Trivial M F x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hs : finrank ℝ E < 2 * s) (x₀ : M) (w : C.sobolevSpace s) :
    (C.projKerEvalL hs x₀ w : C.sobolevSpace s) =
      w - C.ofContMDiffSection s
        (ContMDiffSection.trivialConst 𝓘(ℝ, E) M ∞ (C.continuousSection hs w x₀)) :=
  ContinuousLinearMap.coe_projKerOfRightInverse_apply _ _ _ w

/-- The normalization at `x₀` is the identity on the functions which vanish at `x₀`. -/
@[simp]
theorem projKerEvalL_apply_idem
    (C : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x : M ↦ Trivial M F x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hs : finrank ℝ E < 2 * s) (x₀ : M) (w : (C.evalL hs x₀).ker) :
    C.projKerEvalL hs x₀ w = w :=
  ContinuousLinearMap.projKerOfRightInverse_apply_idem _ _ _ w

/-- The values of the normalization of `w` at the base point `x₀` are `w x - w x₀`. -/
@[simp]
theorem continuousSection_projKerEvalL_apply
    (C : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x : M ↦ Trivial M F x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hs : finrank ℝ E < 2 * s) (x₀ : M) (w : C.sobolevSpace s) (x : M) :
    (C.continuousSection hs (C.projKerEvalL hs x₀ w : C.sobolevSpace s) x : F) =
      C.continuousSection hs w x - C.continuousSection hs w x₀ := by
  simp [projKerEvalL]

end TauCeti.SquareChartPartition
