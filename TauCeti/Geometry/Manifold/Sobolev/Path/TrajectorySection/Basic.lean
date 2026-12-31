/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Analysis.ODE.TrajectoryOperator.StationarySection
public import TauCeti.Geometry.Manifold.Sobolev.Path.LpBundle
public import TauCeti.Geometry.Manifold.Sobolev.Path.VectorField
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# The trajectory section on the space of Sobolev paths

Let `x` and `y` be points of a manifold `N` modelled on a finite-dimensional normed space `E`, and
let `X s` be a vector field on `N` depending on the time `s`, equal near `-∞` to a fixed field `X⁻`
vanishing at `x` and near `+∞` to a fixed field `X⁺` vanishing at `y`. For instance, `X` can be a
field independent of time with zeros `x` and `y`, such as minus the gradient of a function with
critical points `x` and `y`. The **trajectory section** of `X` is

`β ↦ β' - X(β)`

on the Banach manifold `P^{1,p}(x, y)` of Sobolev paths (`TauCeti.SobolevPathSpace`). If `X` is
`C¹`, its zeros are the trajectories of `X` from `x` to `y` which belong to `P^{1,p}(x, y)`.
Intrinsically its value at `β` is an `Lᵖ` vector field along `β`, and it is a section of a Banach
bundle (`TauCeti.SobolevPathSpace.trajectorySection`, in the file
`TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection.Bundle`); this file works with the
coordinate expression of the section in each tube. In the chart of a tube `Θ` around a path from
`x` to `y` the path `β` is given by a Sobolev path `ξ ∈ W^{1,p}(ℝ, E)`, with `β s = (Θ (s, ξ s)).2`,
and the section is

`ξ ↦ ξ' - Y(·, ξ) ∈ Lᵖ(ℝ, E)`,

where `Y` is the field `X` read in the tube (`TauCeti.pathTubeField`). This file defines this
coordinate expression, `TauCeti.IsPathTube.trajectorySection`, and proves, for `X` of class `C¹`:

* its zeros in the domain of the chart are the paths `β` with `β' s = X s (β s)` for all `s`;
* if `X` is `C^n`, `n ≥ 1`, then so is the section, as a map on the manifold `P^{1,p}(x, y)`;
* in two tubes `Θ` and `Θ'` the expressions differ by the derivative `∂ᵥτ` in space of the change of
  coordinates `τ` from `Θ` to `Θ'`: if `F β` and `F' β` in `Lᵖ(ℝ, E)` are the values at `β` of the
  section read in `Θ` and in `Θ'`, and `ξ` gives `β` in the chart of `Θ`, then
  `F' β s = ∂ᵥτ (s, ξ s) (F β s)` for almost every `s`. This is the law by which the coordinate
  expressions of an `Lᵖ` vector field along a path change from one tube to another. At a zero of the
  section, its derivatives in the two tubes differ by the same multiplication operator;
* its derivative at `ξ₀` in the chart is the trajectory operator `η ↦ η' - ∂ᵥY(·, ξ₀) η`;
* if `p = 2`, `N` has no boundary, and the linearizations `DX⁻(x)` and `DX⁺(y)` are hyperbolic, that
  is, have no purely imaginary eigenvalue, this derivative is a Fredholm operator from
  `W^{1,2}(ℝ, E)` to `L²(ℝ, E)`, of index `dim Eᵘ(DX⁻(x)) - dim Eᵘ(DX⁺(y))`, with `Eᵘ` the unstable
  subspace.

The path `β` need not be a trajectory for the last two statements. For minus the gradient of a Morse
function the index is the difference of the Morse indices of `x` and `y`.

## Main definitions

* `TauCeti.IsPathTube.trajectorySection`: the trajectory section, read in a tube.

## Main results

* `TauCeti.IsPathTube.trajectorySection_eq_zero_iff`,
  `TauCeti.IsPathTube.trajectorySection_const_eq_zero_iff`: its zeros are the trajectories among
  the Sobolev paths in the domain of the chart.
* `TauCeti.IsPathTube.contMDiffOn_trajectorySection`: its regularity.
* `TauCeti.IsPathTube.trajectorySection_ae_eq_fderiv_apply`: its transformation law.
* `TauCeti.IsPathTube.mvfderiv_trajectorySection_eq_coordChange_comp`: the transformation law of its
  derivative at a zero.
* `TauCeti.IsPathTube.injective_mvfderiv_trajectorySection_iff`,
  `TauCeti.IsPathTube.surjective_mvfderiv_trajectorySection_iff`,
  `TauCeti.IsPathTube.bijective_fderiv_trajectorySection_comp_symm_iff`: hence whether its
  derivative at a zero is injective, surjective or bijective does not depend on the tube.
* `TauCeti.IsPathTube.eventually_trajectorySection_eq_zero_iff_eq`: a zero at which the derivative
  is bijective is isolated.
* `TauCeti.IsPathTube.hasStrictFDerivAt_trajectorySection_comp_symm`,
  `TauCeti.IsPathTube.mvfderiv_trajectorySection_apply`: its derivative, in the chart of the tube
  and on the manifold of Sobolev paths.
* `TauCeti.IsPathTube.isFredholm_fderiv_trajectorySection_comp_symm`,
  `TauCeti.IsPathTube.index_fderiv_trajectorySection_comp_symm`: its derivative is Fredholm, with
  the stated index.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1,
  Section 2.2 and Appendix A.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace TauCeti.WeakDerivStep
open scoped ENNReal Manifold Topology

namespace TauCeti

namespace IsPathTube

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {x y : N} {Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hp : p ≠ (⊤ : ℝ≥0∞)} {X : ℝ → (n : N) → TangentSpace J n}

/-- The **trajectory section** `β ↦ β' - X(β)` of a time-dependent vector field `X` on the space of
Sobolev paths from `x` to `y`, read in the tube `Θ`. Its value at a path `β` with graph in the tube
is the class in `Lᵖ(ℝ, E)` of `s ↦ ξ' s - Y (s, ξ s)`, where `ξ` is the Sobolev path which gives `β`
in the chart of the tube, and `Y` is the field in the tube. As in
`TauCeti.WeakDerivStep.lineTrajectorySection`, the field term is replaced by `0` when
`s ↦ Y (s, ξ s)` is not represented by an element of `W^{1,p}(ℝ, E)`;
`TauCeti.IsPathTube.trajectorySection_apply_ae` gives hypotheses on `X` which exclude this. -/
def trajectorySection (h : IsPathTube J x y Θ) (hp : p ≠ (⊤ : ℝ≥0∞))
    (X : ℝ → (n : N) → TangentSpace J n) (β : SobolevPathSpace J hp x y) :
    Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  lineTrajectorySection hp (pathTubeField J Θ X) (h.sobolevChart hp β)

/-- The trajectory section, read in a tube, is the section `ξ ↦ ξ' - Y (·, ξ)` of the field `Y` in
the tube, applied to the chart of the tube. -/
theorem trajectorySection_def (h : IsPathTube J x y Θ) (β : SobolevPathSpace J hp x y) :
    h.trajectorySection hp X β =
      lineTrajectorySection hp (pathTubeField J Θ X) (h.sobolevChart hp β) :=
  (rfl)

/-- In the chart of the tube, the trajectory section is the section `ξ ↦ ξ' - Y (·, ξ)` of the
field `Y` in the tube. -/
theorem trajectorySection_sobolevChart_symm (h : IsPathTube J x y Θ) {ξ : SobolevPath p E}
    (hξ : ξ ∈ (h.sobolevChart hp).target) :
    h.trajectorySection hp X ((h.sobolevChart hp).symm ξ) =
      lineTrajectorySection hp (pathTubeField J Θ X) ξ := by
  rw [trajectorySection_def, (h.sobolevChart hp).right_inv hξ]

private theorem comp_symm_eventuallyEq (h : IsPathTube J x y Θ) {ξ₀ : SobolevPath p E}
    (hξ₀ : ξ₀ ∈ (h.sobolevChart hp).target) :
    h.trajectorySection hp X ∘ (h.sobolevChart hp).symm =ᶠ[𝓝 ξ₀]
      lineTrajectorySection hp (pathTubeField J Θ X) := by
  filter_upwards [h.isOpen_sobolevChart_target.mem_nhds hξ₀] with ξ hξ
    using h.trajectorySection_sobolevChart_symm hξ

section

variable [IsManifold J 1 N] (h : IsPathTube J x y Θ)
  {Xminus Xplus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
  (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0)
include h hbot htop hx hy

/-- The pointwise formula for the trajectory section in a tube: almost everywhere, its value at `β`
is `ξ' s - Y (s, ξ s)`, for the Sobolev path `ξ` which gives `β` in the tube and the field `Y` in
the tube. -/
theorem trajectorySection_apply_ae
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    h.trajectorySection hp X β =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      weakFDeriv _ (h.sobolevChart hp β) s 1 -
        pathTubeField J Θ X (s, toZeroAtInfty hp (h.sobolevChart hp β) s) := by
  obtain ⟨a, b, hs⟩ := h.exists_forall_isStationaryAtEnds_pathTubeField hbot htop hx hy
  obtain ⟨hs, ha, hb⟩ := hs a le_rfl b le_rfl
  exact lineTrajectorySection_apply_ae hp hs Θ.open_source (h.contDiffOn_pathTubeField hX) ha hb
    (h.mem_sobolevChart_target.1 ((h.sobolevChart hp).map_source hβ))

/-- **The zeros of the trajectory section are the trajectories**: a Sobolev path `β` from `x` to `y`
with graph in the tube is a zero exactly when it is differentiable with velocity `X s (β s)` at
every time `s`. -/
theorem trajectorySection_eq_zero_iff
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    h.trajectorySection hp X β = 0 ↔
      ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s))) := by
  obtain ⟨a, b, hs⟩ := h.exists_forall_isStationaryAtEnds_pathTubeField hbot htop hx hy
  obtain ⟨hs, ha, hb⟩ := hs a le_rfl b le_rfl
  have hξ := (h.sobolevChart hp).map_source hβ
  have hξ' := h.mem_sobolevChart_target.1 hξ
  have hβξ : ⇑β = fun s ↦ (Θ (s, toZeroAtInfty hp (h.sobolevChart hp β) s)).2 :=
    funext fun s ↦ (h.snd_apply_sobolevChart hβ s).symm
  rw [trajectorySection_def, lineTrajectorySection_eq_zero_iff hp hs Θ.open_source
    (h.contDiffOn_pathTubeField hX) ha hb hξ', hβξ]
  exact forall_congr' fun s ↦ (h.hasMFDerivAt_snd_apply_iff (.of_forall hξ')).symm

/-- In the chart of the tube, the trajectory section of a `C^n` field, `n ≥ 1`, is `C^n`. -/
theorem contDiffOn_trajectorySection_comp_symm {n : ℕ∞} (hn : 1 ≤ n)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) :
    ContDiffOn ℝ n (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
      (h.sobolevChart hp).target := by
  obtain ⟨a, b, hs⟩ := h.exists_forall_isStationaryAtEnds_pathTubeField hbot htop hx hy
  obtain ⟨hs, ha, hb⟩ := hs a le_rfl b le_rfl
  exact ((contDiffOn_lineTrajectorySection hp hs Θ.open_source hn (h.contDiffOn_pathTubeField hX)
    ha hb).mono fun ξ hξ ↦ h.mem_sobolevChart_target.1 hξ).congr
      fun ξ hξ ↦ h.trajectorySection_sobolevChart_symm hξ

/-- **The trajectory section is as regular as the field.** If `X` is `C^n`, `n ≥ 1`, then its
trajectory section, read in a tube, is `C^n` on the open set of the Banach manifold of Sobolev paths
where the chart of the tube is defined. -/
theorem contMDiffOn_trajectorySection {n : ℕ∞} (hn : 1 ≤ n)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) :
    ContMDiffOn 𝓘(ℝ, SobolevPath p E) 𝓘(ℝ, Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) n
      (h.trajectorySection hp X) (h.sobolevChart hp).source := by
  obtain ⟨e, he, heq⟩ := h.exists_mem_atlas_toPartialEquiv_eq (hp := hp)
  have hF := (h.contDiffOn_trajectorySection_comp_symm (hp := hp) hbot htop hx hy hn hX).contMDiffOn
  rw [← heq] at hF ⊢
  refine (hF.comp ((contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) he)).of_le
      (by exact_mod_cast le_top)) fun β hβ ↦ e.map_source hβ).congr fun β hβ ↦ ?_
  exact congrArg _ (e.left_inv hβ).symm

/-- **The transformation law of the trajectory section under a change of tube.** Let `β` be a
Sobolev path with graph in the images of two tubes `Θ` and `Θ'`, given by `ξ` in `Θ`, and let `τ` be
the change of coordinates between the tubes. Almost everywhere, the value of the section in `Θ'` is
the image of its value in `Θ` under the derivative of `τ` in the space variable at `(s, ξ s)`. -/
theorem trajectorySection_ae_eq_fderiv_apply (h' : IsPathTube J x y Θ')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hβ' : β ∈ (h'.sobolevChart hp).source) :
    h'.trajectorySection hp X β =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      fderiv ℝ (fun v ↦ pathTubeTransition Θ Θ' (s, v))
        (toZeroAtInfty hp (h.sobolevChart hp β) s) (h.trajectorySection hp X β s) := by
  obtain ⟨a, b, hs, ha, hb⟩ := h.exists_isStationaryAtEnds_pathTubeTransition h'
  have h₁ := h.trajectorySection_apply_ae hbot htop hx hy hX hβ
  have hsrc := PartialEquiv.mem_symm_trans_source _ hβ hβ'
  have hmem := h.mk_toZeroAtInfty_sobolevChart_mem_trans_symm_source h' hβ hβ'
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, h.sobolevChart hp β = ξ := ⟨_, rfl⟩
  rw [hξdef] at h₁ hsrc ⊢
  simp only [hξdef] at hmem
  have hξ' : h'.sobolevChart hp β = lineSuperposition hp (pathTubeTransition Θ Θ') ξ := by
    rw [← h.eqOn_sobolevChart_symm_trans h' hsrc, PartialEquiv.trans_apply, ← hξdef,
      (h.sobolevChart hp).left_inv hβ]
  have hτ := (h.contDiffOn_pathTubeTransition h').of_le (m := 1) (by simp)
  filter_upwards [h₁, h'.trajectorySection_apply_ae hbot htop hx hy hX hβ',
    weakFDeriv_lineSuperposition_ae hp hs (Θ.trans Θ'.symm).open_source hτ ha hb hmem]
    with s h₁ h₂ h₃
  have hd := (hτ.differentiableOn one_ne_zero).differentiableAt
    ((Θ.trans Θ'.symm).open_source.mem_nhds (hmem s))
  -- Both terms of the section in `Θ'` are values of the derivative of `τ`, at the vectors
  -- `(1, ξ' s)` and `(1, Y (s, ξ s))`.
  rw [h₁, h₂, hξ', h₃, toZeroAtInfty_lineSuperposition_apply hp hs
    (Θ.trans Θ'.symm).open_source hτ ha hb hmem, h.pathTubeField_transition h' (hmem s),
    fderiv_slice_right hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_sub]
  simp

/-- **The transformation law of the derivative of the trajectory section at a zero.** Let `β` be a
zero of the trajectory section with graph in the images of two tubes `Θ` and `Θ'`. The derivative at
`β` of the section read in `Θ'` is the derivative of the section read in `Θ`, followed by the
transition map from `Θ` to `Θ'` of the bundle `TauCeti.SobolevPathSpace.lpBundleCore` of `Lᵖ` vector
fields along paths. In particular, whether the derivative is injective or surjective does not depend
on the tube (`TauCeti.IsPathTube.injective_mvfderiv_trajectorySection_iff`,
`TauCeti.IsPathTube.surjective_mvfderiv_trajectorySection_iff`). -/
theorem mvfderiv_trajectorySection_eq_coordChange_comp (h' : IsPathTube J x y Θ')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hβ' : β ∈ (h'.sobolevChart hp).source) (hzero : h.trajectorySection hp X β = 0) :
    mvfderiv 𝓘(ℝ, SobolevPath p E) (h'.trajectorySection hp X) β =
      ((SobolevPathSpace.lpBundleCore J hp x y).coordChange ⟨Θ, h⟩ ⟨Θ', h'⟩ β).comp
        (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.trajectorySection hp X) β) := by
  have hs := h.isOpen_sobolevChart_source.mem_nhds hβ
  have hs' := h'.isOpen_sobolevChart_source.mem_nhds hβ'
  refine mvfderiv_eq_comp_of_eventuallyEq_clm_apply ?_
    (((SobolevPathSpace.lpBundleCore J hp x y).continuousOn_coordChange ⟨Θ, h⟩
      ⟨Θ', h'⟩).continuousAt (by
        simpa only [SobolevPathSpace.lpBundleCore_baseSet] using inter_mem hs hs'))
    (((h.contMDiffOn_trajectorySection hbot htop hx hy le_rfl hX).contMDiffAt hs).mdifferentiableAt
      one_ne_zero) hzero
  filter_upwards [hs, hs'] with γ hγ hγ'
  refine Lp.ext ?_
  filter_upwards [SobolevPathSpace.coeFn_lpBundleCore_coordChange ⟨Θ, h⟩ ⟨Θ', h'⟩ hγ hγ'
      (h.trajectorySection hp X γ),
    h.trajectorySection_ae_eq_fderiv_apply hbot htop hx hy h' hX hγ hγ'] with s h₁ h₂
  have hmem := h.mk_snd_symm_mem_trans_symm_source (h.mem_sobolevChart_source.1 hγ s)
    (h'.mem_sobolevChart_source.1 hγ' s)
  rw [h₁, h₂, h.toZeroAtInfty_sobolevChart_apply hγ, fderiv_slice_right
    (((h.contDiffOn_pathTubeTransition h').differentiableOn (by simp)).differentiableAt
      ((Θ.trans Θ'.symm).open_source.mem_nhds hmem))]
  simp

/-- **Injectivity of the derivative at a zero does not depend on the tube.** At a zero of the
trajectory section with graph in the images of two tubes, the derivative of the section read in one
tube is injective exactly when that read in the other is. -/
theorem injective_mvfderiv_trajectorySection_iff (h' : IsPathTube J x y Θ')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hβ' : β ∈ (h'.sobolevChart hp).source) (hzero : h.trajectorySection hp X β = 0) :
    Injective (mvfderiv 𝓘(ℝ, SobolevPath p E) (h'.trajectorySection hp X) β) ↔
      Injective (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.trajectorySection hp X) β) := by
  rw [h.mvfderiv_trajectorySection_eq_coordChange_comp hbot htop hx hy h' hX hβ hβ' hzero,
    ContinuousLinearMap.coe_comp]
  have hbij := (SobolevPathSpace.lpBundleCore J hp x y).coordChange_bijective (i := ⟨Θ, h⟩)
    (j := ⟨Θ', h'⟩) (by rwa [SobolevPathSpace.lpBundleCore_baseSet])
    (by rwa [SobolevPathSpace.lpBundleCore_baseSet])
  exact hbij.injective.of_comp_iff _

/-- **Surjectivity of the derivative at a zero does not depend on the tube.** At a zero of the
trajectory section with graph in the images of two tubes, the derivative of the section read in one
tube is surjective exactly when that read in the other is. -/
theorem surjective_mvfderiv_trajectorySection_iff (h' : IsPathTube J x y Θ')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hβ' : β ∈ (h'.sobolevChart hp).source) (hzero : h.trajectorySection hp X β = 0) :
    Surjective (mvfderiv 𝓘(ℝ, SobolevPath p E) (h'.trajectorySection hp X) β) ↔
      Surjective (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.trajectorySection hp X) β) := by
  rw [h.mvfderiv_trajectorySection_eq_coordChange_comp hbot htop hx hy h' hX hβ hβ' hzero,
    ContinuousLinearMap.coe_comp]
  have hbij := (SobolevPathSpace.lpBundleCore J hp x y).coordChange_bijective (i := ⟨Θ, h⟩)
    (j := ⟨Θ', h'⟩) (by rwa [SobolevPathSpace.lpBundleCore_baseSet])
    (by rwa [SobolevPathSpace.lpBundleCore_baseSet])
  exact Surjective.of_comp_iff' hbij _

/-- **Bijectivity of the derivative at a zero does not depend on the tube.** At a zero of the
trajectory section with graph in the images of two tubes, the derivative of the section read in the
chart of one tube is bijective exactly when that read in the chart of the other is. -/
theorem bijective_fderiv_trajectorySection_comp_symm_iff (h' : IsPathTube J x y Θ')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hβ' : β ∈ (h'.sobolevChart hp).source) (hzero : h.trajectorySection hp X β = 0) :
    Bijective (fderiv ℝ (h'.trajectorySection hp X ∘ (h'.sobolevChart hp).symm)
        (h'.sobolevChart hp β)) ↔
      Bijective (fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
        (h.sobolevChart hp β)) := by
  rw [← h'.bijective_mvfderiv_iff hβ', ← h.bijective_mvfderiv_iff hβ, Bijective, Bijective,
    h.injective_mvfderiv_trajectorySection_iff hbot htop hx hy h' hX hβ hβ' hzero,
    h.surjective_mvfderiv_trajectorySection_iff hbot htop hx hy h' hX hβ hβ' hzero]

/-- **A regular zero of the trajectory section is isolated.** If the derivative at a zero `β` of the
trajectory section, read in the chart of a tube, is bijective, then near `β`, in the topology of the
space of Sobolev paths, `β` is the only zero of the section. -/
theorem eventually_trajectorySection_eq_zero_iff_eq
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hzero : h.trajectorySection hp X β = 0)
    (hbij : Bijective (fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
      (h.sobolevChart hp β))) :
    ∀ᶠ γ in 𝓝 β, h.trajectorySection hp X γ = 0 ↔ γ = β := by
  have hC := (h.contDiffOn_trajectorySection_comp_symm (hp := hp) hbot htop hx hy le_rfl
    hX).contDiffAt
    (h.isOpen_sobolevChart_target.mem_nhds ((h.sobolevChart hp).map_source hβ))
  -- By the inverse function theorem the section is injective near `β` in the chart.
  obtain ⟨t, ht, hinj⟩ := hC.exists_mem_nhds_injOn one_ne_zero
    (ContinuousLinearMap.isInvertible_iff_bijective.2 hbij)
  have hsrc := h.isOpen_sobolevChart_source.mem_nhds hβ
  have hcont := ((h.contMDiffOn_sobolevChart (hp := hp)).contMDiffAt hsrc).continuousAt
  filter_upwards [hsrc, hcont.preimage_mem_nhds ht] with γ hγ hγ'
  refine ⟨fun hγ₀ ↦ (h.sobolevChart hp).injOn hγ hβ (hinj hγ' (mem_of_mem_nhds ht) ?_),
    fun hγβ ↦ hγβ ▸ hzero⟩
  rw [comp_apply, comp_apply, (h.sobolevChart hp).left_inv hγ, (h.sobolevChart hp).left_inv hβ,
    hγ₀, hzero]

/-- **The derivative of the trajectory section.** In the chart of the tube, the trajectory section
of a `C¹` field is strictly differentiable at every Sobolev path `ξ₀` in the image of the chart,
with derivative the trajectory operator `η ↦ η' + A η`, for the coefficient
`A s = -∂ᵥY (s, ξ₀ s)` given by the field `Y` in the tube. -/
theorem hasStrictFDerivAt_trajectorySection_comp_symm
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {ξ₀ : SobolevPath p E} (hξ₀ : ξ₀ ∈ (h.sobolevChart hp).target)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      -fderiv ℝ (fun v ↦ pathTubeField J Θ X (s, v)) (toZeroAtInfty hp ξ₀ s)) :
    HasStrictFDerivAt (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
      (trajectoryOperator AL) ξ₀ := by
  obtain ⟨a, b, hs⟩ := h.exists_forall_isStationaryAtEnds_pathTubeField hbot htop hx hy
  obtain ⟨hs, ha, hb⟩ := hs a le_rfl b le_rfl
  have hd := hasStrictFDerivAt_lineTrajectorySection hp hs Θ.open_source
    (h.contDiffOn_pathTubeField hX) ha hb (h.mem_sobolevChart_target.1 hξ₀) hAL
  exact hd.congr_of_eventuallyEq (h.comp_symm_eventuallyEq hξ₀).symm

/-- **The derivative of the trajectory section on the manifold of Sobolev paths.** Let `β` be a
Sobolev path with graph in the image of the tube. The derivative at `β` of the trajectory section of
a `C¹` field, read in the tube, sends a tangent vector `v` of the path space to `η' + A η`, where
`η ∈ W^{1,p}(ℝ, E)` consists of the coordinates of `v` in the tube, and `A s = -∂ᵥY (s, ξ s)`, for
the field `Y` in the tube and the path `ξ` which gives `β` in it. -/
theorem mvfderiv_trajectorySection_apply
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      -fderiv ℝ (fun v ↦ pathTubeField J Θ X (s, v)) (Θ.symm (s, β s)).2)
    (v : TangentSpace 𝓘(ℝ, SobolevPath p E) β) :
    mvfderiv 𝓘(ℝ, SobolevPath p E) (h.trajectorySection hp X) β v =
      trajectoryOperator AL (mvfderiv 𝓘(ℝ, SobolevPath p E) (h.sobolevChart hp) β v) := by
  have hd := (h.hasStrictFDerivAt_trajectorySection_comp_symm hbot htop hx hy hX
    ((h.sobolevChart hp).map_source hβ) (AL := AL) (by
      simpa only [h.toZeroAtInfty_sobolevChart_apply hβ] using hAL)).hasFDerivAt
  obtain ⟨e, he, heq⟩ := h.exists_mem_atlas_toPartialEquiv_eq (hp := hp)
  have hβe : β ∈ e.source := by rwa [heq]
  have : IsManifold 𝓘(ℝ, SobolevPath p E) 1 (SobolevPathSpace J hp x y) :=
    .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  rw [mvfderiv_apply_eq_fderiv_comp_symm (IsManifold.subset_maximalAtlas he) hβe]
  rw [← heq] at hd ⊢
  rw [OpenPartialHomeomorph.coe_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm] at hd
  rw [OpenPartialHomeomorph.coe_toPartialEquiv, hd.fderiv,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]

end

/-- **The zeros of the trajectory section of an autonomous field are its integral curves**: for a
`C¹` vector field `V` vanishing at `x` and `y`, a Sobolev path from `x` to `y` with graph in the
tube is a zero of the section exactly when it is an integral curve of `V`. -/
theorem trajectorySection_const_eq_zero_iff [IsManifold J 1 N] (h : IsPathTube J x y Θ)
    {V : (n : N) → TangentSpace J n}
    (hV : ContMDiff J J.tangent 1 fun n ↦ (⟨n, V n⟩ : TangentBundle J N)) (hx : V x = 0)
    (hy : V y = 0) {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    h.trajectorySection hp (fun _ ↦ V) β = 0 ↔ IsMIntegralCurve β V :=
  h.trajectorySection_eq_zero_iff (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) hx hy
    (hV.comp contMDiff_snd) hβ

end IsPathTube

/-! ### Hyperbolic ends -/

namespace IsPathTube

section Fredholm

variable {E H N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J 1 N] {x y : N}
  {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} {hp : (2 : ℝ≥0∞) ≠ ⊤}
  {X : ℝ → (n : N) → TangentSpace J n} (h : IsPathTube J x y Θ)
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
    fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
  {Xminus Xplus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
  (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0)
include h hX hbot htop hx hy

/-- Times `a` and `b` past which the field in the tube is stationary, and at which its derivative at
the origin is conjugate to the linearization of the field on the manifold. -/
theorem exists_isStationaryAtEnds_and_conj :
    ∃ a b : ℝ, IsStationaryAtEnds a b Θ.source (pathTubeField J Θ X) ∧
      pathTubeField J Θ X (a, 0) = 0 ∧ pathTubeField J Θ X (b, 0) = 0 ∧
      (∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) ∘L fderiv ℝ (fun w ↦ pathTubeField J Θ X (a, w)) 0 =
        (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap ∘L (e : E →L[ℝ] E)) ∧
      ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) ∘L fderiv ℝ (fun w ↦ pathTubeField J Θ X (b, w)) 0 =
        (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap ∘L (e : E →L[ℝ] E) := by
  obtain ⟨a₀, b₀, hs⟩ := h.exists_forall_isStationaryAtEnds_pathTubeField hbot htop hx hy
  obtain ⟨a, ha, e₁, he₁⟩ := ((eventually_le_atBot a₀).and
    (h.eventually_atBot_exists_vectorFieldChartDerivative_apply_eq hX hbot hx)).exists
  obtain ⟨b, hb, e₂, he₂⟩ := ((eventually_ge_atTop b₀).and
    (h.eventually_atTop_exists_vectorFieldChartDerivative_apply_eq hX htop hy)).exists
  obtain ⟨hs, h₁, h₂⟩ := hs a ha b hb
  exact ⟨a, b, hs, h₁, h₂, ⟨e₁, ContinuousLinearMap.ext fun v ↦ (he₁ v).symm⟩,
    e₂, ContinuousLinearMap.ext fun v ↦ (he₂ v).symm⟩

variable (hminus : (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.HasLyapunovForm)
  (hplus : (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.HasLyapunovForm)
include hminus hplus

/-- **The linearized trajectory section is Fredholm when the ends are hyperbolic.** Let `X` be a
`C¹` time-dependent vector field on a finite-dimensional manifold without boundary, equal near `-∞`
to a field `X⁻` vanishing at `x` and near `+∞` to a field `X⁺` vanishing at `y`. Suppose that the
linearizations of `X⁻` at `x` and of `X⁺` at `y` have Lyapunov forms, that is, are hyperbolic, with
no purely imaginary eigenvalue
(`ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`).
This does not depend on the inner product of `E`. Then at every Sobolev path
from `x` to `y` in the tube, the derivative of the trajectory section in the chart of the tube is a
Fredholm operator from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)`. -/
theorem isFredholm_fderiv_trajectorySection_comp_symm {ξ₀ : SobolevPath 2 E}
    (hξ₀ : ξ₀ ∈ (h.sobolevChart hp).target) :
    (fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm) ξ₀).IsFredholm := by
  obtain ⟨a, b, hs, ha, hb, ⟨e₁, he₁⟩, e₂, he₂⟩ :=
    h.exists_isStationaryAtEnds_and_conj hX hbot htop hx hy
  rw [(h.comp_symm_eventuallyEq hξ₀).fderiv_eq]
  exact isFredholm_fderiv_lineTrajectorySection hp hs Θ.open_source (h.contDiffOn_pathTubeField hX)
    ha hb (hminus.of_comp_eq e₁ he₁) (hplus.of_comp_eq e₂ he₂)
      (h.mem_sobolevChart_target.1 hξ₀)

/-- **The index of the linearized trajectory section** at a Sobolev path from `x` to `y` in the tube
is `dim Eᵘ(DX⁻(x)) - dim Eᵘ(DX⁺(y))`, the difference of the dimensions of the unstable subspaces of
the linearizations of the limit fields at the two ends, which are assumed hyperbolic as in
`TauCeti.IsPathTube.isFredholm_fderiv_trajectorySection_comp_symm`. In particular the index depends
neither on the path nor on the tube. -/
theorem index_fderiv_trajectorySection_comp_symm {ξ₀ : SobolevPath 2 E}
    (hξ₀ : ξ₀ ∈ (h.sobolevChart hp).target) :
    (fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm) ξ₀).index =
      (Module.finrank ℝ
        (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.unstableSubspace : ℤ) -
        Module.finrank ℝ
          (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.unstableSubspace := by
  obtain ⟨a, b, hs, ha, hb, ⟨e₁, he₁⟩, e₂, he₂⟩ :=
    h.exists_isStationaryAtEnds_and_conj hX hbot htop hx hy
  rw [(h.comp_symm_eventuallyEq hξ₀).fderiv_eq,
    index_fderiv_lineTrajectorySection hp hs Θ.open_source (h.contDiffOn_pathTubeField hX) ha hb
      (hminus.of_comp_eq e₁ he₁) (hplus.of_comp_eq e₂ he₂)
      (h.mem_sobolevChart_target.1 hξ₀),
    ← ContinuousLinearMap.map_unstableSubspace_of_comp_eq e₁ he₁,
    ← ContinuousLinearMap.map_unstableSubspace_of_comp_eq e₂ he₂,
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

end Fredholm

end IsPathTube

end TauCeti
