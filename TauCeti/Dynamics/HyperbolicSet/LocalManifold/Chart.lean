/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.LocallyCompact
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Norm
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Linearized extended charts and uniform estimates over a compact set

Given a boundaryless `C¹` manifold `M`, a base chart centre `p : M` and a point `x` in the source
of `extChartAt I p`, the linearized chart `TauCeti.tangentChart I p x : TangentSpace I x → M` maps
`0` to `x` and has derivative the identity at `0`. Its local inverse
`TauCeti.tangentChartInv I p x : M → TangentSpace I x` reads points near `x` in `T_x M`.

For a `C¹` diffeomorphism `f` preserving a compact set `Λ`, covering `Λ` by finitely many
precompact open subsets of chart sources yields a finite-range family of chart centres `p : Λ → M`
with uniform `C¹` derivative bounds for `f` and `f.symm` and a uniform bi-Lipschitz comparison
against the truncated Riemannian distance `min 1 (Manifold.riemannianEDist I · ·)`, transferable
to any continuous Riemannian metric on `TM`.

## Main definitions

* `TauCeti.tangentChart`: the linearized extended chart `TangentSpace I x → M`.
* `TauCeti.tangentChartInv`: its local inverse `M → TangentSpace I x`.

## Main results

* `TauCeti.tangentChartInv_tangentChart`, `TauCeti.tangentChart_tangentChartInv`: inverse laws.
* `TauCeti.contMDiffOn_tangentChart`, `TauCeti.contMDiffAt_tangentChart`,
  `TauCeti.mfderiv_tangentChart_zero`, `TauCeti.mfderiv_tangentChart_injective`: regularity and
  derivative of `tangentChart`.
* `TauCeti.contDiffAt_tangentChartInv_comp_comp_tangentChart`,
  `TauCeti.fderiv_tangentChartInv_comp_comp_tangentChart_zero`: regularity and derivative at `0`
  of a `C¹` map read in linearized charts.
* `TauCeti.exists_tangentChart_uniform_bounds`: uniform finite chart cover with `C¹` derivative
  bounds for `f` and `f.symm` and bi-Lipschitz comparison with the truncated Riemannian distance.
* `TauCeti.exists_tangentChart_uniform_bounds_for_metric`: transfers the uniform bounds and
  bi-Lipschitz estimate to any other continuous Riemannian metric on the tangent bundle.
-/

public section

noncomputable section

open Bundle Filter Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The linearized extended chart `T_x M → M` centred at `x`, induced by the extended chart at `p`:
`v ↦ (extChartAt I p).symm (extChartAt I p x + A v)`, where `A` is the tangent-bundle
trivialization at `p` evaluated at `x`. -/
def tangentChart (p x : M) (v : TangentSpace I x) : M :=
  (extChartAt I p).symm
    (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)

/-- The local inverse `M → T_x M` of `TauCeti.tangentChart I p x`. -/
def tangentChartInv (p x y : M) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I) p).symmL ℝ x (extChartAt I p y - extChartAt I p x)

variable {I}

theorem tangentChart_def (p x : M) (v : TangentSpace I x) :
    tangentChart I p x v = (extChartAt I p).symm
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) :=
  (rfl)

theorem tangentChartInv_def (p x y : M) :
    tangentChartInv I p x y =
      (trivializationAt E (TangentSpace I) p).symmL ℝ x (extChartAt I p y - extChartAt I p x) :=
  (rfl)

/-- In linearized charts, a map `g` reads as the affine conjugate of its coordinate
representation `extChartAt I q ∘ g ∘ (extChartAt I p).symm`. -/
theorem tangentChartInv_comp_comp_tangentChart_eq (p q : M) (g : M → M) (x : M) :
    tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x =
      fun v ↦ (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
        ((extChartAt I q ∘ g ∘ (extChartAt I p).symm)
            (extChartAt I p x +
              (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) -
          extChartAt I q (g x)) :=
  (rfl)

@[simp]
theorem tangentChart_zero {p x : M} (hx : x ∈ (chartAt H p).source) :
    tangentChart I p x 0 = x := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  simp only [tangentChart_def, map_zero, add_zero, (extChartAt I p).left_inv hx']

@[simp]
theorem tangentChartInv_self (p x : M) : tangentChartInv I p x x = 0 := by
  simp only [tangentChartInv_def, sub_self, map_zero]

theorem tangentChartInv_tangentChart {p x : M} {v : TangentSpace I x}
    (hx : x ∈ (extChartAt I p).source)
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    tangentChartInv I p x (tangentChart I p x v) = v := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [tangentChartInv_def, tangentChart_def, (extChartAt I p).right_inv hv, add_sub_cancel_left]
  exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hx' v

theorem tangentChart_tangentChartInv {p x y : M}
    (hx : x ∈ (extChartAt I p).source) (hy : y ∈ (extChartAt I p).source) :
    tangentChart I p x (tangentChartInv I p x y) = y := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [tangentChart_def, tangentChartInv_def,
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL hx', add_sub_cancel,
    (extChartAt I p).left_inv hy]

section Regularity

variable [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]

omit [I.Boundaryless] in
theorem contMDiffOn_tangentChart {p x : M} {s : Set (TangentSpace I x)}
    (hs : ∀ v ∈ s,
      extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
        (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I x) I 1 (tangentChart I p x) s := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have haff : ContMDiff 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) 1 (fun v ↦ extChartAt I p x + A v) :=
    contMDiff_iff_contDiff.2 (contDiff_const.add A.contDiff)
  exact (contMDiffOn_extChartAt_symm p).comp haff.contMDiffOn hs

theorem contMDiffAt_tangentChart {p x : M} {v : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I x) I 1 (tangentChart I p x) v := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have hopen : IsOpen ((fun w ↦ extChartAt I p x + A w) ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage (continuous_const.add A.continuous)
  exact (contMDiffOn_tangentChart (fun _ hw ↦ hw)).contMDiffAt (hopen.mem_nhds hv)

theorem hasMFDerivAt_tangentChart {p x : M} {v : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (tangentChart I p x) v
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm
          (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)
        ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x) := by
  let A := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have haff : HasFDerivAt (fun w : TangentSpace I x ↦ extChartAt I p x + A w) A v :=
    A.hasFDerivAt.const_add (extChartAt I p x)
  have hnhds : (extChartAt I p).target ∈ 𝓝 (extChartAt I p x + A v) :=
    (isOpen_extChartAt_target p).mem_nhds hv
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x + A v) :=
    ((contMDiffOn_extChartAt_symm p).contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  exact hsymm.hasMFDerivAt.comp v (hasMFDerivAt_iff_hasFDerivAt.2 haff)

@[simp]
theorem mfderiv_tangentChart_zero {p x : M} (hx : x ∈ (chartAt H p).source) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (tangentChart I p x) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hx' : x ∈ (extChartAt I p).source := by rwa [extChartAt_source I]
  have hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0 ∈
      (extChartAt I p).target := by
    simpa only [map_zero, add_zero] using (extChartAt I p).map_source hx'
  rw [(hasMFDerivAt_tangentChart hv).mfderiv, map_zero, add_zero, ← mfderivWithin_univ,
    ← I.range_eq_univ, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx'

theorem mfderiv_tangentChart_injective {p x : M} {v : TangentSpace I x}
    (hx : x ∈ (extChartAt I p).source)
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      (extChartAt I p).target) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I x) I (tangentChart I p x) v) := by
  rw [(hasMFDerivAt_tangentChart hv).mfderiv,
    TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (extChartAt_source I p ▸ hx)] at hv
  exact (isInvertible_mfderiv_extChartAt_symm hv).injective.comp
    (isInvertible_mfderiv_extChartAt hx).injective

/-- Regularity of a `C¹` map read in linearized charts at `0`. -/
theorem contDiffAt_tangentChartInv_comp_comp_tangentChart {p q x : M} {g : M → M}
    (hg : ContMDiffAt I I 1 g x) (hx : x ∈ (extChartAt I p).source)
    (hgx : g x ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 1 (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) 0 := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
  have hcoord : ContDiffAt ℝ 1 (extChartAt I q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x) :=
    ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm
      (by rwa [(extChartAt I p).left_inv hx])
      (by rw [(isOpen_extChartAt_target p).interior_eq]; exact (extChartAt I p).map_source hx)
      (by rwa [(extChartAt I p).left_inv hx])
  have haff : ContDiffAt ℝ 1 (fun v : TangentSpace I x ↦ extChartAt I p x + Ap v) 0 :=
    (contDiff_const.add Ap.contDiff).contDiffAt
  have hcoord0 : ContDiffAt ℝ 1 (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + Ap 0) := by simpa only [map_zero, add_zero] using hcoord
  rw [tangentChartInv_comp_comp_tangentChart_eq]
  exact Bq.contDiff.contDiffAt.comp 0 ((hcoord0.comp 0 haff).sub contDiffAt_const)

omit [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)] in
private theorem fderiv_tangentChartInv_comp_comp_tangentChart_of_hasFDerivAt
    {p q x : M} {g : M → M} {v : TangentSpace I x}
    (hG : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)) :
    fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v =
      (trivializationAt E (TangentSpace I) q).symmL ℝ (g x) ∘L
        fderiv ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
          (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)
        ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
  have haff : HasFDerivAt (fun w : TangentSpace I x ↦ extChartAt I p x + Ap w) Ap v :=
    Ap.hasFDerivAt.const_add (extChartAt I p x)
  rw [tangentChartInv_comp_comp_tangentChart_eq]
  exact (Bq.hasFDerivAt.comp v ((hG.hasFDerivAt.comp v haff).sub_const _)).fderiv

omit [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- The derivative at `0` of a `C¹` map read in linearized charts is `mfderiv I I g x`. -/
theorem fderiv_tangentChartInv_comp_comp_tangentChart_zero {p q x : M} {g : M → M}
    (hg : ContMDiffAt I I 1 g x) (hx : x ∈ (extChartAt I p).source)
    (hgx : g x ∈ (extChartAt I q).source) :
    fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) 0 = mfderiv I I g x := by
  have hcoord : ContDiffAt ℝ 1 (extChartAt I q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x) :=
    ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm
      (by rwa [(extChartAt I p).left_inv hx])
      (by rw [(isOpen_extChartAt_target p).interior_eq]; exact (extChartAt I p).map_source hx)
      (by rwa [(extChartAt I p).left_inv hx])
  have hG : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0) := by
    simpa only [map_zero, add_zero] using hcoord.differentiableAt one_ne_zero
  rw [fderiv_tangentChartInv_comp_comp_tangentChart_of_hasFDerivAt hG]
  simp only [map_zero, add_zero]
  have h := hg.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hx hgx
  rw [I.range_eq_univ, fderivWithin_univ] at h
  have hx' : x ∈ (chartAt H p).source := extChartAt_source I p ▸ hx
  have hgx' : g x ∈ (chartAt H q).source := extChartAt_source I q ▸ hgx
  rw [h, TangentBundle.symmL_trivializationAt_eq_core hgx',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx']
  ext v
  exact (congrArg (fun u ↦ tangentCoordChange I q (g x) (g x)
      (tangentCoordChange I (g x) q (g x) (mfderiv I I g x u)))
      (tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx v)).trans
    (tangentCoordChange_tangentCoordChange (mem_extChartAt_source (g x)) hgx _)

end Regularity

end Basic

section UniformBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Over a compact subset of a chart source, the tangent-bundle trivialization and its inverse
have uniformly bounded operator norms. -/
theorem exists_trivializationAt_norm_bounds {p : M} {K : Set M}
    (hK : IsCompact K) (hKsrc : K ⊆ (extChartAt I p).source) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ x ∈ K,
      ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀ := by
  let ep := trivializationAt E (TangentSpace I) p
  obtain ⟨M₀, hM₀⟩ := hK.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
    (p := fun M₀ y ↦ ‖ep.continuousLinearMapAt ℝ y‖ ≤ M₀ ∧ ‖ep.symmL ℝ y‖ ≤ M₀)
    (fun _ _ hab _ h ↦ ⟨h.1.trans hab, h.2.trans hab⟩) fun x hx ↦ by
      have hxbase : x ∈ ep.baseSet := by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
        exact hKsrc hx
      obtain ⟨c, hc, C, hbd⟩ := (isContinuousTangentNorm_norm I M).eventually_bounds ep hxbase
      refine ⟨max c⁻¹ (max 0 C), ?_⟩
      refine (?_ : ∀ᶠ y in 𝓝 x, _).filter_mono nhdsWithin_le_nhds
      filter_upwards [ep.open_baseSet.mem_nhds hxbase, hbd] with y hybase hy
      refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_,
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
      · have h1 := (hy (ep.continuousLinearMapAt ℝ y w)).1
        rw [ep.symmL_continuousLinearMapAt hybase w] at h1
        have hle : ‖ep.continuousLinearMapAt ℝ y w‖ ≤ c⁻¹ * ‖w‖ := by
          rwa [le_inv_mul_iff₀ hc]
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
      · exact (hy v).2.trans
          (mul_le_mul_of_nonneg_right ((le_max_right 0 C).trans (le_max_right _ _)) (norm_nonneg v))
  exact ⟨max 1 M₀, le_max_left _ _, fun x hx ↦
    ⟨(hM₀ x hx).1.trans (le_max_right _ _), (hM₀ x hx).2.trans (le_max_right _ _)⟩⟩

omit [FiniteDimensional ℝ E]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
/-- On a compact subset of a chart source, a positive radius keeps affine tangent displacements
inside the chart target. -/
private theorem exists_radius_add_mem_target {p : M} {K : Set M}
    (hK : IsCompact K) (hKsrc : K ⊆ (extChartAt I p).source) {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hbd : ∀ x ∈ K, ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀) :
    ∃ r > 0, ∀ x ∈ K, ∀ v : TangentSpace I x, ‖v‖ < r →
      extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
        (extChartAt I p).target := by
  have hKimg : IsCompact (extChartAt I p '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hKsrc)
  have hsub : extChartAt I p '' K ⊆ (extChartAt I p).target :=
    image_subset_iff.2 fun x hx ↦ (extChartAt I p).map_source (hKsrc hx)
  obtain ⟨ε, hε, hthick⟩ := hKimg.exists_thickening_subset_open (isOpen_extChartAt_target p) hsub
  refine ⟨ε / M₀, div_pos hε hM₀, fun x hx v hv ↦ hthick ?_⟩
  refine mem_thickening_iff.2 ⟨extChartAt I p x, mem_image_of_mem _ hx, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  calc ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v‖
      ≤ M₀ * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ (hbd x hx) v
    _ < M₀ * (ε / M₀) := mul_lt_mul_of_pos_left hv hM₀
    _ = ε := mul_div_cancel₀ ε hM₀.ne'

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem norm_fderiv_tangentChart_sub_le {p q x : M} {g : M → M} {v : TangentSpace I x}
    {M₀ δ : ℝ} (hM₀ : 1 ≤ M₀) (hδ : 0 < δ)
    (hGv : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v))
    (hG0 : DifferentiableAt ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
      (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x 0))
    (h0eq : fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) 0 = mfderiv I I g x)
    (hAp : ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀)
    (hBq : ‖(trivializationAt E (TangentSpace I) q).symmL ℝ (g x)‖ ≤ M₀)
    (hdiff : ‖fderiv ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm)
        (extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) -
      fderiv ℝ (extChartAt I q ∘ g ∘ (extChartAt I p).symm) (extChartAt I p x)‖ ≤ δ / (M₀ * M₀)) :
    ‖fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v - mfderiv I I g x‖ ≤ δ := by
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  let Bq := (trivializationAt E (TangentSpace I) q).symmL ℝ (g x)
  let G := extChartAt I q ∘ g ∘ (extChartAt I p).symm
  rw [fderiv_tangentChartInv_comp_comp_tangentChart_of_hasFDerivAt hGv, ← h0eq,
    fderiv_tangentChartInv_comp_comp_tangentChart_of_hasFDerivAt hG0]
  simp only [map_zero, add_zero]
  have hsub_eq :
      Bq ∘L fderiv ℝ G (extChartAt I p x + Ap v) ∘L Ap - Bq ∘L fderiv ℝ G (extChartAt I p x) ∘L Ap =
      Bq ∘L (fderiv ℝ G (extChartAt I p x + Ap v) - fderiv ℝ G (extChartAt I p x)) ∘L Ap := by
    ext w; simp
  rw [hsub_eq]
  calc ‖Bq ∘L (fderiv ℝ G (extChartAt I p x + Ap v) - fderiv ℝ G (extChartAt I p x)) ∘L Ap‖
      ≤ ‖Bq‖ * (‖fderiv ℝ G (extChartAt I p x + Ap v) - fderiv ℝ G (extChartAt I p x)‖ * ‖Ap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ M₀ * ((δ / (M₀ * M₀)) * M₀) := by gcongr
    _ = δ := by field_simp

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem exists_pair_tangentChart_c1_bound {p q : M} {g : M → M}
    (hg : ContMDiff I I 1 g) {K : Set M} (hK : IsCompact K)
    (hKp : K ⊆ (extChartAt I p).source) (hKq : MapsTo g K (extChartAt I q).source)
    {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hbdp : ∀ x ∈ K, ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀)
    (hbdq : ∀ y ∈ g '' K, ‖(trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ y‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) q).symmL ℝ y‖ ≤ M₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ K,
      (∀ v ∈ ball (0 : TangentSpace I x) r, g (tangentChart I p x v) ∈ (extChartAt I q).source) ∧
      ContDiffOn ℝ 1 (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) (ball 0 r) ∧
      ∀ v ∈ ball (0 : TangentSpace I x) r,
        ‖fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v -
          mfderiv I I g x‖ ≤ δ := by
  let G := extChartAt I q ∘ g ∘ (extChartAt I p).symm
  let U : Set E := (extChartAt I p).target ∩
    (extChartAt I p).symm ⁻¹' (g ⁻¹' (extChartAt I q).source)
  have hUopen : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) ((isOpen_extChartAt_source q).preimage hg.continuous)
  have hGU : ContDiffOn ℝ 1 G U := (contMDiff_iff.1 hg).2 p q
  have hKimg := hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hKp)
  have hKsub : extChartAt I p '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; refine ⟨(extChartAt I p).map_source (hKp hx), ?_⟩
    rw [mem_preimage, mem_preimage, (extChartAt I p).left_inv (hKp hx)]; exact hKq hx
  have hfdU : ContinuousOn (fderiv ℝ G) U := hGU.continuousOn_fderiv_of_isOpen hUopen le_rfl
  have hM₀pos : 0 < M₀ := by linarith
  obtain ⟨ε, hε, hKcU⟩ := hKimg.exists_cthickening_subset_open hUopen hKsub
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hKimg.cthickening.uniformContinuousOn_of_continuous (hfdU.mono hKcU))
    (δ / (M₀ * M₀)) (by positivity)
  refine ⟨min ε η / M₀, div_pos (lt_min hε hη) hM₀pos, fun x hx ↦ ?_⟩
  let Ap := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x
  have hdisp {v : TangentSpace I x} (hv : v ∈ ball (0 : TangentSpace I x) (min ε η / M₀)) :
      ‖Ap v‖ < min ε η :=
    (ContinuousLinearMap.le_of_opNorm_le _ (hbdp x hx).1 v).trans_lt
      ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hM₀pos).trans_eq
        (mul_div_cancel₀ _ hM₀pos.ne'))
  have hmem_c {v : TangentSpace I x} (hv : v ∈ ball (0 : TangentSpace I x) (min ε η / M₀)) :
      extChartAt I p x + Ap v ∈ cthickening ε (extChartAt I p '' K) :=
    mem_cthickening_of_dist_le _ _ ε _ (mem_image_of_mem _ hx)
      (by rw [dist_eq_norm, add_sub_cancel_left]; exact (hdisp hv).le.trans (min_le_left _ _))
  refine ⟨fun _ hv ↦ (hKcU (hmem_c hv)).2, by
    rw [tangentChartInv_comp_comp_tangentChart_eq]
    exact ((trivializationAt E (TangentSpace I) q).symmL ℝ (g x)).contDiff.comp_contDiffOn
      ((hGU.comp (contDiff_const.add Ap.contDiff).contDiffOn
        fun _ hv ↦ hKcU (hmem_c hv)).sub contDiffOn_const),
    fun v hv ↦ norm_fderiv_tangentChart_sub_le hM₀ hδ
      ((hGU.contDiffAt (hUopen.mem_nhds (hKcU (hmem_c hv)))).differentiableAt one_ne_zero)
      (by simpa only [map_zero, add_zero] using
        (hGU.contDiffAt
          (hUopen.mem_nhds (hKsub (mem_image_of_mem _ hx)))).differentiableAt one_ne_zero)
      (fderiv_tangentChartInv_comp_comp_tangentChart_zero hg.contMDiffAt (hKp hx) (hKq hx))
      (hbdp x hx).1 (hbdq (g x) (mem_image_of_mem g hx)).2
      (by
        rw [← dist_eq_norm]
        exact (huc _ (hmem_c hv) _ (self_subset_cthickening _ (mem_image_of_mem _ hx))
          (by rw [dist_eq_norm, add_sub_cancel_left]
              exact (hdisp hv).trans_le (min_le_right _ _))).le)⟩

end UniformBounds

section MetricBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Local bi-Lipschitz equivalence between extended charts and the manifold metric `dist`.
This property depends only on the manifold metric and not on the tangent-bundle inner product. -/
private abbrev LocallyBiLipschitzExtChart : Prop :=
  ∀ p q : M, q ∈ (extChartAt I p).source →
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ W, ∀ z ∈ W,
        C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
        dist y z ≤ C * ‖extChartAt I p y - extChartAt I p z‖

variable {I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] in
private theorem dist_eq_toReal_riemannianEDist_of_lt_one
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, edist x y = min 1 (Manifold.riemannianEDist I x y))
    {y z : M} {d : ℝ} (hdlt : d < 1) (h : Manifold.riemannianEDist I y z ≤ ENNReal.ofReal d) :
    dist y z = (Manifold.riemannianEDist I y z).toReal := by
  have hlt1 : Manifold.riemannianEDist I y z < 1 :=
    h.trans_lt (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hdlt)
  rw [dist_edist, hd, min_eq_right hlt1.le]

omit [FiniteDimensional ℝ E] in
/-- Local bi-Lipschitz comparison between `extChartAt I p` and `Manifold.riemannianEDist I`. -/
private theorem exists_open_biLipschitz_extChartAt_riemannianEDist
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {p q : M} (hq : q ∈ (extChartAt I p).source) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ W, ∀ z ∈ W,
        ENNReal.ofReal (C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖) ≤
          Manifold.riemannianEDist I y z ∧
        Manifold.riemannianEDist I y z ≤
          ENNReal.ofReal (C * ‖extChartAt I p y - extChartAt I p z‖) := by
  let _ : EMetricSpace M := .ofRiemannianMetric I M
  obtain ⟨K₁, U₁, hU₁, hL₁⟩ := TauCeti.Manifold.locallyLipschitzOn_extChartAt (I := I) p hq
  obtain ⟨K₂, V₂, hV₂, hL₂⟩ := TauCeti.Manifold.locallyLipschitzOn_extChartAt_symm (I := I) p
    ((extChartAt I p).map_source hq)
  have hU₁' : U₁ ∈ 𝓝 q := by
    rwa [nhdsWithin_eq_nhds.2 ((isOpen_extChartAt_source p).mem_nhds hq)] at hU₁
  have hV₂' : extChartAt I p ⁻¹' V₂ ∈ 𝓝 q := by
    have hnhd : V₂ ∈ 𝓝 (extChartAt I p q) := by
      rwa [nhdsWithin_eq_nhds.2 ((isOpen_extChartAt_target p).mem_nhds
        ((extChartAt I p).map_source hq))] at hV₂
    exact (continuousAt_extChartAt' (I := I) (extChartAt_source I p ▸ hq)).preimage_mem_nhds hnhd
  obtain ⟨W, hWsub, hWopen, hqW⟩ :=
    _root_.mem_nhds_iff.1 (inter_mem (inter_mem hU₁' hV₂') (extChartAt_source_mem_nhds' hq))
  let C : ℝ := max 1 (max (K₁ : ℝ) (K₂ : ℝ))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  refine ⟨W, hWopen, hqW, hWsub.trans inter_subset_right, C, hC1, fun y hy z hz ↦ ?_⟩
  have hfwd := hL₁ (hWsub hy).1.1 (hWsub hz).1.1
  have hrev := hL₂ (hWsub hy).1.2 (hWsub hz).1.2
  rw [(extChartAt I p).left_inv (hWsub hy).2, (extChartAt I p).left_inv (hWsub hz).2] at hrev
  rw [eDist_eq_eNorm_sub, eNorm_eq_nnNorm] at hfwd hrev
  have hK₁C' : (K₁ : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_eq_coe_nnreal hCpos.le]
    exact_mod_cast ((le_max_left (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right 1 _))
  have hK₂C' : (K₂ : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_eq_coe_nnreal hCpos.le]
    exact_mod_cast ((le_max_right (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right 1 _))
  refine ⟨?_, ?_⟩
  · have hne : Manifold.riemannianEDist I y z ≠ ⊤ :=
      (hrev.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)).ne
    have hle : ENNReal.ofReal ‖extChartAt I p y - extChartAt I p z‖ ≤
        ENNReal.ofReal C * Manifold.riemannianEDist I y z := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
      exact hfwd.trans (mul_le_mul' hK₁C' le_rfl)
    have hreal : C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤
        (Manifold.riemannianEDist I y z).toReal := by
      rw [inv_mul_le_iff₀ hCpos]
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hCpos.le] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hle
    exact (ENNReal.ofReal_le_ofReal hreal).trans ENNReal.ofReal_toReal_le
  · rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
    exact hrev.trans (mul_le_mul' hK₂C' le_rfl)

omit [FiniteDimensional ℝ E] in
/-- Local bi-Lipschitz comparison between `extChartAt I p` and the truncated Riemannian distance. -/
private theorem exists_open_biLipschitz_extChartAt_dist
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, edist x y = min 1 (Manifold.riemannianEDist I x y)) :
    LocallyBiLipschitzExtChart I M := by
  intro p q hq
  obtain ⟨W₀, hW₀open, hqW₀, hW₀sub, C, hC1, hbi⟩ :=
    exists_open_biLipschitz_extChartAt_riemannianEDist (I := I) hq
  have hCpos : 0 < C := by linarith
  let W := W₀ ∩ extChartAt I p ⁻¹' ball (extChartAt I p q) (1 / (3 * C))
  have hWopen : IsOpen W :=
    ((continuousOn_extChartAt p).mono hW₀sub).isOpen_inter_preimage hW₀open isOpen_ball
  refine ⟨W, hWopen, ⟨hqW₀, mem_ball_self (by positivity)⟩, inter_subset_left.trans hW₀sub,
    C, hC1, fun y hy z hz ↦ ?_⟩
  have hdiff_lt : C * ‖extChartAt I p y - extChartAt I p z‖ < 1 := by
    have hy' : ‖extChartAt I p y - extChartAt I p q‖ < 1 / (3 * C) := by
      simpa only [mem_preimage, mem_ball, dist_eq_norm] using hy.2
    have hz' : ‖extChartAt I p z - extChartAt I p q‖ < 1 / (3 * C) := by
      simpa only [mem_preimage, mem_ball, dist_eq_norm] using hz.2
    have htri : ‖extChartAt I p y - extChartAt I p z‖ < 2 / (3 * C) := by
      calc ‖extChartAt I p y - extChartAt I p z‖
          = ‖(extChartAt I p y - extChartAt I p q) - (extChartAt I p z - extChartAt I p q)‖ := by
            congr 1; abel
        _ ≤ ‖extChartAt I p y - extChartAt I p q‖ + ‖extChartAt I p z - extChartAt I p q‖ :=
            norm_sub_le _ _
        _ < 1 / (3 * C) + 1 / (3 * C) := add_lt_add hy' hz'
        _ = 2 / (3 * C) := by ring
    calc C * ‖extChartAt I p y - extChartAt I p z‖
        < C * (2 / (3 * C)) := mul_lt_mul_of_pos_left htri hCpos
      _ = 2 / 3 := by field_simp
      _ < 1 := by norm_num
  obtain ⟨hlo, hup⟩ := hbi y hy.1 z hz.1
  rw [dist_eq_toReal_riemannianEDist_of_lt_one hd hdiff_lt hup]
  have hlo_nn : 0 ≤ C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ := by positivity
  have hup_nn : 0 ≤ C * ‖extChartAt I p y - extChartAt I p z‖ := by positivity
  refine ⟨?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal hlo_nn] using
      ENNReal.toReal_mono (hup.trans_lt ENNReal.ofReal_lt_top).ne hlo
  · simpa only [ENNReal.toReal_ofReal hup_nn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hup

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem tangentChart_biLipschitz_fwd_step
    [RiemannianBundle (TangentSpace I : M → Type _)] {p x : M} {W : Set M} {M₀ C₀ Cq L : ℝ}
    (hM₀pos : 0 < M₀) (hC1 : 1 ≤ Cq) (hCq : Cq ≤ C₀) (hL : L = C₀ * M₀)
    (hx : x ∈ (extChartAt I p).source) (hWsub : W ⊆ (extChartAt I p).source)
    (hbd : ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀)
    (hWbi : ∀ y ∈ W, ∀ z ∈ W, Cq⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
      dist y z ≤ Cq * ‖extChartAt I p y - extChartAt I p z‖)
    {v w : TangentSpace I x}
    (hv : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v ∈
      extChartAt I p '' W)
    (hw : extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x w ∈
      extChartAt I p '' W) :
    L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I p x v) (tangentChart I p x w) ∧
    dist (tangentChart I p x v) (tangentChart I p x w) ≤ L * ‖v - w‖ := by
  obtain ⟨yv, hyvW, hyv_eq⟩ := hv
  obtain ⟨yw, hywW, hyw_eq⟩ := hw
  have hdiff : extChartAt I p yv - extChartAt I p yw =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x (v - w) := by
    rw [hyv_eq, hyw_eq, add_sub_add_left_eq_sub, map_sub]
  have hnorm_up : ‖extChartAt I p yv - extChartAt I p yw‖ ≤ M₀ * ‖v - w‖ := by
    rw [hdiff]; exact ContinuousLinearMap.le_of_opNorm_le _ hbd.1 (v - w)
  have hnorm_lo : M₀⁻¹ * ‖v - w‖ ≤ ‖extChartAt I p yv - extChartAt I p yw‖ := by
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I) p ▸ extChartAt_source I p ▸ hx
    have hsymm_eq : (trivializationAt E (TangentSpace I) p).symmL ℝ x
        (extChartAt I p yv - extChartAt I p yw) = v - w := by
      rw [hdiff]; exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hxbase _
    rw [inv_mul_le_iff₀ hM₀pos, ← hsymm_eq]
    exact ContinuousLinearMap.le_of_opNorm_le _ hbd.2 _
  obtain ⟨hlo, hup⟩ := hWbi yv hyvW yw hywW
  rw [tangentChart_def, ← hyv_eq, (extChartAt I p).left_inv (hWsub hyvW),
    tangentChart_def, ← hyw_eq, (extChartAt I p).left_inv (hWsub hywW)]
  refine ⟨?_, ?_⟩
  · calc L⁻¹ * ‖v - w‖ = C₀⁻¹ * (M₀⁻¹ * ‖v - w‖) := by
          simp only [hL, mul_inv_rev, mul_assoc, mul_comm M₀⁻¹ C₀⁻¹]
      _ ≤ Cq⁻¹ * ‖extChartAt I p yv - extChartAt I p yw‖ :=
          mul_le_mul (inv_anti₀ (by linarith) hCq) hnorm_lo (by positivity) (by positivity)
      _ ≤ dist yv yw := hlo
  · calc dist yv yw ≤ Cq * ‖extChartAt I p yv - extChartAt I p yw‖ := hup
      _ ≤ C₀ * (M₀ * ‖v - w‖) := mul_le_mul hCq hnorm_up (norm_nonneg _) (by linarith)
      _ = L * ‖v - w‖ := by rw [hL]; ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem tangentChartInv_ball_of_lebesgue
    [RiemannianBundle (TangentSpace I : M → Type _)] {p x y : M} {W : Set M} {M₀ C₀ Cq L r : ℝ}
    (hM₀1 : 1 ≤ M₀) (hC1 : 1 ≤ Cq) (hCq : Cq ≤ C₀) (hL : L = C₀ * M₀) (hLpos : 0 < L)
    (hWsub : W ⊆ (extChartAt I p).source) (hxW : x ∈ W) (hyW : y ∈ W)
    (hbd2 : ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀)
    (hWbi : ∀ a ∈ W, ∀ b ∈ W, Cq⁻¹ * ‖extChartAt I p a - extChartAt I p b‖ ≤ dist a b ∧
      dist a b ≤ Cq * ‖extChartAt I p a - extChartAt I p b‖)
    (hxy : dist x y < r / L) :
    y ∈ (extChartAt I p).source ∧ tangentChartInv I p x y ∈ ball (0 : TangentSpace I x) r := by
  refine ⟨hWsub hyW, mem_ball_zero_iff.2 ?_⟩
  rw [tangentChartInv_def]
  have hle_ext : ‖extChartAt I p x - extChartAt I p y‖ ≤ C₀ * dist x y := by
    have h1 := (hWbi x hxW y hyW).1
    rw [inv_mul_le_iff₀ (by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCq dist_nonneg)
  calc ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x (extChartAt I p y - extChartAt I p x)‖
      ≤ M₀ * ‖extChartAt I p x - extChartAt I p y‖ := by
        rw [← norm_sub_rev]; exact ContinuousLinearMap.le_of_opNorm_le _ hbd2 _
    _ ≤ M₀ * (C₀ * dist x y) := by gcongr
    _ = L * dist x y := by rw [hL]; ring
    _ < L * (r / L) := mul_lt_mul_of_pos_left hxy hLpos
    _ = r := mul_div_cancel₀ _ hLpos.ne'

omit [FiniteDimensional ℝ E] in
/-- On a single compact set `K ⊆ (extChartAt I p).source`, the linearized charts are uniformly
bi-Lipschitz against `dist` on a small ball around `0`. -/
private theorem exists_tangentChart_biLipschitz_on
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hloc : LocallyBiLipschitzExtChart I M)
    {p : M} {K : Set M} (hK : IsCompact K) (hKsrc : K ⊆ (extChartAt I p).source)
    {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hbd : ∀ x ∈ K, ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀) :
    ∃ r > 0, ∃ L : ℝ, 1 ≤ L ∧
      (∀ x ∈ K, ∀ v ∈ ball (0 : TangentSpace I x) r, ∀ w ∈ ball (0 : TangentSpace I x) r,
        L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I p x v) (tangentChart I p x w) ∧
        dist (tangentChart I p x v) (tangentChart I p x w) ≤ L * ‖v - w‖) ∧
      (∀ x ∈ K, ∀ y : M, dist x y < r / L →
        y ∈ (extChartAt I p).source ∧ tangentChartInv I p x y ∈ ball (0 : TangentSpace I x) r) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 1, le_rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  choose W hWopen hWmem hWsub C hC1 hWbi using fun q : K ↦ hloc p q.val (hKsrc q.property)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWopen fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, hWmem ⟨y, hy⟩⟩
  have htne : t.Nonempty := by
    obtain ⟨y, hy⟩ := hne; obtain ⟨q, hqt, _⟩ := mem_iUnion₂.1 (ht hy); exact ⟨q, hqt⟩
  let C₀ : ℝ := max 1 (t.sup' htne C)
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hM₀pos : 0 < M₀ := by linarith
  obtain ⟨ρ₁, hρ₁, hleb₁⟩ := lebesgue_number_lemma_of_metric hK (ι := {q // q ∈ t})
    (c := fun q ↦ W q.val) (fun q ↦ hWopen q.val) fun y hy ↦ by
      obtain ⟨q, hqt, hyq⟩ := mem_iUnion₂.1 (ht hy); exact mem_iUnion.2 ⟨⟨q, hqt⟩, hyq⟩
  have hKimg := hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hKsrc)
  obtain ⟨ρ₂, hρ₂, hleb₂⟩ := lebesgue_number_lemma_of_metric hKimg (ι := {q // q ∈ t})
    (c := fun q ↦ extChartAt I p '' W q.val)
    (fun q ↦ by
      rw [(extChartAt I p).image_eq_target_inter_inv_preimage (hWsub q.val)]
      exact (chartAt H p).isOpen_extend_target_inter_preimage (hWopen q.val))
    fun _ ⟨y, hy, hyz⟩ ↦ by
      obtain ⟨q, hqt, hyq⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨q, hqt⟩, hyz ▸ mem_image_of_mem _ hyq⟩
  let L : ℝ := C₀ * M₀
  have hLpos : 0 < L := by positivity
  let r : ℝ := min (ρ₂ / M₀) (ρ₁ * L / 2)
  refine ⟨r, lt_min (div_pos hρ₂ hM₀pos) (div_pos (mul_pos hρ₁ hLpos) two_pos), L, by nlinarith,
    fun x hx v hv w hw ↦ ?_, fun x hx y hxy ↦ ?_⟩
  · obtain ⟨q, hqsub⟩ := hleb₂ (extChartAt I p x) (mem_image_of_mem _ hx)
    have hmap_in {u : TangentSpace I x} (hu : u ∈ ball (0 : TangentSpace I x) r) :
        extChartAt I p x + (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x u ∈
          extChartAt I p '' W q.val := hqsub <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (ContinuousLinearMap.le_of_opNorm_le _ (hbd x hx).1 u).trans_lt <|
        (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hu) hM₀pos).trans_le <|
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hM₀pos.le).trans_eq
            (mul_div_cancel₀ _ hM₀pos.ne')
    exact tangentChart_biLipschitz_fwd_step hM₀pos (hC1 q.val)
      ((Finset.le_sup' C q.property).trans (le_max_right _ _)) rfl (hKsrc hx) (hWsub q.val)
      (hbd x hx) (hWbi q.val) (hmap_in hv) (hmap_in hw)
  · have hxy_lt : dist x y < ρ₁ :=
      hxy.trans_le ((div_le_iff₀ hLpos).2 (by nlinarith [min_le_right (ρ₂ / M₀) (ρ₁ * L / 2)]))
    obtain ⟨q, hqsub⟩ := hleb₁ x hx
    exact tangentChartInv_ball_of_lebesgue hM₀ (hC1 q.val)
      ((Finset.le_sup' C q.property).trans (le_max_right _ _)) rfl hLpos (hWsub q.val)
      (hqsub (mem_ball_self hρ₁)) (hqsub (by rwa [mem_ball, dist_comm])) (hbd x hx).2
      (hWbi q.val) hxy

omit [I.Boundaryless] [IsManifold I 1 M] in
private theorem exists_precompact_chart_cover {Λ : Set M} (hΛ : IsCompact Λ) :
    ∃ (t : Finset M) (U : M → Set M),
      (∀ c, IsOpen (U c)) ∧ (∀ c, c ∈ U c) ∧
      (∀ c, IsCompact (closure (U c))) ∧
      (∀ c, closure (U c) ⊆ (extChartAt I c).source) ∧
      Λ ⊆ ⋃ c ∈ t, U c := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  choose U hUopen hUmem hUsub hUcomp using fun x : M ↦
    exists_open_between_and_isCompact_closure isCompact_singleton (isOpen_extChartAt_source x)
      (singleton_subset_iff.2 (mem_extChartAt_source (I := I) x))
  obtain ⟨t, ht⟩ := hΛ.elim_finite_subcover U hUopen fun x _ ↦
    mem_iUnion.2 ⟨x, singleton_subset_iff.1 (hUmem x)⟩
  exact ⟨t, U, hUopen, fun x ↦ singleton_subset_iff.1 (hUmem x), hUcomp, hUsub, ht⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem mapsTo_tangentChart_of_fderiv_bound
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {p q x : M} {g : M → M} {r r_ch B δ : ℝ} (hrpos : 0 < r) (hBpos : 0 < B + δ)
    (hr_le : r ≤ r_ch / (B + δ)) (hx : x ∈ (extChartAt I p).source)
    (hB : ‖mfderiv I I g x‖ ≤ B)
    (hcd : ContDiffOn ℝ 1 (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) (ball 0 r))
    (hfd : ∀ v ∈ ball (0 : TangentSpace I x) r,
      ‖fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) v - mfderiv I I g x‖ ≤ δ) :
    MapsTo (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) (ball 0 r) (ball 0 r_ch) := by
  intro v hv
  rw [mem_ball_zero_iff]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := ball (0 : TangentSpace I x) r)
    (f := tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x)
    (fun z hz ↦ (hcd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz))
    (C := B + δ) (fun z hz ↦ by
      have := hfd z hz
      linarith [norm_le_norm_add_norm_sub'
        (fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) z) (mfderiv I I g x),
        norm_sub_rev (mfderiv I I g x)
          (fderiv ℝ (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) z)])
    (convex_ball _ _) (mem_ball_self hrpos) hv
  have hz0 : (tangentChartInv I q (g x) ∘ g ∘ tangentChart I p x) 0 = 0 := by
    simp [tangentChart_zero (show x ∈ (chartAt H p).source by rwa [← extChartAt_source I])]
  rw [hz0, sub_zero, sub_zero] at hmv
  exact hmv.trans_lt <| (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hBpos).trans_le <|
    (mul_le_mul_of_nonneg_left hr_le hBpos.le).trans_eq (mul_div_cancel₀ _ hBpos.ne')

private theorem exists_uniform_c1_radius
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (hfΛ : ⇑f '' Λ = Λ)
    {t : Finset M} (htne : t.Nonempty) {U : M → Set M}
    (hUcomp : ∀ c, IsCompact (closure (U c)))
    (hUsub : ∀ c, closure (U c) ⊆ (extChartAt I c).source)
    {p : Λ → M} (hp_mem : ∀ x : Λ, p x ∈ t) (hp_in : ∀ x : Λ, (x : M) ∈ U (p x))
    {M₀ r_ch B : ℝ} (hM₀1 : 1 ≤ M₀) (hr_ch_pos : 0 < r_ch) (hB1 : 1 ≤ B)
    (hM₀bd : ∀ c ∈ t, ∀ x ∈ closure (U c),
      ‖(trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) c).symmL ℝ x‖ ≤ M₀)
    (hBf : ∀ x : Λ, ‖mfderiv I I f x‖ ≤ B)
    (hBfi : ∀ x : Λ, ‖mfderiv I I f.symm x‖ ≤ B) :
    ∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
      let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
      let f'x : Λ := ⟨f.symm x, by
        obtain ⟨y, hy, hyx⟩ := hfΛ.symm.subset x.property; rwa [← hyx, f.symm_apply_apply]⟩
      let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
      let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
      ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
      MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
        tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
      (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
        tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
      (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
      (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
        ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ) := by
  intro δ hδ
  have ht'_ne : t.attach.Nonempty := t.attach_nonempty_iff.2 htne
  let P := t.attach ×ˢ t.attach
  have hPne : P.Nonempty := ht'_ne.product ht'_ne
  have hKpair (g : M → M) (hg : ContMDiff I I 1 g) (q : t × t) :=
    (hUcomp q.1.val).inter_right ((hUcomp q.2.val).isClosed.preimage hg.continuous)
  choose rf hrfpos hrf using fun q : t × t ↦
    exists_pair_tangentChart_c1_bound (I := I) f.contMDiff (hKpair f f.contMDiff q)
      (inter_subset_left.trans (hUsub q.1.val)) (fun _ hx ↦ hUsub q.2.val hx.2) hM₀1
      (fun x hx ↦ hM₀bd q.1.val q.1.property x hx.1)
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hM₀bd q.2.val q.2.property (f x) hx.2) hδ
  choose rfi hrfipos hrfi using fun q : t × t ↦
    exists_pair_tangentChart_c1_bound (I := I) f.symm.contMDiff (hKpair f.symm f.symm.contMDiff q)
      (inter_subset_left.trans (hUsub q.1.val)) (fun _ hx ↦ hUsub q.2.val hx.2) hM₀1
      (fun x hx ↦ hM₀bd q.1.val q.1.property x hx.1)
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hM₀bd q.2.val q.2.property (f.symm x) hx.2) hδ
  let r := min r_ch (min (P.inf' hPne rf) (min (P.inf' hPne rfi) (r_ch / (B + δ))))
  have hrpos : 0 < r := lt_min hr_ch_pos (lt_min ((Finset.lt_inf'_iff hPne).2 fun q _ ↦ hrfpos q)
    (lt_min ((Finset.lt_inf'_iff hPne).2 fun q _ ↦ hrfipos q) (by positivity)))
  refine ⟨r, ⟨hrpos, min_le_left _ _⟩, fun x ↦ ?_⟩
  let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem f x.property)⟩
  let f'x : Λ := ⟨f.symm x, by
    obtain ⟨y, hy, hyx⟩ := hfΛ.symm.subset x.property; rwa [← hyx, f.symm_apply_apply]⟩
  have hrf_le : r ≤ rf (⟨p x, hp_mem x⟩, ⟨p fx, hp_mem fx⟩) :=
    (min_le_right _ _).trans <| (min_le_left _ _).trans
      (Finset.inf'_le rf (Finset.mem_product.2 ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩))
  have hrfi_le : r ≤ rfi (⟨p x, hp_mem x⟩, ⟨p f'x, hp_mem f'x⟩) :=
    (min_le_right _ _).trans <| (min_le_right _ _).trans <| (min_le_left _ _).trans
      (Finset.inf'_le rfi (Finset.mem_product.2 ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩))
  have hr_rch : r ≤ r_ch / (B + δ) :=
    (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hsrc_f, hcd_f, hfd_f⟩ :=
    hrf (⟨p x, hp_mem x⟩, ⟨p fx, hp_mem fx⟩) x ⟨subset_closure (hp_in x), subset_closure (hp_in fx)⟩
  obtain ⟨hsrc_fi, hcd_fi, hfd_fi⟩ :=
    hrfi (⟨p x, hp_mem x⟩, ⟨p f'x, hp_mem f'x⟩) x
      ⟨subset_closure (hp_in x), subset_closure (hp_in f'x)⟩
  exact ⟨hcd_f.mono (ball_subset_ball hrf_le), hcd_fi.mono (ball_subset_ball hrfi_le),
    mapsTo_tangentChart_of_fderiv_bound hrpos (by linarith) hr_rch
      (hUsub (p x) (subset_closure (hp_in x))) (hBf x)
      (hcd_f.mono (ball_subset_ball hrf_le)) (fun v hv ↦ hfd_f v (ball_subset_ball hrf_le hv)),
    mapsTo_tangentChart_of_fderiv_bound hrpos (by linarith) hr_rch
      (hUsub (p x) (subset_closure (hp_in x))) (hBfi x)
      (hcd_fi.mono (ball_subset_ball hrfi_le)) (fun w hw ↦ hfd_fi w (ball_subset_ball hrfi_le hw)),
    fun v hv ↦ tangentChart_tangentChartInv (hUsub (p fx) (subset_closure (hp_in fx)))
      (hsrc_f v (ball_subset_ball hrf_le hv)),
    fun w hw ↦ tangentChart_tangentChartInv (hUsub (p f'x) (subset_closure (hp_in f'x)))
      (hsrc_fi w (ball_subset_ball hrfi_le hw)),
    fun v hv ↦ hfd_f v (ball_subset_ball hrf_le hv),
    fun w hw ↦ hfd_fi w (ball_subset_ball hrfi_le hw)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem tangentChartInv_ball_of_cover
    [RiemannianBundle (TangentSpace I : M → Type _)] {p x y : M} {r_dist L r_c L_c : ℝ}
    (hL_c1 : 1 ≤ L_c) (hr_c : 0 < r_c) (hr_le : r_dist ≤ r_c) (hL_le : L_c ≤ L)
    (hx : x ∈ (extChartAt I p).source)
    (hbl_fwd : ∀ v ∈ ball (0 : TangentSpace I x) r_c, ∀ w ∈ ball (0 : TangentSpace I x) r_c,
      L_c⁻¹ * ‖v - w‖ ≤ dist (tangentChart I p x v) (tangentChart I p x w) ∧
      dist (tangentChart I p x v) (tangentChart I p x w) ≤ L_c * ‖v - w‖)
    (hbl_inv : ∀ z : M, dist x z < r_c / L_c →
      z ∈ (extChartAt I p).source ∧ tangentChartInv I p x z ∈ ball (0 : TangentSpace I x) r_c)
    (hxy : dist x y < r_dist / L) :
    y ∈ (extChartAt I p).source ∧ tangentChartInv I p x y ∈ ball (0 : TangentSpace I x) r_dist := by
  have hdiv : r_dist / L ≤ r_c / L_c := div_le_div₀ hr_c.le hr_le (by linarith) hL_le
  obtain ⟨hmem, hball⟩ := hbl_inv y (hxy.trans_le hdiv)
  refine ⟨hmem, mem_ball_zero_iff.2 ?_⟩
  have hfw := (hbl_fwd (tangentChartInv I p x y) hball 0 (mem_ball_self hr_c)).1
  have hx' : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  rw [sub_zero, tangentChart_tangentChartInv hx hmem, tangentChart_zero hx', dist_comm] at hfw
  have hnorm : ‖tangentChartInv I p x y‖ ≤ L_c * dist x y := by
    rwa [inv_mul_le_iff₀ (by linarith)] at hfw
  exact (hnorm.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)).trans_lt <|
    (mul_lt_mul_of_pos_left hxy (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith))

private theorem exists_tangentChart_uniform_bounds_of_locallyBiLipschitz
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hloc : LocallyBiLipschitzExtChart I M)
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      (range p).Finite ∧ 0 < r_ch ∧ 0 < r_dist ∧ 1 ≤ L ∧ 1 ≤ B ∧
      (∀ x : Λ, (x : M) ∈ (extChartAt I (p x)).source) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_ch,
        extChartAt I (p x) x +
          (trivializationAt E (TangentSpace I) (p x)).continuousLinearMapAt ℝ x v ∈
          (extChartAt I (p x)).target) ∧
      (∀ x : Λ, ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B) ∧
      (∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
        let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
        let f'x : Λ := ⟨f.symm x, by
          obtain ⟨y, hy, hyx⟩ := hfΛ.symm.subset x.property; rwa [← hyx, f.symm_apply_apply]⟩
        let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
        let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
        ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
        MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ)) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
          L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ∧
          dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r_dist / L →
        y ∈ (extChartAt I (p x)).source ∧
        tangentChartInv I (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist) := by
  obtain ⟨t, U, _, _, hUcomp, hUsub, ht⟩ := exists_precompact_chart_cover (I := I) hΛ
  rcases t.eq_empty_or_nonempty with rfl | htne
  · have hΛe (x : Λ) : False := by simpa using ht x.property
    refine ⟨fun x ↦ (hΛe x).elim, 1, 1, 1, 1,
      (Set.range_eq_empty_iff.2 ⟨fun x ↦ (hΛe x).elim⟩) ▸ finite_empty,
      one_pos, one_pos, le_rfl, le_rfl, fun x ↦ (hΛe x).elim, fun x ↦ (hΛe x).elim,
      fun x ↦ (hΛe x).elim, fun _ _ ↦ ⟨1, ⟨one_pos, le_rfl⟩, fun x ↦ (hΛe x).elim⟩,
      fun x ↦ (hΛe x).elim, fun x ↦ (hΛe x).elim⟩
  choose p hp_mem hp_in using fun x : Λ ↦ mem_iUnion₂.1 (ht x.property)
  choose M_c _ hM_cbd using fun c : M ↦
    exists_trivializationAt_norm_bounds (I := I) (hUcomp c) (hUsub c)
  let M₀ : ℝ := max 1 (t.sup' htne M_c); have hM₀1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀bd (c : M) (hc : c ∈ t) (x : M) (hx : x ∈ closure (U c)) :=
    And.intro ((hM_cbd c x hx).1.trans ((Finset.le_sup' M_c hc).trans (le_max_right (1 : ℝ) _)))
      ((hM_cbd c x hx).2.trans ((Finset.le_sup' M_c hc).trans (le_max_right (1 : ℝ) _)))
  have ht'_ne : t.attach.Nonempty := t.attach_nonempty_iff.2 htne
  choose r_tc hr_tcpos hr_tc using fun c : t ↦
    exists_radius_add_mem_target (hUcomp c.val) (hUsub c.val) (by linarith : 0 < M₀)
      (fun x hx ↦ (hM₀bd c.val c.property x hx).1)
  choose r_bl hr_blpos L_c hL_c1 hbl_fwd hbl_inv using fun c : t ↦
    exists_tangentChart_biLipschitz_on (I := I) hloc (hUcomp c.val) (hUsub c.val) hM₀1
      (fun x hx ↦ hM₀bd c.val c.property x hx)
  obtain ⟨Bf, _, hBf⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun x _ ↦ f.contMDiff.contMDiffAt
  obtain ⟨Bfi, _, hBfi⟩ := hΛ.exists_pos_bound_norm_mfderiv (I := I) (J := I)
    fun x _ ↦ f.symm.contMDiff.contMDiffAt
  let B : ℝ := max 1 (max Bf Bfi)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBbd (x : Λ) : ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B :=
    ⟨(hBf x x.property).trans ((le_max_left Bf Bfi).trans (le_max_right 1 _)),
     (hBfi x x.property).trans ((le_max_right Bf Bfi).trans (le_max_right 1 _))⟩
  have ⟨c₀, hc₀⟩ := ht'_ne
  have hr_ch_pos := (Finset.lt_inf'_iff ht'_ne).2 fun c _ ↦ hr_tcpos c
  refine ⟨p, t.attach.inf' ht'_ne r_tc, t.attach.inf' ht'_ne r_bl, t.attach.sup' ht'_ne L_c, B,
    t.finite_toSet.subset (range_subset_iff.2 hp_mem), hr_ch_pos,
    (Finset.lt_inf'_iff ht'_ne).2 fun c _ ↦ hr_blpos c,
    (hL_c1 c₀).trans (Finset.le_sup' L_c hc₀), hB1,
    fun x ↦ hUsub (p x) (subset_closure (hp_in x)),
    fun x v hv ↦ hr_tc ⟨p x, hp_mem x⟩ x (subset_closure (hp_in x)) v
      ((mem_ball_zero_iff.1 hv).trans_le (Finset.inf'_le r_tc (Finset.mem_attach t _))),
    hBbd, exists_uniform_c1_radius hfΛ htne hUcomp hUsub hp_mem hp_in hM₀1 hr_ch_pos hB1 hM₀bd
      (fun x ↦ (hBbd x).1) (fun x ↦ (hBbd x).2),
    fun x v hv w hw ↦ by
      have hle_L := Finset.le_sup' L_c (Finset.mem_attach t ⟨p x, hp_mem x⟩)
      have hbi := hbl_fwd ⟨p x, hp_mem x⟩ x (subset_closure (hp_in x))
        v (ball_subset_ball (Finset.inf'_le r_bl (Finset.mem_attach t _)) hv)
        w (ball_subset_ball (Finset.inf'_le r_bl (Finset.mem_attach t _)) hw)
      exact ⟨(mul_le_mul_of_nonneg_right
          (inv_anti₀ (by linarith [hL_c1 ⟨p x, hp_mem x⟩]) hle_L) (norm_nonneg _)).trans hbi.1,
        hbi.2.trans (mul_le_mul_of_nonneg_right hle_L (norm_nonneg _))⟩,
    fun x y hxy ↦ tangentChartInv_ball_of_cover (hL_c1 ⟨p x, hp_mem x⟩) (hr_blpos ⟨p x, hp_mem x⟩)
      (Finset.inf'_le r_bl (Finset.mem_attach t ⟨p x, hp_mem x⟩))
      (Finset.le_sup' L_c (Finset.mem_attach t ⟨p x, hp_mem x⟩))
      (hUsub (p x) (subset_closure (hp_in x)))
      (hbl_fwd ⟨p x, hp_mem x⟩ x (subset_closure (hp_in x)))
      (hbl_inv ⟨p x, hp_mem x⟩ x (subset_closure (hp_in x))) hxy⟩

/-- **Uniform linearized chart cover over a compact invariant set.** For a `C¹` diffeomorphism `f`
preserving a compact set `Λ` on a boundaryless manifold with a continuous Riemannian metric and the
truncated Riemannian distance `min 1 ρ`, there exist a finite-range family of chart centres
`p : Λ → M`, a chart radius `r_ch > 0`, a bi-Lipschitz radius `r_dist > 0`, constants `L, B ≥ 1`
with uniform `C¹` derivative bounds for `f` and `f.symm` and uniform `L`-bi-Lipschitz comparisons
against `dist`. -/
theorem exists_tangentChart_uniform_bounds
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, edist x y = min 1 (Manifold.riemannianEDist I x y))
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      (range p).Finite ∧ 0 < r_ch ∧ 0 < r_dist ∧ 1 ≤ L ∧ 1 ≤ B ∧
      (∀ x : Λ, (x : M) ∈ (extChartAt I (p x)).source) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_ch,
        extChartAt I (p x) x +
          (trivializationAt E (TangentSpace I) (p x)).continuousLinearMapAt ℝ x v ∈
          (extChartAt I (p x)).target) ∧
      (∀ x : Λ, ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B) ∧
      (∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
        let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
        let f'x : Λ := ⟨f.symm x, by
          obtain ⟨y, hy, hyx⟩ := hfΛ.symm.subset x.property; rwa [← hyx, f.symm_apply_apply]⟩
        let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
        let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
        ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
        MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ)) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
          L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ∧
          dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r_dist / L →
        y ∈ (extChartAt I (p x)).source ∧
        tangentChartInv I (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist) :=
  exists_tangentChart_uniform_bounds_of_locallyBiLipschitz
    (exists_open_biLipschitz_extChartAt_dist (I := I) hd) f hΛ hfΛ

/-- **Uniform linearized chart bounds for a second continuous Riemannian metric.** Given the
ambient truncated Riemannian distance `min 1 ρ` and any second continuous Riemannian metric `g` on
the tangent bundle, the conclusions of `exists_tangentChart_uniform_bounds` hold with tangent-space
norms measured by `g` and manifold distances still measured by the ambient `dist`. -/
theorem exists_tangentChart_uniform_bounds_for_metric
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hd : ∀ x y : M, edist x y = min 1 (Manifold.riemannianEDist I x y))
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (f : M ≃ₘ^1⟮I, I⟯ M) {Λ : Set M} (hΛ : IsCompact Λ) (hfΛ : ⇑f '' Λ = Λ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (p : Λ → M) (r_ch r_dist L B : ℝ),
      (range p).Finite ∧ 0 < r_ch ∧ 0 < r_dist ∧ 1 ≤ L ∧ 1 ≤ B ∧
      (∀ x : Λ, (x : M) ∈ (extChartAt I (p x)).source) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_ch,
        extChartAt I (p x) x +
          (trivializationAt E (TangentSpace I) (p x)).continuousLinearMapAt ℝ x v ∈
          (extChartAt I (p x)).target) ∧
      (∀ x : Λ, ‖mfderiv I I f x‖ ≤ B ∧ ‖mfderiv I I f.symm x‖ ≤ B) ∧
      (∀ δ > 0, ∃ r ∈ Ioc 0 r_ch, ∀ x : Λ,
        let fx : Λ := ⟨f x, hfΛ.subset (mem_image_of_mem (⇑f) x.property)⟩
        let f'x : Λ := ⟨f.symm x, by
          obtain ⟨y, hy, hyx⟩ := hfΛ.symm.subset x.property; rwa [← hyx, f.symm_apply_apply]⟩
        let F := tangentChartInv I (p fx) (f x) ∘ f ∘ tangentChart I (p x) x
        let Finv := tangentChartInv I (p f'x) (f.symm x) ∘ f.symm ∘ tangentChart I (p x) x
        ContDiffOn ℝ 1 F (ball 0 r) ∧ ContDiffOn ℝ 1 Finv (ball 0 r) ∧
        MapsTo F (ball 0 r) (ball 0 r_ch) ∧ MapsTo Finv (ball 0 r) (ball 0 r_ch) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p fx) (f x) (F v) = f (tangentChart I (p x) x v)) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          tangentChart I (p f'x) (f.symm x) (Finv w) = f.symm (tangentChart I (p x) x w)) ∧
        (∀ v ∈ ball (0 : TangentSpace I (x : M)) r, ‖fderiv ℝ F v - mfderiv I I f x‖ ≤ δ) ∧
        (∀ w ∈ ball (0 : TangentSpace I (x : M)) r,
          ‖fderiv ℝ Finv w - mfderiv I I f.symm x‖ ≤ δ)) ∧
      (∀ x : Λ, ∀ v ∈ ball (0 : TangentSpace I (x : M)) r_dist,
        ∀ w ∈ ball (0 : TangentSpace I (x : M)) r_dist,
          L⁻¹ * ‖v - w‖ ≤ dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ∧
          dist (tangentChart I (p x) x v) (tangentChart I (p x) x w) ≤ L * ‖v - w‖) ∧
      (∀ x : Λ, ∀ y : M, dist (x : M) y < r_dist / L →
        y ∈ (extChartAt I (p x)).source ∧
        tangentChartInv I (p x) x y ∈ ball (0 : TangentSpace I (x : M)) r_dist) := by
  have hloc : LocallyBiLipschitzExtChart I M := exists_open_biLipschitz_extChartAt_dist (I := I) hd
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact exists_tangentChart_uniform_bounds_of_locallyBiLipschitz hloc f hΛ hfΛ

end MetricBounds

end TauCeti
