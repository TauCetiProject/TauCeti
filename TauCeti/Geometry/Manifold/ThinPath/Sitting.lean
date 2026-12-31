/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.ThinPath.Map
import TauCeti.Topology.UnitInterval.ProjIcc

/-!
# Smooth paths with sitting instants

A *smooth path with sitting instants* in a manifold `M` is a path which is smooth on the closed unit
interval and constant near both of its ends (`TauCeti.SittingPath I x y`). The sitting instants make
such paths composable: Mathlib's concatenation `Path.trans`, which runs through each path at double
speed, is again smooth, because it rests at the junction point. In the same way the extension
`Path.extend` to the real line is smooth (`TauCeti.SittingPath.contMDiff_extend`).

Every smooth path becomes a path with sitting instants after reparametrization by the smooth step
`TauCeti.collaredSmoothTransitionMap` (`TauCeti.SittingPath.ofPath`).

## Main definitions

* `TauCeti.SittingPath I x y`: smooth paths from `x` to `y`, constant near both ends.
* `TauCeti.SittingPath.refl`, `TauCeti.SittingPath.symm`, `TauCeti.SittingPath.trans`,
  `TauCeti.SittingPath.reparam`: constant paths, reversal, concatenation and reparametrization, with
  Mathlib's underlying paths.
* `TauCeti.SittingPath.ofPath`: the path with sitting instants obtained from a smooth path.

## References

* U. Schreiber and K. Waldorf, [*Parallel transport and functors*](https://arxiv.org/abs/0705.0452),
  J. Homotopy Relat. Struct. 4 (2009), Definition 2.1.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {x y z : M}

variable (I) in
/-- A **smooth path with sitting instants** from `x` to `y`: a path which is smooth on the closed
unit interval and constant near both ends. -/
@[ext]
structure SittingPath (x y : M) extends Path x y where
  /-- The path is smooth, including at both ends of the unit interval. -/
  contMDiff_toFun : ContMDiff (𝓡∂ 1) I ∞ toFun
  /-- The path rests at its source near time `0`. -/
  eventually_toFun_eq_source : ∀ᶠ t in 𝓝 (0 : unitInterval), toFun t = x
  /-- The path rests at its target near time `1`. -/
  eventually_toFun_eq_target : ∀ᶠ t in 𝓝 (1 : unitInterval), toFun t = y

namespace SittingPath

/-- A path with sitting instants is determined by its underlying path. -/
theorem toPath_injective : Function.Injective (toPath : SittingPath I x y → Path x y) :=
  fun _ _ h ↦ SittingPath.ext (congrArg (fun p : Path x y ↦ ⇑p) h)

/-- A path with sitting instants is smooth. -/
theorem contMDiff (γ : SittingPath I x y) : ContMDiff (𝓡∂ 1) I ∞ γ.toPath :=
  γ.contMDiff_toFun

/-- A path with sitting instants rests at its source near time `0`. -/
theorem eventually_eq_source (γ : SittingPath I x y) :
    ∀ᶠ t in 𝓝 (0 : unitInterval), γ.toPath t = x :=
  γ.eventually_toFun_eq_source

/-- A path with sitting instants rests at its target near time `1`. -/
theorem eventually_eq_target (γ : SittingPath I x y) :
    ∀ᶠ t in 𝓝 (1 : unitInterval), γ.toPath t = y :=
  γ.eventually_toFun_eq_target

/-! ### The extension to the real line -/

/-- The extension of a path with sitting instants to the real line rests at the source up to some
positive time. -/
theorem exists_extend_eq_source (γ : SittingPath I x y) :
    ∃ ε > 0, ∀ u < ε, γ.toPath.extend u = x :=
  unitInterval.exists_forall_lt_projIcc γ.eventually_eq_source

/-- The extension of a path with sitting instants to the real line rests at the target from some
time before `1` on. -/
theorem exists_extend_eq_target (γ : SittingPath I x y) :
    ∃ ε > 0, ∀ u, 1 - ε < u → γ.toPath.extend u = y :=
  unitInterval.exists_forall_gt_projIcc γ.eventually_eq_target

/-- The extension of a path with sitting instants to the real line is smooth. -/
theorem contMDiff_extend (γ : SittingPath I x y) : ContMDiff 𝓘(ℝ) I ∞ γ.toPath.extend := by
  obtain ⟨ε, hε, h₀⟩ := γ.exists_extend_eq_source
  obtain ⟨δ, hδ, h₁⟩ := γ.exists_extend_eq_target
  intro u
  rcases le_or_gt u 0 with hu | hu
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds (hu.trans_lt hε)) h₀)
  rcases le_or_gt 1 u with hu' | hu'
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds (by linarith : 1 - δ < u)) h₁)
  · exact (contMDiffOn_comp_projIcc_iff.2 γ.contMDiff).contMDiffAt (Icc_mem_nhds hu hu')

/-! ### Operations -/

variable (I) in
/-- The constant path. -/
@[expose, simps toPath]
def refl (x : M) : SittingPath I x x where
  toPath := Path.refl x
  contMDiff_toFun := contMDiff_const
  eventually_toFun_eq_source := .of_forall fun _ ↦ rfl
  eventually_toFun_eq_target := .of_forall fun _ ↦ rfl

/-- The reversal of a path with sitting instants. -/
@[expose, simps toPath]
def symm (γ : SittingPath I x y) : SittingPath I y x where
  toPath := γ.toPath.symm
  contMDiff_toFun := γ.contMDiff.comp unitInterval.contMDiff_symm
  eventually_toFun_eq_source :=
    (unitInterval.continuous_symm.tendsto' 0 1 unitInterval.symm_zero).eventually
      γ.eventually_eq_target
  eventually_toFun_eq_target :=
    (unitInterval.continuous_symm.tendsto' 1 0 unitInterval.symm_one).eventually
      γ.eventually_eq_source

@[simp]
theorem symm_symm (γ : SittingPath I x y) : γ.symm.symm = γ :=
  toPath_injective (Path.symm_symm γ.toPath)

/-- The concatenation of two paths with sitting instants, running through the first and then through
the second, is smooth. -/
theorem contMDiff_trans (γ : SittingPath I x y) (γ' : SittingPath I y z) :
    ContMDiff (𝓡∂ 1) I ∞ (γ.toPath.trans γ'.toPath) := by
  obtain ⟨ε, hε, h₀⟩ := γ'.exists_extend_eq_source
  obtain ⟨δ, hδ, h₁⟩ := γ.exists_extend_eq_target
  have hsmooth {w w' : M} (η : SittingPath I w w') {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
      IsThinMap (𝓡∂ 1) I fun t : unitInterval ↦ η.toPath.extend (a t) :=
    ((η.contMDiff_extend.comp ha.contMDiff).comp
      contMDiff_subtypeVal_Icc).isThinMap_of_finrank_le_one (by simp)
  refine ((hsmooth γ (a := fun t ↦ 2 * t) (by fun_prop)).ite_le
    (hsmooth γ' (a := fun t ↦ 2 * t - 1) (by fun_prop)) continuous_subtypeVal
    (c := 1 / 2) fun t ht ↦ ?_).contMDiff
  filter_upwards [continuous_subtypeVal.continuousAt.eventually_lt_const
      (show (t : ℝ) < 1 / 2 + ε / 2 by linarith),
    continuous_subtypeVal.continuousAt.eventually_const_lt
      (show 1 / 2 - δ / 2 < (t : ℝ) by linarith)] with s hs hs'
  rw [h₁ _ (by linarith), h₀ _ (by linarith)]

/-- The concatenation of two paths with sitting instants: it runs through the first path and then
through the second. -/
@[expose, simps toPath]
def trans (γ : SittingPath I x y) (γ' : SittingPath I y z) : SittingPath I x z where
  toPath := γ.toPath.trans γ'.toPath
  contMDiff_toFun := γ.contMDiff_trans γ'
  eventually_toFun_eq_source := by
    obtain ⟨ε, hε, h₀⟩ := γ.exists_extend_eq_source
    filter_upwards [continuous_subtypeVal.continuousAt.eventually_lt_const
        (show ((0 : unitInterval) : ℝ) < 1 / 2 by norm_num),
      continuous_subtypeVal.continuousAt.eventually_lt_const
        (show ((0 : unitInterval) : ℝ) < ε / 2 by simpa using hε)] with t ht ht'
    exact (ite_eq_left ht.le).trans (h₀ _ (by linarith))
  eventually_toFun_eq_target := by
    obtain ⟨ε, hε, h₁⟩ := γ'.exists_extend_eq_target
    filter_upwards [continuous_subtypeVal.continuousAt.eventually_const_lt
        (show 1 / 2 < ((1 : unitInterval) : ℝ) by norm_num),
      continuous_subtypeVal.continuousAt.eventually_const_lt
        (show 1 - ε / 2 < ((1 : unitInterval) : ℝ) by simpa using hε)] with t ht ht'
    exact (ite_eq_right ht.not_ge).trans (h₁ _ (by linarith))

/-- The reparametrization of a path with sitting instants by a smooth map of the unit interval
fixing `0` and `1`. The map need not be monotone, so the reparametrized path may pause and
backtrack. -/
@[expose, simps toPath]
def reparam (γ : SittingPath I x y) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) : SittingPath I x y where
  toPath := γ.toPath.reparam φ hφ.continuous h₀ h₁
  contMDiff_toFun := γ.contMDiff.comp hφ
  eventually_toFun_eq_source :=
    (hφ.continuous.tendsto' 0 0 h₀).eventually γ.eventually_eq_source
  eventually_toFun_eq_target :=
    (hφ.continuous.tendsto' 1 1 h₁).eventually γ.eventually_eq_target

/-- The path with sitting instants obtained from a smooth path by reparametrization with the smooth
step `TauCeti.collaredSmoothTransitionMap`, which is constant near both ends. -/
@[expose, simps toPath]
def ofPath (γ : Path x y) (hγ : ContMDiff (𝓡∂ 1) I ∞ γ) : SittingPath I x y where
  toPath := γ.reparam (collaredSmoothTransitionMap (n := ∞) le_rfl)
    (ContMDiffMap.contMDiff _).continuous
    (collaredSmoothTransitionMap_zero le_rfl) (collaredSmoothTransitionMap_one le_rfl)
  contMDiff_toFun := hγ.comp (ContMDiffMap.contMDiff _)
  eventually_toFun_eq_source := (collaredSmoothTransitionMap_eventually_eq_zero le_rfl).mono
    fun _ ht ↦ (congrArg γ ht).trans γ.source
  eventually_toFun_eq_target := (collaredSmoothTransitionMap_eventually_eq_one le_rfl).mono
    fun _ ht ↦ (congrArg γ ht).trans γ.target

/-- The extension to the real line of the path obtained from a smooth path runs through that path
along the smooth step `TauCeti.collaredSmoothTransition`. -/
theorem extend_ofPath (γ : Path x y) (hγ : ContMDiff (𝓡∂ 1) I ∞ γ) (u : ℝ) :
    (ofPath γ hγ).toPath.extend u = γ.extend (collaredSmoothTransition u) := by
  rw [← coe_collaredSmoothTransitionUnit_eq, Path.extend_extends']
  rcases le_or_gt u 0 with h₀ | h₀
  · rw [Path.extend_of_le_zero _ h₀, collaredSmoothTransitionUnit_eq_zero_of_le (by linarith),
      γ.source]
  rcases le_or_gt 1 u with h₁ | h₁
  · rw [Path.extend_of_one_le _ h₁, collaredSmoothTransitionUnit_eq_one_of_ge (by linarith),
      γ.target]
  · rw [Path.extend_apply _ ⟨h₀.le, h₁.le⟩, ofPath_toPath, Path.coe_reparam, Function.comp_apply,
      collaredSmoothTransitionMap_apply]

end SittingPath

end TauCeti
