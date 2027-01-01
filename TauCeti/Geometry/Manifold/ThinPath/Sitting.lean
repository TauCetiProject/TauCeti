/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.ThinPath.Concat
import TauCeti.Topology.Homotopy.ConcatProjIcc
import TauCeti.Topology.UnitInterval.Half
import TauCeti.Topology.UnitInterval.ProjIcc

/-!
# Smooth paths with sitting instants

A *smooth path with sitting instants* in a manifold `M` is a path which is smooth on the closed unit
interval and constant near both of its ends (`TauCeti.SittingPath I x y`). The sitting instants make
such paths composable: Mathlib's concatenation `Path.trans`, which runs through each path at double
speed, is again smooth, because it rests at the junction point (`ContMDiff.path_trans`). In the same
way the extension `Path.extend` to the real line is smooth
(`TauCeti.SittingPath.contMDiff_extend`).

Every smooth path becomes a path with sitting instants after reparametrization by the smooth step
`TauCeti.collaredSmoothTransitionMap` (`Path.toSittingPath`).

## Main definitions

* `TauCeti.SittingPath I x y`: smooth paths from `x` to `y`, constant near both ends.
* `TauCeti.SittingPath.refl`, `TauCeti.SittingPath.symm`, `TauCeti.SittingPath.trans`,
  `TauCeti.SittingPath.reparam`: constant paths, reversal, concatenation and reparametrization, with
  Mathlib's underlying paths.
* `Path.toSittingPath`: the path with sitting instants obtained from a smooth path.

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
  γ.eventually_eq_source.exists_forall_lt_projIcc

/-- The extension of a path with sitting instants to the real line rests at the target from some
time before `1` on. -/
theorem exists_extend_eq_target (γ : SittingPath I x y) :
    ∃ ε > 0, ∀ u, 1 - ε < u → γ.toPath.extend u = y :=
  γ.eventually_eq_target.exists_forall_gt_projIcc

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
def refl (x : M) : SittingPath I x x where
  toPath := Path.refl x
  contMDiff_toFun := contMDiff_const
  eventually_toFun_eq_source := .of_forall fun _ ↦ rfl
  eventually_toFun_eq_target := .of_forall fun _ ↦ rfl

/-- The path underlying a constant path with sitting instants is Mathlib's constant path. -/
@[simp]
theorem refl_toPath (x : M) : (SittingPath.refl I x).toPath = Path.refl x :=
  (rfl)

/-- The reversal of a path with sitting instants. -/
def symm (γ : SittingPath I x y) : SittingPath I y x where
  toPath := γ.toPath.symm
  contMDiff_toFun := γ.contMDiff.comp unitInterval.contMDiff_symm
  eventually_toFun_eq_source :=
    (unitInterval.continuous_symm.tendsto' 0 1 unitInterval.symm_zero).eventually
      γ.eventually_eq_target
  eventually_toFun_eq_target :=
    (unitInterval.continuous_symm.tendsto' 1 0 unitInterval.symm_one).eventually
      γ.eventually_eq_source

/-- The path underlying a reversal is Mathlib's reversed path. -/
@[simp]
theorem symm_toPath (γ : SittingPath I x y) : γ.symm.toPath = γ.toPath.symm :=
  (rfl)

@[simp]
theorem symm_symm (γ : SittingPath I x y) : γ.symm.symm = γ :=
  toPath_injective (by rw [symm_toPath, symm_toPath, Path.symm_symm])

/-- The concatenation of two paths with sitting instants: it runs through the first path and then
through the second. -/
def trans (γ : SittingPath I x y) (γ' : SittingPath I y z) : SittingPath I x z where
  toPath := γ.toPath.trans γ'.toPath
  contMDiff_toFun :=
    γ.contMDiff.path_trans γ'.contMDiff γ.eventually_eq_target γ'.eventually_eq_source
  eventually_toFun_eq_source := by
    filter_upwards [unitInterval.eventually_lt_half,
      unitInterval.tendsto_projIcc_two_mul_zero.eventually γ.eventually_eq_source] with t ht h
    exact (γ.toPath.trans_apply_projIcc γ'.toPath t).trans ((ite_eq_left ht.le).trans h)
  eventually_toFun_eq_target := by
    filter_upwards [unitInterval.eventually_half_lt,
      unitInterval.tendsto_projIcc_two_mul_sub_one_one.eventually γ'.eventually_eq_target]
      with t ht h
    exact (γ.toPath.trans_apply_projIcc γ'.toPath t).trans ((ite_eq_right ht.not_ge).trans h)

/-- The path underlying a concatenation is Mathlib's concatenated path. -/
@[simp]
theorem trans_toPath (γ : SittingPath I x y) (γ' : SittingPath I y z) :
    (γ.trans γ').toPath = γ.toPath.trans γ'.toPath :=
  (rfl)

/-- Up to time `1 / 2`, a concatenation runs through its first path at double speed. -/
theorem trans_toPath_apply_of_le_half (γ : SittingPath I x y) (γ' : SittingPath I y z)
    {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (γ.trans γ').toPath t = γ.toPath.extend (2 * t) := by
  rw [trans_toPath, ← Path.extend_extends', Path.extend_trans_of_le_half _ _ ht]

/-- From time `1 / 2` on, a concatenation runs through its second path at double speed. -/
theorem trans_toPath_apply_of_half_le (γ : SittingPath I x y) (γ' : SittingPath I y z)
    {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    (γ.trans γ').toPath t = γ'.toPath.extend (2 * t - 1) := by
  rw [trans_toPath, ← Path.extend_extends', Path.extend_trans_of_half_le _ _ ht]

/-- The reparametrization of a path with sitting instants by a smooth map of the unit interval
fixing `0` and `1`. The map need not be monotone, so the reparametrized path may pause and
backtrack. -/
def reparam (γ : SittingPath I x y) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) : SittingPath I x y where
  toPath := γ.toPath.reparam φ hφ.continuous h₀ h₁
  contMDiff_toFun := γ.contMDiff.comp hφ
  eventually_toFun_eq_source :=
    (hφ.continuous.tendsto' 0 0 h₀).eventually γ.eventually_eq_source
  eventually_toFun_eq_target :=
    (hφ.continuous.tendsto' 1 1 h₁).eventually γ.eventually_eq_target

/-- The path underlying a reparametrization is Mathlib's reparametrized path. -/
@[simp]
theorem reparam_toPath (γ : SittingPath I x y) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) :
    (γ.reparam φ hφ h₀ h₁).toPath = γ.toPath.reparam φ hφ.continuous h₀ h₁ :=
  (rfl)

/-- Reparametrizing a path by the identity does not change it. -/
@[simp]
theorem reparam_id (γ : SittingPath I x y) : γ.reparam id contMDiff_id rfl rfl = γ :=
  toPath_injective (by rw [reparam_toPath, Path.reparam_id])

/-- The path with sitting instants obtained from a smooth path by reparametrization with the smooth
step `TauCeti.collaredSmoothTransitionMap`, which is constant near both ends. -/
def _root_.Path.toSittingPath (γ : Path x y) (hγ : ContMDiff (𝓡∂ 1) I ∞ γ) :
    SittingPath I x y where
  toPath := γ.reparam (collaredSmoothTransitionMap (n := ∞) le_rfl)
    (ContMDiffMap.contMDiff _).continuous
    (collaredSmoothTransitionMap_zero le_rfl) (collaredSmoothTransitionMap_one le_rfl)
  contMDiff_toFun := hγ.comp (ContMDiffMap.contMDiff _)
  eventually_toFun_eq_source := (collaredSmoothTransitionMap_eventually_eq_zero le_rfl).mono
    fun _ ht ↦ (congrArg γ ht).trans γ.source
  eventually_toFun_eq_target := (collaredSmoothTransitionMap_eventually_eq_one le_rfl).mono
    fun _ ht ↦ (congrArg γ ht).trans γ.target

/-- The path underlying `Path.toSittingPath` is the reparametrization by the smooth step. -/
@[simp]
theorem _root_.Path.toSittingPath_toPath (γ : Path x y) (hγ : ContMDiff (𝓡∂ 1) I ∞ γ) :
    (γ.toSittingPath hγ).toPath = γ.reparam (collaredSmoothTransitionMap (n := ∞) le_rfl)
      (ContMDiffMap.contMDiff _).continuous
      (collaredSmoothTransitionMap_zero le_rfl) (collaredSmoothTransitionMap_one le_rfl) :=
  (rfl)

/-- For a path which already has sitting instants, `Path.toSittingPath` is its reparametrization by
the smooth step. -/
theorem toSittingPath_eq_reparam (γ : SittingPath I x y) :
    γ.toPath.toSittingPath γ.contMDiff =
      γ.reparam (collaredSmoothTransitionMap (n := ∞) le_rfl) (ContMDiffMap.contMDiff _)
        (collaredSmoothTransitionMap_zero le_rfl) (collaredSmoothTransitionMap_one le_rfl) :=
  toPath_injective (by rw [Path.toSittingPath_toPath, reparam_toPath])

/-- The extension to the real line of the path obtained from a smooth path runs through that path
along the smooth step `TauCeti.collaredSmoothTransition`. -/
theorem _root_.Path.extend_toSittingPath (γ : Path x y) (hγ : ContMDiff (𝓡∂ 1) I ∞ γ) (u : ℝ) :
    (γ.toSittingPath hγ).toPath.extend u = γ.extend (collaredSmoothTransition u) := by
  rw [← coe_collaredSmoothTransitionUnit_eq, Path.extend_extends']
  rcases le_or_gt u 0 with h₀ | h₀
  · rw [Path.extend_of_le_zero _ h₀, collaredSmoothTransitionUnit_eq_zero_of_le (by linarith),
      γ.source]
  rcases le_or_gt 1 u with h₁ | h₁
  · rw [Path.extend_of_one_le _ h₁, collaredSmoothTransitionUnit_eq_one_of_ge (by linarith),
      γ.target]
  · rw [Path.extend_apply _ ⟨h₀.le, h₁.le⟩, Path.toSittingPath_toPath, Path.coe_reparam,
      Function.comp_apply, collaredSmoothTransitionMap_apply]

end SittingPath

end TauCeti
