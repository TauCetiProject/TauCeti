/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Function.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.SoundCone
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.LinearAlgebra.Prod

/-!
# The frame of an acoustical function

On a sound front the time-normalized generator `L` is tangent to the front and the spatial
transversal `T` differentiates its label `u` at unit rate. The material direction `B` is
orthogonal to `T`, as shown by `Acoustical.acousticalForm_material_transversal`.
The inverse foliation density `μ`
relates the generator to the metric dual of the differential by `g(L, ·) = −μ du`.

We use the differential within the given domain, so these identities also apply on the
initial slice of a slab. The pairings with arbitrary vectors give the metric in the
splitting along `L`, `T` and the tangent space to a simultaneous level of `t` and `u`.

The conventions follow D. Christodoulou and S. Miao, *Compressible Flow and Euler's
Equations*, §2.1, and T.-W. Luo and P. Yu, *On the stability of multi-dimensional
rarefaction waves I*, §2.1.
-/

noncomputable section

open InnerProductSpace LinearMap.BilinForm NormedSpace
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public section

namespace Acoustical

variable (F : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (p : ℝ × E)

/-- The inverse foliation density `μ = c κ` for the sound-cone field `F = (c, v)`. -/
def mu : ℝ := (F p).1 * frontSpacing W u p

theorem mu_def : mu F W u p = (F p).1 * frontSpacing W u p := (rfl)

variable {F W u} in
/-- On a set of unique differentiability, the density `μ = c κ` is `C^n` for a `C^n` field and a
`C^(n+1)` function without critical points in space. -/
theorem contDiffOn_mu [CompleteSpace E] {n : WithTop ℕ∞} (hW : UniqueDiffOn ℝ W)
    (hF : ContDiffOn ℝ n F W) (hu : ContDiffOn ℝ (n + 1) u W)
    (hd : ∀ p ∈ W, (fderivWithin ℝ u W p).comp (.inr ℝ ℝ E) ≠ 0) : ContDiffOn ℝ n (mu F W u) W :=
  (hF.fst.mul (contDiffOn_frontSpacing hW hu hd)).congr fun p _ ↦ mu_def F W u p

section Complete

variable [CompleteSpace E]

/-- The spatial unit normal pointing toward increasing `u` at regular points. -/
def normal : E :=
  NormedSpace.normalize ((toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (.inr ℝ ℝ E)))

theorem normal_def : normal W u p =
    NormedSpace.normalize ((toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (.inr ℝ ℝ E))) := (rfl)

/-- The spatial velocity of the generator is the fluid velocity minus the sound speed
times the normalized spatial gradient. The normalized gradient has unit norm
where the spatial differential is nonzero and is zero otherwise. -/
@[simp] theorem nullGenerator_snd :
    (nullGenerator F W u p).2 = (F p).2 - (F p).1 • normal W u p := by
  rw [nullGenerator_def, normal_def, NormedSpace.normalize, smul_smul]

/-- The spatial transversal `T = κ T̂`, viewed as a spacetime vector. -/
def transversal : ℝ × E := (0, frontSpacing W u p • normal W u p)

theorem transversal_def : transversal W u p = (0, frontSpacing W u p • normal W u p) := (rfl)

@[simp] theorem transversal_fst : (transversal W u p).1 = 0 := (rfl)

@[simp] theorem transversal_snd : (transversal W u p).2 = frontSpacing W u p • normal W u p := (rfl)

/-- The normal represents the spatial differential scaled by `κ`. -/
theorem inner_normal (x : E) :
    ⟪normal W u p, x⟫ = frontSpacing W u p * fderivWithin ℝ u W p (0, x) := by
  rw [normal_def, NormedSpace.normalize, real_inner_smul_left, LinearIsometryEquiv.norm_map,
    inner_toDual_symm_comp_inr, frontSpacing_def]

end Complete

variable {F : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ} {p : ℝ × E}

section Regular

variable (hd : (fderivWithin ℝ u W p).comp (.inr ℝ ℝ E) ≠ 0)

include hd

theorem mu_pos (hc : 0 < (F p).1) : 0 < mu F W u p := by
  rw [mu_def]
  exact mul_pos hc (frontSpacing_pos hd)

/-- The density `μ = c κ` vanishes only with the sound speed, at a point where the spatial
differential is nonzero. -/
theorem mu_ne_zero (hc : (F p).1 ≠ 0) : mu F W u p ≠ 0 := by
  rw [mu_def]
  exact mul_ne_zero hc (frontSpacing_pos hd).ne'

section Complete

variable [CompleteSpace E]

@[simp] theorem norm_normal : ‖normal W u p‖ = 1 := by
  rw [normal_def, norm_normalize_eq_one_iff]
  exact (map_ne_zero_iff _ (toDual ℝ E).symm.injective).mpr hd

/-- The transversal is normalized by `T u = 1`. -/
@[simp] theorem fderivWithin_transversal : fderivWithin ℝ u W p (transversal W u p) = 1 := by
  have h := inner_normal W u p (normal W u p)
  rw [real_inner_self_eq_norm_sq, norm_normal hd, one_pow] at h
  rw [transversal_def, h, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero]

/-- The generator is null, including at a point of zero sound speed. -/
theorem isNull_nullGenerator :
    (acousticalForm (innerₗ E) (F p).1 (F p).2).IsNull (nullGenerator F W u p) := by
  rw [← @Prod.mk.eta _ _ (nullGenerator F W u p), nullGenerator_fst,
    isNull_acousticalForm_mk_one_iff]
  simp [real_inner_smul_right, norm_normal hd, sq]

end Complete

end Regular

variable [CompleteSpace E]

/-- The material direction is orthogonal to the spatial transversal, `g(B, T) = 0`,
even when the spatial differential vanishes. -/
theorem acousticalForm_material_transversal :
    acousticalForm (innerₗ E) (F p).1 (F p).2 (1, (F p).2) (transversal W u p) = 0 := by
  simp

/-- The generator and transversal satisfy `g(L, T) = −μ` without the eikonal equation,
even when the spatial differential vanishes and hence `κ = 0`. -/
theorem acousticalForm_nullGenerator_transversal :
    acousticalForm (innerₗ E) (F p).1 (F p).2 (nullGenerator F W u p) (transversal W u p) =
      -mu F W u p := by
  by_cases hd : (fderivWithin ℝ u W p).comp (.inr ℝ ℝ E) = 0
  · simp [mu_def, frontSpacing_def, hd]
  · simp [norm_normal hd, mu_def, mul_comm]

/-- The squared length of the transversal is `g(T, T) = κ²` without the eikonal equation,
even when the spatial differential vanishes and hence `κ = 0`. -/
theorem acousticalForm_transversal_self :
    acousticalForm (innerₗ E) (F p).1 (F p).2 (transversal W u p) (transversal W u p) =
      frontSpacing W u p ^ 2 := by
  by_cases hd : (fderivWithin ℝ u W p).comp (.inr ℝ ℝ E) = 0
  · simp [frontSpacing_def, hd]
  · simp [norm_normal hd, sq]

end Acoustical

open Acoustical

namespace IsAcousticalFunction

variable {F : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ} {p : ℝ × E}
  (hu : IsAcousticalFunction F W u) (hp : p ∈ W)

include hu hp

section Complete

variable [CompleteSpace E]

/-- The transversal differentiates the acoustical function at unit rate. -/
theorem fderivWithin_transversal : fderivWithin ℝ u W p (transversal W u p) = 1 :=
  Acoustical.fderivWithin_transversal (hu.fderivWithin_comp_inr_ne_zero p hp)

/-- The normal component of spatial velocity relative to the fluid. -/
theorem inner_normal_sub_smul (X : ℝ × E) :
    ⟪normal W u p, X.2 - X.1 • (F p).2⟫ =
      frontSpacing W u p * fderivWithin ℝ u W p X - (F p).1 * X.1 := by
  rw [inner_normal, LinearMap.map_eq_fst_smul_add (fderivWithin ℝ u W p) (F p).2 X,
    hu.fderivWithin_apply_eq p hp, smul_eq_mul, frontSpacing_def]
  have h := norm_ne_zero_iff.mpr (hu.fderivWithin_comp_inr_ne_zero p hp)
  field_simp
  ring

/-- The metric covector of `L` is `−μ du`. -/
theorem acousticalForm_nullGenerator (X : ℝ × E) :
    acousticalForm (innerₗ E) (F p).1 (F p).2 (nullGenerator F W u p) X =
      -mu F W u p * fderivWithin ℝ u W p X := by
  simp [hu.inner_normal_sub_smul hp, mu_def]
  ring

/-- The metric covector of `T` is `κ² du − μ dt`, so `T` is orthogonal to the sections. -/
theorem acousticalForm_transversal (X : ℝ × E) :
    acousticalForm (innerₗ E) (F p).1 (F p).2 (transversal W u p) X =
      frontSpacing W u p ^ 2 * fderivWithin ℝ u W p X - mu F W u p * X.1 := by
  simp [hu.inner_normal_sub_smul hp, mu_def]
  ring

/-- Removing the `L` and `T` components leaves a vector tangent to the section
`{t = const, u = const}`. -/
theorem sub_smul_nullGenerator_sub_smul_transversal (X : ℝ × E) :
    let Y := X - X.1 • nullGenerator F W u p - fderivWithin ℝ u W p X • transversal W u p
    Y.1 = 0 ∧ fderivWithin ℝ u W p Y = 0 := by
  simp [hu, hp, hu.fderivWithin_transversal hp]

/-- The metric in the splitting into generator, transversal and section directions.
The last term is the induced spatial metric on the section. In transported angular
coordinates the section component has coefficients `dϑᴬ + Ξᴬ du` when `T = ∂ᵤ − Ξᴬ ∂ϑᴬ`. -/
theorem acousticalForm_eq_frame (X Y : ℝ × E) :
    let du := fderivWithin ℝ u W p
    let S := fun Z : ℝ × E ↦ Z - Z.1 • nullGenerator F W u p - du Z • transversal W u p
    acousticalForm (innerₗ E) (F p).1 (F p).2 X Y =
      -mu F W u p * (X.1 * du Y + du X * Y.1) +
        frontSpacing W u p ^ 2 * du X * du Y + ⟪(S X).2, (S Y).2⟫ := by
  intro du S
  let g := acousticalForm (innerₗ E) (F p).1 (F p).2
  have hs : g.IsSymm := isSymm_acousticalForm_iff.mpr TauCeti.isSymm_innerₗ
  have hsplit (A B : ℝ × E) :
      g (S A) B = g A B - A.1 * (-mu F W u p * du B) -
        du A * (frontSpacing W u p ^ 2 * du B - mu F W u p * B.1) := by
    simp only [S, g, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hu.acousticalForm_nullGenerator hp, hu.acousticalForm_transversal hp, du]
  obtain ⟨hx, hux⟩ : (S X).1 = 0 ∧ du (S X) = 0 :=
    hu.sub_smul_nullGenerator_sub_smul_transversal hp X
  have hy : (S Y).1 = 0 := (hu.sub_smul_nullGenerator_sub_smul_transversal hp Y).1
  have hind : g (S X) (S Y) = ⟪(S X).2, (S Y).2⟫ := by
    simp [g, hx, hy]
  rw [← hind, hs.eq (S X) (S Y), hsplit, hx, hux, hs.eq Y (S X), hsplit]
  ring

/-- A tangent vector to a sound front has zero metric square precisely along the
generator. In particular `L` is the unique null tangent with time component one. -/
theorem acousticalForm_self_eq_zero_iff_of_fderivWithin_eq_zero {X : ℝ × E}
    (hX : fderivWithin ℝ u W p X = 0) :
    acousticalForm (innerₗ E) (F p).1 (F p).2 X X = 0 ↔
      X = X.1 • nullGenerator F W u p := by
  rw [hu.acousticalForm_eq_frame hp]
  simp only [hX, zero_smul, sub_zero, mul_zero, zero_mul, add_zero, zero_add,
    inner_self_eq_zero, Prod.snd_sub, Prod.smul_snd, sub_eq_zero]
  exact ⟨fun h ↦ Prod.ext (by simp) h, fun h ↦ congrArg Prod.snd h⟩

end Complete

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- At nonzero sound speed, the lifted normal `−g⁻¹(du)` is `μ⁻¹ L`. -/
theorem neg_toDual_symm_fderivWithin (hc : (F p).1 ≠ 0) :
    -((acousticalForm (innerₗ E) (F p).1 (F p).2).toDual
      (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc)).symm
        (fderivWithin ℝ u W p).toLinearMap =
      (mu F W u p)⁻¹ • nullGenerator F W u p := by
  have hm := mu_ne_zero (hu.fderivWithin_comp_inr_ne_zero p hp) hc
  apply ((acousticalForm (innerₗ E) (F p).1 (F p).2).toDual
    (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc)).injective
  rw [map_neg, LinearEquiv.apply_symm_apply, map_smul]
  refine LinearMap.ext fun X ↦ ?_
  rw [LinearMap.neg_apply, LinearMap.smul_apply, toDual_def, hu.acousticalForm_nullGenerator hp,
    ContinuousLinearMap.coe_coe, smul_eq_mul]
  field_simp

/-- The inverse metric recovers the inverse foliation density from `g⁻¹(dt, du) = −1/μ`. -/
theorem dualForm_fst_fderivWithin (hc : (F p).1 ≠ 0) :
    (acousticalForm (innerₗ E) (F p).1 (F p).2).dualForm
      (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc)
        (LinearMap.fst ℝ ℝ E) (fderivWithin ℝ u W p).toLinearMap =
      -(mu F W u p)⁻¹ := by
  rw [dualForm_apply_eq, neg_eq_iff_eq_neg.mp (hu.neg_toDual_symm_fderivWithin hp hc)]
  simp

/-- The differential is null for the inverse metric whenever the latter exists. -/
theorem isNull_fderivWithin (hc : (F p).1 ≠ 0) :
    ((acousticalForm (innerₗ E) (F p).1 (F p).2).dualForm
      (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc)).IsNull
        (fderivWithin ℝ u W p).toLinearMap := by
  rw [isNull_iff, dualForm_apply_eq,
    neg_eq_iff_eq_neg.mp (hu.neg_toDual_symm_fderivWithin hp hc)]
  constructor
  · simp [hu, hp]
  · intro h
    have := LinearMap.congr_fun h (transversal W u p)
    simp [hu.fderivWithin_transversal hp] at this

end FiniteDimensional

end IsAcousticalFunction

end

end TauCeti.CompressibleEuler
