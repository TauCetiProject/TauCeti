/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Derivation
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Calculus.FDeriv.Eigenfunction
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.Compact

/-!
# Exponential scaling and the kernel of a shifted line derivative

A smooth solution of `q = c Dᵥq` scales by `exp t` under translation by `t • (c • v)`.
A bound along a sequence tending to infinity on each such ray forces `q` to vanish.
In particular decay at both ends of every line in direction `v` suffices for either
sign of the coefficient.
-/

public section

open Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel of `1 - c Dᵥ` consists of sources with exponential scaling along
the direction `c • v`. Changing the sign of `c` gives the kernel of the original shift. -/
theorem sub_smul_lineDerivation_eq_zero_iff (v : E) (c : ℝ)
    (q : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    q - c • lineDerivation ℝ v q = 0 ↔
      ∀ p (t : ℝ), q (p + t • (c • v)) = Real.exp t * q p := by
  have hq : Differentiable ℝ q := q.contMDiff.contDiff.differentiable (by simp)
  have he := hq.fderiv_apply_eq_smul_iff (c • v) 1
  simp only [map_smul, one_mul, smul_eq_mul] at he
  rw [sub_eq_zero, ← he]
  constructor
  · intro h p
    simpa using (DFunLike.congr_fun h p).symm
  · intro h
    exact ContMDiffMap.ext fun p ↦ by simpa using (h p).symm

/-- If the norm of `q` returns below a bound arbitrarily far along each ray in
direction `c • v`, then `q - c Dᵥq = 0` exactly when `q = 0`. The bound may vary
with the ray. -/
theorem sub_smul_lineDerivation_eq_zero_iff_of_frequently_le (v : E) (c : ℝ)
    (q : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    (hb : ∀ p, ∃ C : ℝ, ∃ᶠ t : ℝ in atTop, ‖q (p + t • (c • v))‖ ≤ C) :
    q - c • lineDerivation ℝ v q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hq : Differentiable ℝ q := q.contMDiff.contDiff.differentiable (by simp)
    have hd : ∀ p, fderiv ℝ q p (c • v) = (1 : ℝ) • q p := by
      intro p
      simpa using (DFunLike.congr_fun (sub_eq_zero.mp h) p).symm
    have hz := hq.eq_zero_of_fderiv_apply_eq_smul_of_frequently_le zero_lt_one hd hb
    exact ContMDiffMap.ext fun p ↦ congrFun hz p
  · rintro rfl
    simp

/-- Decay at both ends excludes a nonzero solution of `q = c Dᵥq` for either sign
of the coefficient. Only nonzero coefficients need a decay condition. -/
theorem sub_smul_lineDerivation_eq_zero_iff_of_tendsto (v : E) (c : ℝ)
    (q : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    (h : c ≠ 0 → ∀ p, Tendsto (fun t : ℝ ↦ q (p + t • v)) (cocompact ℝ) (𝓝 0)) :
    q - c • lineDerivation ℝ v q = 0 ↔ q = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  apply sub_smul_lineDerivation_eq_zero_iff_of_frequently_le
  intro p
  have ht : Tendsto (fun t : ℝ ↦ t * c) atTop (cocompact ℝ) :=
    (tendsto_cocompact_mul_right₀ hc).mono_left atTop_le_cocompact
  have hq : Tendsto (fun t : ℝ ↦ q (p + t • (c • v))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_smul] using (h hc p).comp ht
  exact ⟨1, ((hq.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))).mono
    fun _ ht ↦ ht.le).frequently⟩

end TauCeti
