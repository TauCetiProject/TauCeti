/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Dilatation.ACL
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Checks for the definition of Martio, Rickman and Väisälä

Checks for `TauCeti.isQuasiregularOn_iff_isACLpOn` and for the dilatations.

* The condition `1 ≤ K` is not a consequence of the others: a constant map is `ACLⁿ` and satisfies
  `‖f'‖ⁿ ≤ 0 · det f'` for `n ≥ 1` (`TauCeti.QuasiregularChecks.isACLpOn_const`,
  `TauCeti.QuasiregularChecks.norm_formalDeriv_const_pow_le`), but no map is `0`-quasiregular
  (`TauCeti.QuasiregularChecks.not_isQuasiregularOn_zero`).
* In dimension one, `t ↦ max 0 t` is `1`-quasiregular on `ℝ`
  (`TauCeti.QuasiregularChecks.isQuasiregularOn_posPart`): its formal derivative is `1` for `t > 0`
  and `0` for `t ≤ 0`, so `|f'| = f'` everywhere. All its dilatations are `1`.
-/

public section

open MeasureTheory Module Set TopologicalSpace

noncomputable section

namespace TauCeti.QuasiregularChecks

section Const

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n))

/-- A constant map is `ACLⁿ` on every open set. -/
theorem isACLpOn_const : IsACLpOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) n Ω :=
  contDiffOn_const.isACLpOn Ω.isOpen n

/-- A constant map satisfies the outer inequality with constant `0` in positive dimension. -/
theorem norm_formalDeriv_const_pow_le [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖formalDeriv (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x‖ ^ n ≤
      0 * LinearMap.det (formalDeriv (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  simp [NeZero.ne n]

/-- No map is `0`-quasiregular. -/
theorem not_isQuasiregularOn_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ IsQuasiregularOn 0 Ω f :=
  fun h ↦ zero_lt_one.not_ge h.one_le

end Const

section PosPart

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- The map `t ↦ max 0 t` of `ℝ`, on `EuclideanSpace ℝ (Fin 1)`. -/
def posPart (x : ℝ¹) : ℝ¹ := EuclideanSpace.single 0 (max 0 (x 0))

theorem posPart_apply (x : ℝ¹) : posPart x = EuclideanSpace.single 0 (max 0 (x 0)) := (rfl)

theorem lipschitzWith_posPart : LipschitzWith 1 posPart :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [posPart_apply, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs,
      max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (x 0) (y 0) 0

/-- For `t > 0` the formal derivative of `t ↦ max 0 t` is the identity. -/
theorem formalDeriv_posPart_of_pos {x : ℝ¹} (hx : 0 < x 0) :
    formalDeriv posPart x = ContinuousLinearMap.id ℝ ℝ¹ := by
  have h : posPart =ᶠ[nhds x] id := by
    filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun y : ℝ¹ ↦ y 0)).mem_nhds hx] with y hy
    have hy : 0 < y 0 := hy
    ext i
    fin_cases i
    simp [posPart_apply, max_eq_right hy.le]
  rw [h.formalDeriv_eq, formalDeriv_eq_fderiv differentiableAt_id, fderiv_id]

/-- For `t ≤ 0` the formal derivative of `t ↦ max 0 t` is `0`; at `t = 0` this is because the
derivative does not exist. -/
theorem formalDeriv_posPart_of_nonpos {x : ℝ¹} (hx : x 0 ≤ 0) : formalDeriv posPart x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · have h : posPart =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y : ℝ¹ ↦ y 0)
        continuous_const).mem_nhds hx] with y hy
      have hy : y 0 < 0 := hy
      simp [posPart_apply, max_eq_left hy.le]
    rw [h.formalDeriv_eq, formalDeriv_const, Pi.zero_apply]
  · refine EuclideanSpace.ext_continuousLinearMap_single fun i ↦ ?_
    rw [formalDeriv_apply_single, zero_apply]
    refine lineDeriv_zero_of_not_lineDifferentiableAt fun h ↦ ?_
    -- The first coordinate `t ↦ max 0 t` would be differentiable at `0`.
    have h0 : DifferentiableAt ℝ (fun t : ℝ ↦ max 0 t) 0 := by
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦
          (posPart (x + t • EuclideanSpace.single i 1)) 0) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp 0 h
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [posPart_apply, hx, hi] using h1
    refine not_differentiableAt_abs_zero ?_
    have h2 : (abs : ℝ → ℝ) = fun t ↦ 2 * max 0 t - t := by
      funext t
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, max_eq_right ht]; ring
      · rw [abs_of_nonpos ht, max_eq_left ht]; ring
    rw [h2]
    exact (h0.const_mul 2).sub differentiableAt_id

/-- **Check.** In dimension one, `t ↦ max 0 t` is `1`-quasiregular on `ℝ`: it is `ACL¹`, and its
formal derivative satisfies `|f'| = f'` everywhere. -/
theorem isQuasiregularOn_posPart : IsQuasiregularOn 1 ⊤ posPart := by
  refine isQuasiregularOn_iff_isACLpOn.2 ⟨le_rfl,
    lipschitzWith_posPart.locallyLipschitz.isACLpOn _ _, .of_forall fun x ↦ ?_⟩
  rcases lt_or_ge 0 (x 0) with hx | hx
  · rw [formalDeriv_posPart_of_pos hx]
    simp
  · rw [formalDeriv_posPart_of_nonpos hx]
    simp

/-- **Check.** The maximal dilatation of `t ↦ max 0 t` is `1`, and hence so are the other two. -/
theorem maximalDilatationOn_posPart : maximalDilatationOn ⊤ posPart = 1 :=
  maximalDilatationOn_eq_one_iff.2 isQuasiregularOn_posPart

end PosPart

end TauCeti.QuasiregularChecks
