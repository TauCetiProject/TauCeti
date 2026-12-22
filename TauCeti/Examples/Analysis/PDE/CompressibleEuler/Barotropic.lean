/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Checks for the barotropic Euler equations

* The field of density `1 + t` at rest is not a solution: `∂ₜ ρ = 1`, while `-ρ div v = 0`.
* The boost of the expanding flow `ρ = ρ₀ (1 + t)⁻ⁿ`, `v = x / (1 + t)` by a velocity `w` has
  velocity `(x - t w) / (1 + t) + w`, and is a solution.
* A boost must add `w` to the velocity: the expanding flow transported without this summand, with
  velocity `(x - t w) / (1 + t)`, has `Bv = -w / (1 + t)` although its pressure is spatially
  constant, so it is not a solution when `w ≠ 0`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler.Examples

variable {n : ℕ} {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (e : BarotropicEquationOfState)

/-- The field of density `1 + t` at rest is not a solution on any nonempty spacetime set. -/
theorem not_isSolution_one_add_time (hne : D.Nonempty) :
    ¬e.IsSolution D (fun q ↦ (1 + q.1, 0)) := by
  rintro h
  obtain ⟨q, hq⟩ := hne
  have hd : HasFDerivWithinAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 + q.1, (0 : EuclideanSpace ℝ (Fin n))))
      ((ContinuousLinearMap.fst ℝ ℝ _).prod 0) D q :=
    ((hasFDerivAt_fst (p := q)).const_add 1).hasFDerivWithinAt.prodMk
      (hasFDerivWithinAt_const 0 q D)
  have hm := h.mass q hq
  rw [hd.fderivWithin (h.uniqueDiffOn q hq)] at hm
  simp at hm

/-- The boost by `w` of the expanding flow, with velocity `(x - t w) / (1 + t) + w`, is a
solution. -/
theorem isSolution_boost_expandingFlow (w : EuclideanSpace ℝ (Fin n)) (hD : UniqueDiffOn ℝ D)
    {ρ₀ : ℝ} (hmem : ∀ q ∈ D, ρ₀ / (1 + q.1) ^ n ∈ e.domain) :
    e.IsSolution (galileanEquiv (.refl ℝ _) w 0 '' D)
      (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • (q.2 - q.1 • w) + w)) := by
  have hr (x : EuclideanSpace ℝ (Fin n)) : (LinearIsometryEquiv.refl ℝ _).symm x = x := rfl
  simpa [galileanEquiv_symm_apply_eq, hr] using
    (BarotropicEquationOfState.isSolution_galilean_iff (.refl ℝ _) w 0).2
      (BarotropicEquationOfState.isSolution_expandingFlow hD hmem)

/-- The expanding flow transported by a boost of velocity `w ≠ 0` without adding `w` to the
velocity is not a solution on any nonempty spacetime set. -/
theorem not_isSolution_expandingFlow_comp_boost {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    (hne : D.Nonempty) (ρ₀ : ℝ) :
    ¬e.IsSolution D (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • (q.2 - q.1 • w))) := by
  intro h
  obtain ⟨q, hq⟩ := hne
  -- The density is positive, so `1 + t ≠ 0`; `n` is positive because `w ≠ 0`.
  have hn : n ≠ 0 := by
    rintro rfl
    exact hw (Subsingleton.elim _ _)
  have h1 : 1 + q.1 ≠ 0 := fun h0 ↦ by simpa [h0, hn] using h.density_pos hq
  have hDq := h.uniqueDiffOn q hq
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hv := ((((hasDerivAt_id q.1).const_add 1).inv h1).hasFDerivAt.comp q hfst).smul
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub (hfst.smul_const w))
  -- The material derivative of the velocity is `-w / (1 + t)`.
  have hB : (fderivWithin ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • (q.2 - q.1 • w))) D q
        (1, (1 + q.1)⁻¹ • (q.2 - q.1 • w))).2 = -(1 + q.1)⁻¹ • w := by
    rw [← fderivWithin_snd_apply hDq (h.contDiffOn.differentiableOn one_ne_zero q hq),
      show fderivWithin ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (1 + q.1)⁻¹ • (q.2 - q.1 • w)) D q = _ from hv.hasFDerivWithinAt.fderivWithin hDq]
    simp only [id_eq, Function.comp_apply, Pi.inv_apply, Pi.sub_apply, add_apply, smul_apply,
      sub_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', one_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, neg_smul]
    match_scalars <;> field_simp <;> ring
  -- The pressure is spatially constant.
  have hP : fderivWithin ℝ (fun r : ℝ × EuclideanSpace ℝ (Fin n) ↦
      e.pressure (ρ₀ / (1 + r.1) ^ n)) D q (0, w) = 0 := by
    have hφ : DifferentiableAt ℝ (fun t ↦ e.pressure (ρ₀ / (1 + t) ^ n)) q.1 :=
      ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds
        (h.mem_domain q hq))).differentiableAt (by simp)).comp q.1
          (by fun_prop (disch := simp [h1]))
    rw [show fderivWithin ℝ (fun r : ℝ × EuclideanSpace ℝ (Fin n) ↦
      e.pressure (ρ₀ / (1 + r.1) ^ n)) D q = _ from
        (hφ.hasFDerivAt.comp q hfst).hasFDerivWithinAt.fderivWithin hDq]
    simp
  have hm := h.momentum q hq w
  dsimp only at hm
  rw [hB, hP, mul_zero, real_inner_smul_left, real_inner_self_eq_norm_sq] at hm
  simp [h1, hw] at hm

end TauCeti.CompressibleEuler.Examples
