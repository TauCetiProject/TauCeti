/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The plane-symmetric centered rarefaction wave

Fix a polytropic pressure `P = k ρ ^ γ` at a constant entropy `s₀`, a unit direction `ν` of `ℝⁿ`
and a constant right state of sound speed `c_r` and velocity `v_r ν`. With the Riemann invariant
`w_r = c_r / (γ - 1) - v_r / 2` of the right state and the similarity variable `ξ = ⟪ν, x⟫ / t`,
the *plane-symmetric centered rarefaction wave* is the self-similar field

    c = ((γ - 1) / (γ + 1)) (ξ + 2 w_r),    v = (2 c / (γ - 1) - 2 w_r) ν,    s = s₀,

with density `ρ = (c ^ 2 / (k γ)) ^ (1 / (γ - 1))`, so that `c` is its sound speed. Along every
ray `ξ = const` the sound speed and velocity are constant, and `⟪v, ν⟫ + c = ξ`, so the rays are
the sound fronts of the wave: the fan of characteristics issuing from the edge
`{t = 0, ⟪ν, x⟫ = 0}`.
On the ray `ξ = v_r + c_r` the wave takes the values of the right state.

The main results are:

* `TauCeti.CompressibleEuler.EquationOfState.isSolution_planeRarefaction_of_ne_zero`: the wave is
  a classical solution of the compressible Euler system on every set of unique differentiability
  avoiding `t = 0` on which `c` does not vanish (for `t < 0` this is the converging compression
  fan, and where `c < 0` a fan of the other family);
* `TauCeti.CompressibleEuler.EquationOfState.isSolution_planeRarefaction`: for `γ > 1` it is a
  classical solution on the wedge `{0 < t < t*, (v_r + c_r - u*) t ≤ ⟪ν, x⟫ ≤ (v_r + c_r) t}` for
  every `0 < u* < v_r + c_r + 2 w_r`, the tail `u* = v_r + c_r + 2 w_r` being the vacuum `c = 0`;
* `TauCeti.CompressibleEuler.EquationOfState.soundSpeed_planeRarefaction`: the sound speed of the
  state of the wave is `|c|`;
* `TauCeti.CompressibleEuler.planeRarefaction_snd_fst_eq_sub_smul`: the velocity is
  `(ξ - c) ν`, so that `ξ` is the characteristic speed `⟪v, ν⟫ + c`;
* `TauCeti.CompressibleEuler.planeRarefaction_of_inner_eq`: on the ray `ξ = v_r + c_r` the wave is
  the right state.

These are the plane-symmetric centered rarefaction waves of Tian-Wen Luo and Pin Yu, *On the
stability of multi-dimensional rarefaction waves I: the energy estimates*, Ann. of Math. 202
(2025), §1 (arXiv:2302.09714), whose Definition 2.13 in part *II: existence of solutions and
applications to the Riemann problem* (arXiv:2305.06308) defines the centered rarefaction waves
that this wave exemplifies.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

/-- The sound speed `c = ((γ - 1) / (γ + 1)) (⟪ν, x⟫ / t + 2 w_r)` of the plane-symmetric centered
rarefaction wave in the direction `ν` connected to the right state of sound speed `c_r` and velocity
`v_r ν`, where `w_r = c_r / (γ - 1) - v_r / 2`. -/
noncomputable def planeRarefactionSoundSpeed (γ c_r v_r : ℝ) (ν : EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (γ - 1) / (γ + 1) * (⟪ν, q.2⟫ / q.1 + 2 * (c_r / (γ - 1) - v_r / 2))

/-- The sound speed of the wave as a function of the similarity variable `⟪ν, x⟫ / t`. -/
theorem planeRarefactionSoundSpeed_def (γ c_r v_r : ℝ) (ν : EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    planeRarefactionSoundSpeed γ c_r v_r ν q =
      (γ - 1) / (γ + 1) * (⟪ν, q.2⟫ / q.1 + 2 * (c_r / (γ - 1) - v_r / 2)) := (rfl)

/-- The plane-symmetric centered rarefaction wave of the polytropic law `P = k ρ ^ γ` at entropy
`s₀`, in the unit direction `ν`, connected to the right state of sound speed `c_r` and velocity
`v_r ν`. With `c = planeRarefactionSoundSpeed γ c_r v_r ν` and `w_r = c_r / (γ - 1) - v_r / 2`,
the density is `(c ^ 2 / (k γ)) ^ (1 / (γ - 1))`, the velocity `(2 c / (γ - 1) - 2 w_r) ν` and the
entropy `s₀`. -/
noncomputable def planeRarefaction (k γ c_r v_r s₀ : ℝ) (ν : EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  ((planeRarefactionSoundSpeed γ c_r v_r ν q ^ 2 / (k * γ)) ^ (γ - 1)⁻¹,
    (2 * planeRarefactionSoundSpeed γ c_r v_r ν q / (γ - 1) - 2 * (c_r / (γ - 1) - v_r / 2)) • ν,
    s₀)

section Components

variable (k γ c_r v_r s₀ : ℝ) (ν : EuclideanSpace ℝ (Fin n)) (q : ℝ × EuclideanSpace ℝ (Fin n))

/-- The density of the wave is `(c ^ 2 / (k γ)) ^ (1 / (γ - 1))`. -/
@[simp]
theorem planeRarefaction_fst :
    (planeRarefaction k γ c_r v_r s₀ ν q).1 =
      (planeRarefactionSoundSpeed γ c_r v_r ν q ^ 2 / (k * γ)) ^ (γ - 1)⁻¹ := (rfl)

/-- The velocity of the wave is `(2 c / (γ - 1) - 2 w_r) ν`. -/
@[simp]
theorem planeRarefaction_snd_fst :
    (planeRarefaction k γ c_r v_r s₀ ν q).2.1 =
      (2 * planeRarefactionSoundSpeed γ c_r v_r ν q / (γ - 1) -
        2 * (c_r / (γ - 1) - v_r / 2)) • ν := (rfl)

/-- The entropy of the wave is the constant `s₀`. -/
@[simp]
theorem planeRarefaction_snd_snd : (planeRarefaction k γ c_r v_r s₀ ν q).2.2 = s₀ := (rfl)

end Components

variable {k γ c_r v_r s₀ : ℝ} {ν : EuclideanSpace ℝ (Fin n)} {q : ℝ × EuclideanSpace ℝ (Fin n)}

/-- A nonvanishing sound speed forces `γ ≠ 1` and `γ ≠ -1`: otherwise the factor
`(γ - 1) / (γ + 1)` vanishes. -/
private theorem ne_of_planeRarefactionSoundSpeed_ne_zero
    (hc : planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) : γ - 1 ≠ 0 ∧ γ + 1 ≠ 0 := by
  rw [planeRarefactionSoundSpeed_def] at hc
  constructor <;> intro h <;> simp [h] at hc

/-- The velocity of the wave is `(ξ - c) ν` for `ξ = ⟪ν, x⟫ / t`: the characteristic speed
`⟪v, ν⟫ + c` of the wave along `ν` is the similarity variable. -/
theorem planeRarefaction_snd_fst_eq_sub_smul (hγ : γ ≠ 1) (hγ' : γ ≠ -1) :
    (planeRarefaction k γ c_r v_r s₀ ν q).2.1 =
      (⟪ν, q.2⟫ / q.1 - planeRarefactionSoundSpeed γ c_r v_r ν q) • ν := by
  have h1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have h2 : γ + 1 ≠ 0 := fun h ↦ hγ' (by linarith)
  rw [planeRarefaction_snd_fst, planeRarefactionSoundSpeed_def]
  congr 1
  field_simp
  ring

/-- On the ray `⟪ν, x⟫ = (v_r + c_r) t` the sound speed of the wave is that of the right state. -/
theorem planeRarefactionSoundSpeed_of_inner_eq (hγ : γ ≠ 1) (hγ' : γ ≠ -1) (ht : q.1 ≠ 0)
    (hq : ⟪ν, q.2⟫ = (v_r + c_r) * q.1) : planeRarefactionSoundSpeed γ c_r v_r ν q = c_r := by
  have h1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have h2 : γ + 1 ≠ 0 := fun h ↦ hγ' (by linarith)
  rw [planeRarefactionSoundSpeed_def, hq, mul_div_cancel_right₀ _ ht]
  field_simp
  ring

/-- For `γ > 1` and `u* < v_r + c_r + 2 w_r`, where `w_r = c_r / (γ - 1) - v_r / 2`, the sound
speed of the wave is positive at every point with `t > 0` and `(v_r + c_r - u*) t ≤ ⟪ν, x⟫`. -/
theorem planeRarefactionSoundSpeed_pos (hγ : 1 < γ) {ustar : ℝ}
    (hustar : ustar < v_r + c_r + 2 * (c_r / (γ - 1) - v_r / 2)) (ht : 0 < q.1)
    (hq : (v_r + c_r - ustar) * q.1 ≤ ⟪ν, q.2⟫) : 0 < planeRarefactionSoundSpeed γ c_r v_r ν q := by
  have hξ : v_r + c_r - ustar ≤ ⟪ν, q.2⟫ / q.1 := (le_div_iff₀ ht).2 hq
  rw [planeRarefactionSoundSpeed_def]
  exact mul_pos (div_pos (by linarith) (by linarith)) (by linarith)

/-- On the ray `⟪ν, x⟫ = (v_r + c_r) t` the wave takes the values of the right state: sound speed
`c_r`, velocity `v_r ν` and entropy `s₀`. -/
theorem planeRarefaction_of_inner_eq (hγ : γ ≠ 1) (hγ' : γ ≠ -1) (ht : q.1 ≠ 0)
    (hq : ⟪ν, q.2⟫ = (v_r + c_r) * q.1) :
    planeRarefaction k γ c_r v_r s₀ ν q = ((c_r ^ 2 / (k * γ)) ^ (γ - 1)⁻¹, v_r • ν, s₀) := by
  have h1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  ext1
  · rw [planeRarefaction_fst, planeRarefactionSoundSpeed_of_inner_eq hγ hγ' ht hq]
  ext1
  · rw [planeRarefaction_snd_fst, planeRarefactionSoundSpeed_of_inner_eq hγ hγ' ht hq]
    congr 1
    field_simp
    ring
  · rfl

/-- The similarity variable `ξ = ⟪ν, x⟫ / t` has derivative `(⟪ν, y⟫ - ξ τ) / t` along `(τ, y)`. -/
private theorem hasFDerivAt_similarity (ν : EuclideanSpace ℝ (Fin n)) (ht : q.1 ≠ 0) :
    ∃ L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ,
      HasFDerivAt (fun r : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪ν, r.2⟫ / r.1) L q ∧
        ∀ y, L y = (⟪ν, y.2⟫ - ⟪ν, q.2⟫ / q.1 * y.1) / q.1 := by
  have h := ((innerSL ℝ ν).hasFDerivAt.comp q hasFDerivAt_snd).mul
    ((hasDerivAt_inv ht).comp_hasFDerivAt q hasFDerivAt_fst)
  refine ⟨_, h.congr_of_eventuallyEq (.of_forall fun r ↦ by simp [div_eq_mul_inv]), fun y ↦ ?_⟩
  simp only [Function.comp_apply, innerSL_apply_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', smul_eq_mul]
  field_simp
  ring

/-- The wave is `C¹` near every point off `t = 0` at which its sound speed does not vanish. -/
private theorem contDiffAt_planeRarefaction (hkγ : 0 < k * γ) (ht : q.1 ≠ 0)
    (hc : planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) :
    ContDiffAt ℝ 1 (planeRarefaction k γ c_r v_r s₀ ν) q := by
  have hcq : ContDiffAt ℝ 1 (planeRarefactionSoundSpeed γ c_r v_r ν) q :=
    contDiffAt_const.mul
      (((ContDiffAt.inner ℝ contDiffAt_const contDiffAt_snd).div contDiffAt_fst ht).add
        contDiffAt_const)
  exact (((hcq.pow 2).div_const _).rpow_const_of_ne (by positivity)).prodMk
    ((((contDiffAt_const.mul hcq).div_const _).sub contDiffAt_const).smul contDiffAt_const
      |>.prodMk contDiffAt_const)

/-- The derivative of the wave at a point off `t = 0` with nonzero sound speed `c` and density
`ρ`: along a spacetime vector `y` it is `L y • (β ρ / c, β ν, 0)` with `β = 2 / (γ + 1)`, where
`L y` is the derivative of the similarity variable along `y`. -/
private theorem hasFDerivAt_planeRarefaction (hkγ : 0 < k * γ) (ht : q.1 ≠ 0)
    (hc : planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) :
    ∃ L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ,
      (∀ y, L y = (⟪ν, y.2⟫ - ⟪ν, q.2⟫ / q.1 * y.1) / q.1) ∧
      HasFDerivAt (planeRarefaction k γ c_r v_r s₀ ν)
        (L.smulRight (2 / (γ + 1) * (planeRarefaction k γ c_r v_r s₀ ν q).1 /
          planeRarefactionSoundSpeed γ c_r v_r ν q, (2 / (γ + 1)) • ν, (0 : ℝ))) q := by
  obtain ⟨h1, h2⟩ := ne_of_planeRarefactionSoundSpeed_ne_zero hc
  obtain ⟨hk, hγ⟩ := mul_ne_zero_iff.1 hkγ.ne'
  obtain ⟨L, hL, hLy⟩ := hasFDerivAt_similarity ν ht
  refine ⟨L, hLy, ?_⟩
  set w := c_r / (γ - 1) - v_r / 2 with hw
  set c := planeRarefactionSoundSpeed γ c_r v_r ν q with hcdef
  -- The wave is a function of the similarity variable alone.
  have hcξ : c = (γ - 1) / (γ + 1) * (⟪ν, q.2⟫ / q.1 + 2 * w) := by
    rw [hcdef, planeRarefactionSoundSpeed_def, hw]
  have hC : HasDerivAt (fun x ↦ (γ - 1) / (γ + 1) * (x + 2 * w)) ((γ - 1) / (γ + 1))
      (⟪ν, q.2⟫ / q.1) := by
    simpa using ((hasDerivAt_id _).add_const (2 * w)).const_mul ((γ - 1) / (γ + 1))
  have hX := (hC.fun_pow 2).div_const (k * γ)
  have hρ := hX.rpow_const (p := (γ - 1)⁻¹) (Or.inl (by rw [← hcξ]; positivity))
  have hv := (((hC.const_mul 2).div_const (γ - 1)).sub_const (2 * w)).smul_const ν
  have hF := (hρ.prodMk (hv.prodMk (hasDerivAt_const _ s₀))).hasFDerivAt.comp q hL
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun y ↦ Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Prod.smul_fst, smul_eq_mul, planeRarefaction_fst,
      ← hcdef, ← hcξ]
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
    ring
  · simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Prod.smul_snd, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

/-- The derivative within a set of unique differentiability of the wave at a point off `t = 0`
with nonzero sound speed `c` and density `ρ`: along `y = (τ, z)` it is
`((⟪ν, z⟫ - ξ τ) / t) • (β ρ / c, β ν, 0)` with `β = 2 / (γ + 1)` and `ξ = ⟪ν, x⟫ / t`. -/
private theorem fderivWithin_planeRarefaction (hkγ : 0 < k * γ)
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hD : UniqueDiffWithinAt ℝ D q) (ht : q.1 ≠ 0)
    (hc : planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (planeRarefaction k γ c_r v_r s₀ ν) D q y =
      ((⟪ν, y.2⟫ - ⟪ν, q.2⟫ / q.1 * y.1) / q.1) •
        (2 / (γ + 1) * (planeRarefaction k γ c_r v_r s₀ ν q).1 /
          planeRarefactionSoundSpeed γ c_r v_r ν q, (2 / (γ + 1)) • ν, (0 : ℝ)) := by
  obtain ⟨L, hLy, hU⟩ := hasFDerivAt_planeRarefaction (s₀ := s₀) hkγ ht hc
  rw [hU.hasFDerivWithinAt.fderivWithin hD, ContinuousLinearMap.smulRight_apply, hLy]

namespace EquationOfState

variable {e : EquationOfState}

/-- At a point where the sound speed `c` of the wave does not vanish, the density derivative of
the pressure at the state of the wave is `c ^ 2`. -/
private theorem densityDerivative_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ)
    (hc : planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) :
    e.densityDerivative ((planeRarefaction k γ c_r v_r s₀ ν q).1, s₀) =
      planeRarefactionSoundSpeed γ c_r v_r ν q ^ 2 := by
  obtain ⟨h1, -⟩ := ne_of_planeRarefactionSoundSpeed_ne_zero hc
  have hkγ := e.mul_pos_of_pressure_eq hdom hP
  rw [e.densityDerivative_of_pressure_eq hP (by rw [planeRarefaction_fst]; positivity),
    planeRarefaction_fst, Real.rpow_inv_rpow (by positivity) h1, mul_div_cancel₀ _ hkγ.ne']

/-- **The sound speed of the plane rarefaction wave.** For a pressure law `k ρ ^ γ` at entropy
`s₀` with every positive density admissible, at every point where `c` does not vanish the sound
speed of the state of the wave is `|c|`; it is `c` where `c > 0`. -/
theorem soundSpeed_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ)
    (hc : planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) :
    e.soundSpeed ((planeRarefaction k γ c_r v_r s₀ ν q).1,
        (planeRarefaction k γ c_r v_r s₀ ν q).2.2) =
      |planeRarefactionSoundSpeed γ c_r v_r ν q| := by
  rw [soundSpeed_def, planeRarefaction_snd_snd, densityDerivative_planeRarefaction hdom hP hc,
    Real.sqrt_sq_eq_abs]

/-- Along the wave, at a point off `t = 0` where `c` does not vanish, the differential of the
pressure is `c ^ 2` times the differential of the density. -/
private theorem fderivWithin_pressure_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hD : UniqueDiffWithinAt ℝ D q) (ht : q.1 ≠ 0)
    (hc : planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ e.pressure ((planeRarefaction k γ c_r v_r s₀ ν r).1,
        (planeRarefaction k γ c_r v_r s₀ ν r).2.2)) D q y =
      (fderivWithin ℝ (planeRarefaction k γ c_r v_r s₀ ν) D q y).1 *
        planeRarefactionSoundSpeed γ c_r v_r ν q ^ 2 := by
  have hkγ := e.mul_pos_of_pressure_eq hdom hP
  have hz := hdom _ (show 0 < (planeRarefaction k γ c_r v_r s₀ ν q).1 by
    rw [planeRarefaction_fst]; positivity)
  have hU := ((contDiffAt_planeRarefaction (s₀ := s₀) hkγ ht hc).differentiableAt
    one_ne_zero).hasFDerivAt
  have hPd := ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hPU : HasFDerivAt (fun r ↦ e.pressure ((planeRarefaction k γ c_r v_r s₀ ν r).1,
      (planeRarefaction k γ c_r v_r s₀ ν r).2.2)) _ q :=
    hPd.comp q (hU.fst.prodMk (hasFDerivAt_const s₀ q))
  have hpair (a : ℝ) : ((a, 0) : ℝ × ℝ) = a • (1, 0) := by simp
  rw [hPU.hasFDerivWithinAt.fderivWithin hD, hU.hasFDerivWithinAt.fderivWithin hD]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', zero_apply]
  rw [hpair, map_smul, ← e.densityDerivative_eq_fderiv hz,
    densityDerivative_planeRarefaction hdom hP hc, smul_eq_mul]

/-- **The plane rarefaction wave is a classical solution.** For a pressure law `k ρ ^ γ` at
entropy `s₀` with every positive density admissible and a unit direction `ν`, the plane-symmetric
centered rarefaction wave is a classical solution of the compressible Euler system on every set of
unique differentiability avoiding `t = 0` on which `c` does not vanish. Where `c < 0` it is a wave
of the other family, of sound speed `-c` and characteristic speed `⟪v, ν⟫ - (-c) = ⟪ν, x⟫ / t`. -/
theorem isSolution_planeRarefaction_of_ne_zero (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) (hν : ‖ν‖ = 1)
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hD : UniqueDiffOn ℝ D) (ht : ∀ q ∈ D, q.1 ≠ 0)
    (hc : ∀ q ∈ D, planeRarefactionSoundSpeed γ c_r v_r ν q ≠ 0) :
    e.IsSolution D (planeRarefaction k γ c_r v_r s₀ ν) := by
  have hkγ := e.mul_pos_of_pressure_eq hdom hP
  have hρ (q) (hq : q ∈ D) : 0 < (planeRarefaction k γ c_r v_r s₀ ν q).1 := by
    have hcq := hc q hq
    rw [planeRarefaction_fst]
    positivity
  -- Along `ν`, the velocity is `ξ - c`, and the divergence of `ν` is `‖ν‖ ^ 2 = 1`.
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hdiv : ∑ i, ⟪ν, EuclideanSpace.single i 1⟫ * ν i = 1 := by
    simpa [EuclideanSpace.inner_single_right, sq, hν] using (EuclideanSpace.real_norm_sq_eq ν).symm
  have hv (q) (hq : q ∈ D) := planeRarefaction_snd_fst_eq_sub_smul (k := k) (c_r := c_r)
    (v_r := v_r) (s₀ := s₀) (ν := ν) (q := q)
    (sub_ne_zero.1 (ne_of_planeRarefactionSoundSpeed_ne_zero (hc q hq)).1)
    (fun h ↦ (ne_of_planeRarefactionSoundSpeed_ne_zero (hc q hq)).2 (by rw [h]; norm_num))
  refine ⟨hD, fun q hq ↦ (contDiffAt_planeRarefaction hkγ (ht q hq) (hc q hq)).contDiffWithinAt,
    fun q hq ↦ hdom _ (hρ q hq), fun q hq ↦ ?_, fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · have htq := ht q hq
    have hcq := hc q hq
    have h2 := (ne_of_planeRarefactionSoundSpeed_ne_zero hcq).2
    -- The divergence of the velocity is `(2 / (γ + 1)) / t`.
    have hsum : ∑ i, (fderivWithin ℝ (planeRarefaction k γ c_r v_r s₀ ν) D q
        (0, EuclideanSpace.single i 1)).2.1 i = 2 / (γ + 1) / q.1 := by
      calc _ = ∑ i, 2 / (γ + 1) / q.1 * (⟪ν, EuclideanSpace.single i 1⟫ * ν i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [fderivWithin_planeRarefaction hkγ (hD q hq) htq hcq, Prod.smul_snd,
                Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, mul_zero, sub_zero]
              ring
        _ = _ := by rw [← Finset.mul_sum, hdiv, mul_one]
    rw [hsum, fderivWithin_planeRarefaction hkγ (hD q hq) htq hcq]
    simp only [Prod.smul_fst, smul_eq_mul, hv q hq, real_inner_smul_right, hνν]
    field_simp
    ring
  · have htq := ht q hq
    have hcq := hc q hq
    have h2 := (ne_of_planeRarefactionSoundSpeed_ne_zero hcq).2
    have hρq := hρ q hq
    rw [fderivWithin_pressure_planeRarefaction hdom hP (hD q hq) htq hcq]
    simp only [fderivWithin_planeRarefaction hkγ (hD q hq) htq hcq, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, hv q hq, real_inner_smul_right, real_inner_smul_left, hνν]
    field_simp
    ring
  · simp [fderivWithin_planeRarefaction hkγ (hD q hq) (ht q hq) (hc q hq)]

/-- **The plane rarefaction wave on its wedge.** For a pressure law `k ρ ^ γ`, `γ > 1`, at
entropy `s₀` with every positive density admissible, a unit direction `ν`, the right state of
sound speed `c_r` and velocity `v_r ν`, and `0 < u* < v_r + c_r + 2 w_r` with
`w_r = c_r / (γ - 1) - v_r / 2`, the plane-symmetric centered rarefaction wave is a classical
solution on the wedge `{0 < t < t*, (v_r + c_r - u*) t ≤ ⟪ν, x⟫ ≤ (v_r + c_r) t}` between the
ray `⟪ν, x⟫ = (v_r + c_r) t`, where it meets the right state, and the ray of speed
`v_r + c_r - u*`. -/
theorem isSolution_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) (hν : ‖ν‖ = 1) (hγ : 1 < γ)
    {tstar ustar : ℝ} (hustar : 0 < ustar)
    (hustar' : ustar < v_r + c_r + 2 * (c_r / (γ - 1) - v_r / 2)) :
    e.IsSolution {q | 0 < q.1 ∧ q.1 < tstar ∧ (v_r + c_r - ustar) * q.1 ≤ ⟪ν, q.2⟫ ∧
      ⟪ν, q.2⟫ ≤ (v_r + c_r) * q.1} (planeRarefaction k γ c_r v_r s₀ ν) := by
  refine isSolution_planeRarefaction_of_ne_zero hdom hP hν ?_ (fun q hq ↦ hq.1.ne') fun q hq ↦ ?_
  · rcases le_or_gt tstar 0 with htstar | htstar
    · exact fun q hq ↦ absurd (hq.1.trans hq.2.1) htstar.not_gt
    -- The wedge is an intersection of four half-spaces, with the interior point
    -- `(t* / 2, (v_r + c_r - u* / 2) (t* / 2) ν)`.
    have hconv : Convex ℝ {q : ℝ × EuclideanSpace ℝ (Fin n) | 0 < q.1 ∧ q.1 < tstar ∧
        (v_r + c_r - ustar) * q.1 ≤ ⟪ν, q.2⟫ ∧ ⟪ν, q.2⟫ ≤ (v_r + c_r) * q.1} := by
      have h₁ := convex_halfSpace_gt (ContinuousLinearMap.fst ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).toLinearMap.isLinear 0
      have h₂ := convex_halfSpace_lt (ContinuousLinearMap.fst ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).toLinearMap.isLinear tstar
      have h₃ := convex_halfSpace_le (((v_r + c_r - ustar) • ContinuousLinearMap.fst ℝ ℝ
        (EuclideanSpace ℝ (Fin n)) - (innerSL ℝ ν).comp (ContinuousLinearMap.snd ℝ ℝ
          (EuclideanSpace ℝ (Fin n)))).toLinearMap.isLinear) 0
      have h₄ := convex_halfSpace_le (((innerSL ℝ ν).comp (ContinuousLinearMap.snd ℝ ℝ
        (EuclideanSpace ℝ (Fin n))) - (v_r + c_r) • ContinuousLinearMap.fst ℝ ℝ
          (EuclideanSpace ℝ (Fin n))).toLinearMap.isLinear) 0
      convert h₁.inter (h₂.inter (h₃.inter h₄)) using 1
      ext q
      simp
    have hO : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin n) | 0 < q.1 ∧ q.1 < tstar ∧
        (v_r + c_r - ustar) * q.1 < ⟪ν, q.2⟫ ∧ ⟪ν, q.2⟫ < (v_r + c_r) * q.1} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt (continuous_const.mul continuous_fst)
            (continuous_const.inner continuous_snd)).inter
            (isOpen_lt (continuous_const.inner continuous_snd)
              (continuous_const.mul continuous_fst))))
    have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    have := mul_pos hustar htstar
    refine uniqueDiffOn_convex hconv ⟨(tstar / 2, ((v_r + c_r - ustar / 2) * (tstar / 2)) • ν),
      interior_maximal ?_ hO ?_⟩
    · exact fun q hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1.le, hq.2.2.2.le⟩
    simp only [Set.mem_ofPred_eq, real_inner_smul_right, hνν, mul_one]
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  · exact (planeRarefactionSoundSpeed_pos hγ hustar' hq.1 hq.2.2.1).ne'

end EquationOfState

end TauCeti.CompressibleEuler
