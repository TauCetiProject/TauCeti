/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.CompressibleEuler.EquationOfState
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.ConstSMul
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.SpacetimeDivergence

/-!
# Classical solutions of the compressible Euler equations

A fluid field on the Galilean spacetime `ℝ × ℝⁿ` is a map `U = (ρ, v, s)` to densities,
velocities and entropies. Given an equation of state with pressure `P`, it is a classical solution
of the full compressible Euler system on a set `D` of spacetime when it is `C¹` on `D`, its
density–entropy pairs are admissible, and at every point of `D`

    Bρ = −ρ div v,        ⟪Bv, w⟫ = −ρ⁻¹ ∂_w (P(ρ, s))  for every `w`,        Bs = 0,

where `B = ∂ₜ + v · ∇` is the material derivative. All derivatives are taken within `D`, which is
required to be a set of unique differentiability, so that derivatives up to the boundary of a
relatively open subset of a half-space are meaningful. The material derivative at `q` is the
derivative of `U` within `D` at `q` applied to the spacetime vector `(1, v(q))`.

The main results are:

* `TauCeti.CompressibleEuler.fderivWithin_density_add_sum_eq`,
  `TauCeti.CompressibleEuler.fderivWithin_momentum_add_sum_eq` and
  `TauCeti.CompressibleEuler.fderivWithin_entropy_add_sum_eq`: the flux balances of mass, momentum
  and entropy in terms of the material derivatives;
* `TauCeti.CompressibleEuler.EquationOfState.isSolution_iff_conservative`: a `C¹` field with
  admissible states is a classical solution exactly when it satisfies the conservation laws
  `∂ₜ ρ + div (ρ v) = 0`, `∂ₜ (ρ vʷ) + div (ρ vʷ v) + ∂_w P = 0` for every `w` (with
  `vʷ = ⟪v, w⟫`), and `∂ₜ (ρ s) + div (ρ s v) = 0`;
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.inner_fderivWithin_velocity_polytropic`:
  for the polytropic law `P = k ρ ^ γ`, the momentum equation in enthalpy form `Bv = −∇h`,
  `h = c² / (γ − 1)`;
* `TauCeti.CompressibleEuler.EquationOfState.fderivWithin_pressure_apply`: the derivative of the
  pressure along a fluid field is the variation `∂_ρP r + ∂_sP σ` (`pressureVariation`) along the
  derivative `(r, y, σ)` of the field;
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.comp_smul_add`: the pullback
  `q ↦ U (k q + b)`, `k ≠ 0`, of a classical solution is a classical solution;
* `TauCeti.CompressibleEuler.EquationOfState.isSolution_of_forall_exists_mem_nhdsWithin`: being a
  classical solution is a local property;
* congruence with fields agreeing on `D`, change of the equation of state away from the states of
  the field, restriction to smaller sets, constant states, and the expanding flow
  `ρ = ρ₀ (1 + t)⁻ⁿ`, `v = x / (1 + t)`, which is a solution for every equation of state.

Spacetime translates and the other Galilean transforms of solutions are in
`TauCeti.Analysis.PDE.CompressibleEuler.Galilean`.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*,
equations (1.4), (1.10) and (2.1)–(2.3), and Leonardo Abbrescia and Jared Speck,
*The emergence of the singular boundary from the crease in 3D compressible Euler flow*,
equations (1.1)–(1.2).
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

/-! ### Flux balances of a fluid field -/

section FluxBalance

variable {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} {q : ℝ × EuclideanSpace ℝ (Fin n)}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- The mass flux balance `∂ₜ ρ + div (ρ v)` equals `Bρ + ρ div v`. -/
theorem fderivWithin_density_add_sum_eq (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) :
    fderivWithin ℝ (fun r ↦ (U r).1) D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.1 j) D q (0, EuclideanSpace.single j 1) =
      (fderivWithin ℝ U D q (1, (U q).2.1)).1 +
        (U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i := by
  rw [fderivWithin_add_sum_fderivWithin_mul_eq (v := fun r ↦ (U r).2.1) hq hU.fst hU.snd.fst]
  simp only [fderivWithin_fst_apply hq hU, fderivWithin_fst_apply hq hU.snd,
    fderivWithin_snd_apply hq hU]

/-- The momentum flux balance along `w`, `∂ₜ (ρ vʷ) + div (ρ vʷ v)` with `vʷ = ⟪v, w⟫`, equals
`vʷ (Bρ + ρ div v) + ρ ⟪Bv, w⟫`. -/
theorem fderivWithin_momentum_add_sum_eq (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) (w : EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫) D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫ * (U r).2.1 j) D q
          (0, EuclideanSpace.single j 1) =
      ⟪(U q).2.1, w⟫ * ((fderivWithin ℝ U D q (1, (U q).2.1)).1 +
          (U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i) +
        (U q).1 * ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ := by
  have hw : HasFDerivWithinAt (fun r ↦ ⟪(U r).2.1, w⟫)
      ((innerSL ℝ w).comp (fderivWithin ℝ (fun r ↦ (U r).2.1) D q)) D q := by
    have h := (innerSL ℝ w).hasFDerivAt.comp_hasFDerivWithinAt q hU.snd.fst.hasFDerivWithinAt
    rwa [show (innerSL ℝ w ∘ fun r ↦ (U r).2.1) = fun r ↦ ⟪(U r).2.1, w⟫ from
      funext fun r ↦ by simp [real_inner_comm]] at h
  have hm : DifferentiableWithinAt ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫) D q :=
    hU.fst.mul hw.differentiableWithinAt
  rw [fderivWithin_add_sum_fderivWithin_mul_eq (v := fun r ↦ (U r).2.1) hq hm hU.snd.fst,
    fderivWithin_fun_mul hq hU.fst hw.differentiableWithinAt, hw.fderivWithin hq]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    fderivWithin_fst_apply hq hU, fderivWithin_fst_apply hq hU.snd, fderivWithin_snd_apply hq hU,
    real_inner_comm w]
  ring

/-- The entropy flux balance `∂ₜ (ρ s) + div (ρ s v)` equals `s (Bρ + ρ div v) + ρ Bs`. -/
theorem fderivWithin_entropy_add_sum_eq (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) :
    fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2) D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2 * (U r).2.1 j) D q
          (0, EuclideanSpace.single j 1) =
      (U q).2.2 * ((fderivWithin ℝ U D q (1, (U q).2.1)).1 +
          (U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i) +
        (U q).1 * (fderivWithin ℝ U D q (1, (U q).2.1)).2.2 := by
  have hm : DifferentiableWithinAt ℝ (fun r ↦ (U r).1 * (U r).2.2) D q := hU.fst.mul hU.snd.snd
  rw [fderivWithin_add_sum_fderivWithin_mul_eq (v := fun r ↦ (U r).2.1) hq hm hU.snd.fst,
    fderivWithin_fun_mul hq hU.fst hU.snd.snd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderivWithin_fst_apply hq hU, fderivWithin_fst_apply hq hU.snd, fderivWithin_snd_apply hq hU,
    fderivWithin_snd_apply hq hU.snd]
  ring

end FluxBalance

namespace EquationOfState

variable (e : EquationOfState)

/-- The derivative of the pressure at a state `U = (ρ, v, s)` along a variation `Y = (r, y, σ)`,
`∂_ρP r + ∂_sP σ`. -/
noncomputable def pressureVariation (U Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  e.densityDerivative (U.1, U.2.2) * Y.1 + e.entropyDerivative (U.1, U.2.2) * Y.2.2

/-- The variation of the pressure is `∂_ρP r + ∂_sP σ`. -/
theorem pressureVariation_def (U Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.pressureVariation U Y =
      e.densityDerivative (U.1, U.2.2) * Y.1 + e.entropyDerivative (U.1, U.2.2) * Y.2.2 := (rfl)

/-- The variation of the pressure is additive in the variation of the state. -/
@[simp]
theorem pressureVariation_add (U Y Z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.pressureVariation U (Y + Z) = e.pressureVariation U Y + e.pressureVariation U Z := by
  simp only [pressureVariation_def, Prod.fst_add, Prod.snd_add]
  ring

/-- The variation of the pressure is homogeneous in the variation of the state. -/
@[simp]
theorem pressureVariation_smul (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (a : ℝ)
    (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.pressureVariation U (a • Y) = a * e.pressureVariation U Y := by
  simp only [pressureVariation_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The zero variation of the state does not change the pressure. -/
@[simp]
theorem pressureVariation_zero (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.pressureVariation U 0 = 0 := by
  simp [pressureVariation_def]

variable {e} in
/-- At an admissible state the variation of the pressure is `c² r + ∂_sP σ`, with `c` the sound
speed. -/
theorem pressureVariation_eq_soundSpeed_sq_mul_add {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U.1, U.2.2) ∈ e.domain) (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.pressureVariation U Y = e.soundSpeed (U.1, U.2.2) ^ 2 * Y.1 +
      e.entropyDerivative (U.1, U.2.2) * Y.2.2 := by
  rw [pressureVariation_def, e.soundSpeed_sq hU]

variable {e} in
/-- The sound speed is continuous along a continuous family of admissible states. -/
theorem _root_.ContinuousOn.soundSpeed {T : Type*} [TopologicalSpace T] {t : Set T}
    {U : T → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hU : ContinuousOn U t)
    (hmU : ∀ q ∈ t, ((U q).1, (U q).2.2) ∈ e.domain) :
    ContinuousOn (fun q ↦ e.soundSpeed ((U q).1, (U q).2.2)) t :=
  e.contDiffOn_soundSpeed.continuousOn.comp (hU.fst.prodMk hU.snd.snd) hmU

/-- A classical solution of the full compressible Euler system on a spacetime set `D` for the
equation of state `e`. The fluid field `U = (ρ, v, s)` is `C¹` on `D` with admissible
density–entropy pairs, and with `B = ∂ₜ + v · ∇` the material derivative,
`Bρ = −ρ div v`, `⟪Bv, w⟫ = −ρ⁻¹ ∂_w (P(ρ, s))` for every spatial vector `w`, and `Bs = 0`.
All derivatives are taken within `D`; the material derivative of `U` at `q` is its derivative
within `D` applied to `(1, v(q))`. -/
structure IsSolution (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop where
  /-- At each point of `D` its tangent cone spans spacetime, so derivatives within `D` are
  unique. -/
  uniqueDiffOn : UniqueDiffOn ℝ D
  /-- The fluid field is continuously differentiable on `D`. -/
  contDiffOn : ContDiffOn ℝ 1 U D
  /-- The density–entropy pairs of the field are admissible states. -/
  mem_domain : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain
  /-- Conservation of mass in material form, `Bρ = −ρ div v`. -/
  mass : ∀ q ∈ D, (fderivWithin ℝ U D q (1, (U q).2.1)).1 =
    -(U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i
  /-- Conservation of momentum in material form, `⟪Bv, w⟫ = −ρ⁻¹ ∂_w (P(ρ, s))`. -/
  momentum : ∀ q ∈ D, ∀ w : EuclideanSpace ℝ (Fin n),
    ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ =
      -((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w)
  /-- The entropy is transported by the flow, `Bs = 0`. -/
  entropy : ∀ q ∈ D, (fderivWithin ℝ U D q (1, (U q).2.1)).2.2 = 0

variable {e} {D D' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- The density of a classical solution is positive. -/
theorem IsSolution.density_pos (h : e.IsSolution D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ D) : 0 < (U q).1 :=
  (e.domain_subset (h.mem_domain q hq)).1

/-- The pressure along a classical solution is `C¹`. -/
theorem IsSolution.contDiffOn_pressure (h : e.IsSolution D U) :
    ContDiffOn ℝ 1 (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D :=
  (e.contDiffOn_pressure.of_le (by simp)).comp
    ((contDiff_fst.comp_contDiffOn h.contDiffOn).prodMk (contDiff_snd.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn h.contDiffOn))) h.mem_domain

/-- The derivative of the pressure along a fluid field is the variation of the pressure along the
derivative of the field. -/
theorem fderivWithin_pressure_apply {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : UniqueDiffWithinAt ℝ D q) (hU : DifferentiableWithinAt ℝ U D q)
    (hmem : ((U q).1, (U q).2.2) ∈ e.domain) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q y =
      e.pressureVariation (U q) (fderivWithin ℝ U D q y) := by
  have hP := ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds hmem)).differentiableAt
    (by simp)).hasFDerivAt
  have hd := hU.hasFDerivWithinAt
  have h := hP.comp_hasFDerivWithinAt q (hd.fst.prodMk hd.snd.snd)
  rw [Function.comp_def] at h
  rw [h.fderivWithin hq]
  exact e.fderiv_pressure_apply hmem _

/-- A classical solution restricts to a classical solution on every subset of unique
differentiability. -/
theorem IsSolution.mono (h : e.IsSolution D U) (hD' : UniqueDiffOn ℝ D') (hsub : D' ⊆ D) :
    e.IsSolution D' U := by
  have hU (q) (hq : q ∈ D') : fderivWithin ℝ U D' q = fderivWithin ℝ U D q :=
    fderivWithin_subset hsub (hD' q hq)
      ((h.contDiffOn.differentiableOn one_ne_zero) q (hsub hq))
  have hP (q) (hq : q ∈ D') :
      fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D' q =
        fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q :=
    fderivWithin_subset hsub (hD' q hq)
      ((h.contDiffOn_pressure.differentiableOn one_ne_zero) q (hsub hq))
  refine ⟨hD', h.contDiffOn.mono hsub, fun q hq ↦ h.mem_domain q (hsub hq), fun q hq ↦ ?_,
    fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · simpa only [hU q hq] using h.mass q (hsub hq)
  · simpa only [hU q hq, hP q hq] using h.momentum q (hsub hq) w
  · simpa only [hU q hq] using h.entropy q (hsub hq)

/-- A field agreeing on `D` with a classical solution on `D` is a classical solution on `D`. -/
theorem IsSolution.congr {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsSolution D U) (hEq : EqOn U' U D) : e.IsSolution D U' := by
  have hU (q) (hq : q ∈ D) : fderivWithin ℝ U' D q = fderivWithin ℝ U D q :=
    fderivWithin_congr' hEq hq
  have hP (q) (hq : q ∈ D) :
      fderivWithin ℝ (fun r ↦ e.pressure ((U' r).1, (U' r).2.2)) D q =
        fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q :=
    fderivWithin_congr' (fun r hr ↦ by simp only [hEq hr]) hq
  refine ⟨h.uniqueDiffOn, h.contDiffOn.congr fun q hq ↦ hEq hq, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · simpa only [hEq hq] using h.mem_domain q hq
  · simpa only [hU q hq, hEq hq] using h.mass q hq
  · simpa only [hU q hq, hP q hq, hEq hq] using h.momentum q hq w
  · simpa only [hU q hq, hEq hq] using h.entropy q hq

/-- Two fields agreeing on `D` are classical solutions on `D` together. -/
theorem isSolution_congr {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hEq : EqOn U' U D) : e.IsSolution D U' ↔ e.IsSolution D U :=
  ⟨fun h ↦ h.congr hEq.symm, fun h ↦ h.congr hEq⟩

open Topology in
/-- **Being a classical solution is a local property.** A field is a classical solution on `D` if
each point of `D` has a neighbourhood within `D` on which it is one. -/
theorem isSolution_of_forall_exists_mem_nhdsWithin
    (h : ∀ q ∈ D, ∃ D' ⊆ D, D' ∈ 𝓝[D] q ∧ e.IsSolution D' U) : e.IsSolution D U := by
  have key (q) (hq : q ∈ D) : ∃ D', q ∈ D' ∧ e.IsSolution D' U ∧ UniqueDiffWithinAt ℝ D q ∧
      ContDiffWithinAt ℝ 1 U D q ∧ fderivWithin ℝ U D q = fderivWithin ℝ U D' q ∧
      fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q =
        fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D' q := by
    obtain ⟨D', hsub, hD', hU⟩ := h q hq
    have hq' : q ∈ D' := mem_of_mem_nhdsWithin hq hD'
    have hC := (hU.contDiffOn q hq').mono_of_mem_nhdsWithin hD'
    have hP := (hU.contDiffOn_pressure q hq').mono_of_mem_nhdsWithin hD'
    exact ⟨D', hq', hU, (hU.uniqueDiffOn q hq').mono hsub, hC,
      (fderivWithin_subset hsub (hU.uniqueDiffOn q hq')
        (hC.differentiableWithinAt one_ne_zero)).symm,
      (fderivWithin_subset hsub (hU.uniqueDiffOn q hq')
        (hP.differentiableWithinAt one_ne_zero)).symm⟩
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq w ↦ ?_,
    fun q hq ↦ ?_⟩ <;> obtain ⟨D', hq', hU, hD, hC, hd, hP⟩ := key q hq
  · exact hD
  · exact hC
  · exact hU.mem_domain q hq'
  · simpa only [hd] using hU.mass q hq'
  · simpa only [hd, hP] using hU.momentum q hq' w
  · simpa only [hd] using hU.entropy q hq'

/-- The Euler system sees an equation of state only through the states of the field: a classical
solution for `e` whose states are admissible for `e'`, with the same pressure, is one for `e'`. -/
theorem IsSolution.of_pressure_eq {e' : EquationOfState} (h : e.IsSolution D U)
    (hmem : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e'.domain)
    (hP : ∀ q ∈ D, e'.pressure ((U q).1, (U q).2.2) = e.pressure ((U q).1, (U q).2.2)) :
    e'.IsSolution D U := by
  refine ⟨h.uniqueDiffOn, h.contDiffOn, hmem, h.mass, fun q hq w ↦ ?_, h.entropy⟩
  rw [h.momentum q hq w, fderivWithin_congr' (𝕜 := ℝ) hP hq]

/-- The pullback `q ↦ U (k q + b)`, `k ≠ 0`, of a classical solution on `D` is a classical solution
on the preimage of `D`. The map `q ↦ k q + b` preserves velocities, and the equations are
homogeneous of degree one in the derivatives. -/
theorem IsSolution.comp_smul_add (h : e.IsSolution D U) {k : ℝ} (hk : k ≠ 0)
    (b : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution ((fun q ↦ k • q + b) ⁻¹' D) (fun q ↦ U (k • q + b)) := by
  have hU (q) (hq : k • q + b ∈ D) := fderivWithin_comp_smul_add (f := U)
    (h.uniqueDiffOn _ hq) hk
  have hP (q) (hq : k • q + b ∈ D) := fderivWithin_comp_smul_add
    (f := fun r ↦ e.pressure ((U r).1, (U r).2.2)) (h.uniqueDiffOn _ hq) hk
  refine ⟨h.uniqueDiffOn.preimage_smul_add hk b,
    h.contDiffOn.comp (by fun_prop) (mapsTo_preimage _ _), fun q hq ↦ h.mem_domain _ hq,
    fun q hq ↦ ?_, fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [hU q hq, smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, h.mass _ hq,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  · simp only [hU q hq, hP q hq, smul_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
      h.momentum _ hq, smul_eq_mul]
    ring
  · simp only [hU q hq, smul_apply, Prod.smul_snd, h.entropy _ hq, smul_zero]

/-- A constant state with admissible density and entropy is a classical solution on every set of
unique differentiability. -/
theorem isSolution_const (hD : UniqueDiffOn ℝ D) {ρ s : ℝ} (v : EuclideanSpace ℝ (Fin n))
    (hz : (ρ, s) ∈ e.domain) : e.IsSolution D (fun _ ↦ (ρ, v, s)) :=
  ⟨hD, contDiffOn_const, fun _ _ ↦ hz, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ ↦ by simp⟩

/-- The derivative of the expanding flow `(ρ₀ / (1 + t) ^ n, x / (1 + t), s₀)` at `(t, x)` with
`1 + t ≠ 0`, applied to a spacetime vector `y`. -/
private theorem fderivWithin_expandingFlow_apply {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : UniqueDiffWithinAt ℝ D q) (h1 : 1 + q.1 ≠ 0)
    (ρ₀ s₀ : ℝ) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) D q y =
      (-(n * ρ₀ / (1 + q.1) ^ (n + 1)) * y.1,
        (1 + q.1)⁻¹ • y.2 - (y.1 / (1 + q.1) ^ 2) • q.2, 0) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hρ := ((((hasDerivAt_id q.1).const_add 1).pow n).inv (pow_ne_zero n h1)).const_mul
    ρ₀ |>.hasFDerivAt.comp q hfst
  have hv := ((((hasDerivAt_id q.1).const_add 1).inv h1).hasFDerivAt.comp q hfst).smul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hL : fderivWithin ℝ (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) D q = _ :=
    (hρ.prodMk (hv.prodMk (hasFDerivAt_const s₀ q))).hasFDerivWithinAt.fderivWithin hq
  rw [hL]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · cases n with
    | zero => simp
    | succ m =>
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        Function.comp_apply, Pi.pow_apply, Pi.inv_apply, id_eq, mul_one, Nat.cast_add,
        Nat.cast_one, add_tsub_cancel_right]
      field_simp
      ring
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Function.comp_apply, Pi.inv_apply, id_eq, mul_one]
    module

/-- **The expanding flow.** For every equation of state, the field `ρ = ρ₀ (1 + t)⁻ⁿ`,
`v = x / (1 + t)`, `s = s₀` is a classical solution on every set of unique differentiability
avoiding the time `t = -1` on which the density–entropy pairs are admissible. The density is
spatially constant, so the pressure exerts no force, and the velocity is transported along its
own straight trajectories `x = (1 + t) x₀`. -/
theorem isSolution_expandingFlow (hD : UniqueDiffOn ℝ D) (ht : ∀ q ∈ D, 1 + q.1 ≠ 0)
    {ρ₀ s₀ : ℝ} (hmem : ∀ q ∈ D, (ρ₀ / (1 + q.1) ^ n, s₀) ∈ e.domain) :
    e.IsSolution D (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) := by
  have hU (q) (hq : q ∈ D) := fderivWithin_expandingFlow_apply (hD q hq) (ht q hq) ρ₀ s₀
  refine ⟨hD, fun q hq ↦ ?_, hmem, fun q hq ↦ ?_, fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · have h1 := ht q hq
    have : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) q := by
      fun_prop (disch := simp [h1])
    exact this.contDiffWithinAt
  · simp only [hU q hq, mul_one, mul_zero, zero_div, zero_smul, sub_zero, PiLp.smul_apply,
      PiLp.single_eq_same, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  · have h1 := ht q hq
    have hφ : DifferentiableAt ℝ (fun t ↦ e.pressure (ρ₀ / (1 + t) ^ n, s₀)) q.1 :=
      ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds (hmem q hq))).differentiableAt
        (by simp)).comp q.1 (by fun_prop (disch := simp [h1]))
    have hP : fderivWithin ℝ (fun r ↦ e.pressure (ρ₀ / (1 + r.1) ^ n, s₀)) D q (0, w) = 0 := by
      have hL : fderivWithin ℝ (fun r ↦ e.pressure (ρ₀ / (1 + r.1) ^ n, s₀)) D q = _ :=
        (hφ.hasFDerivAt.comp q (hasFDerivAt_fst (p := q))).hasFDerivWithinAt.fderivWithin
          (hD q hq)
      simp [hL]
    dsimp only
    rw [hP, hU q hq, mul_zero]
    convert inner_zero_left w using 2
    match_scalars
    field_simp
    ring
  · simp [hU q hq]

/-- **Conservative form of the compressible Euler system.** A `C¹` fluid field with admissible
states on a set of unique differentiability is a classical solution exactly when it satisfies
the conservation laws of mass, momentum and entropy:
`∂ₜ ρ + div (ρ v) = 0`, `∂ₜ (ρ vʷ) + div (ρ vʷ v) + ∂_w P = 0` for every spatial vector `w`, where
`vʷ = ⟪v, w⟫`, and `∂ₜ (ρ s) + div (ρ s v) = 0`. -/
theorem isSolution_iff_conservative (hD : UniqueDiffOn ℝ D) (hU : ContDiffOn ℝ 1 U D)
    (hmem : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain) :
    e.IsSolution D U ↔ ∀ q ∈ D,
      fderivWithin ℝ (fun r ↦ (U r).1) D q (1, 0) +
          ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.1 j) D q
            (0, EuclideanSpace.single j 1) = 0 ∧
        (∀ w : EuclideanSpace ℝ (Fin n),
          fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫) D q (1, 0) +
            ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫ * (U r).2.1 j) D q
              (0, EuclideanSpace.single j 1) +
            fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w) = 0) ∧
        fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2) D q (1, 0) +
          ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2 * (U r).2.1 j) D q
            (0, EuclideanSpace.single j 1) = 0 := by
  have hdiff := hU.differentiableOn one_ne_zero
  have hρ (q) (hq : q ∈ D) : 0 < (U q).1 := (e.domain_subset (hmem q hq)).1
  refine ⟨fun h q hq ↦ ?_, fun h ↦ ?_⟩
  · have := hρ q hq
    rw [fderivWithin_density_add_sum_eq (hD q hq) (hdiff q hq),
      fderivWithin_entropy_add_sum_eq (hD q hq) (hdiff q hq), h.mass q hq, h.entropy q hq]
    refine ⟨by ring, fun w ↦ ?_, by ring⟩
    rw [fderivWithin_momentum_add_sum_eq (hD q hq) (hdiff q hq), h.mass q hq, h.momentum q hq w]
    field_simp
    ring
  -- The mass balance in material form, `Bρ + ρ div v = 0`.
  have hmass (q) (hq : q ∈ D) :=
    (fderivWithin_density_add_sum_eq (hD q hq) (hdiff q hq)).symm.trans (h q hq).1
  refine ⟨hD, hU, hmem, fun q hq ↦ by linarith [hmass q hq], fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · have := hρ q hq
    have hmom := (h q hq).2.1 w
    rw [fderivWithin_momentum_add_sum_eq (hD q hq) (hdiff q hq), hmass q hq] at hmom
    field_simp
    linarith
  · have hent := (h q hq).2.2
    rw [fderivWithin_entropy_add_sum_eq (hD q hq) (hdiff q hq), hmass q hq, mul_zero, zero_add]
      at hent
    exact (mul_eq_zero.1 hent).resolve_left (hρ q hq).ne'

/-- **The momentum equation of a polytropic gas in enthalpy form.** For the polytropic law
`P = k ρ ^ γ` with `γ ≠ 1`, the enthalpy is `h = c² / (γ − 1)`, and along a classical solution
the momentum equation reads `Bv = −∇h`: for every spatial vector `w`,
`⟪Bv, w⟫ = −(2 / (γ − 1)) c ∂_w c`, with `c` the sound speed of the solution. -/
theorem IsSolution.inner_fderivWithin_velocity_polytropic {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hγ1 : γ ≠ 1)
    (h : (BarotropicEquationOfState.polytropic k γ hk hγ).toEquationOfState.IsSolution D U)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ =
      -(2 / (γ - 1)) * (BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed (U q).1 *
        fderivWithin ℝ (fun r ↦ (BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed
          (U r).1) D q (0, w) := by
  set P := BarotropicEquationOfState.polytropic k γ hk hγ
  have hρ (r) (hr : r ∈ D) : 0 < (U r).1 := h.density_pos hr
  have hρq := hρ q hq
  have hU := ((h.contDiffOn.differentiableOn one_ne_zero) q hq).hasFDerivWithinAt
  set Dρ := (ContinuousLinearMap.fst ℝ ℝ _).comp (fderivWithin ℝ U D q)
  have hρd : HasFDerivWithinAt (fun r ↦ (U r).1) Dρ D q := hU.fst
  -- The pressure along the solution is `k ρ ^ γ`.
  have hP : fderivWithin ℝ (fun r ↦ P.toEquationOfState.pressure ((U r).1, (U r).2.2)) D q =
      k • ((γ * (U q).1 ^ (γ - 1)) • Dρ) := by
    refine (((hρd.rpow_const (.inl hρq.ne')).const_mul k).congr (fun r hr ↦ ?_) ?_).fderivWithin
      (h.uniqueDiffOn q hq)
    · simp [P, hρ r hr]
    · simp [P, hρq]
  -- The sound speed along the solution is `√(k γ ρ ^ (γ - 1))`.
  have hc (r) (hr : r ∈ D) : P.soundSpeed (U r).1 = √(k * γ * (U r).1 ^ (γ - 1)) := by
    rw [← BarotropicEquationOfState.soundSpeed_polytropic_sq hk hγ (hρ r hr),
      Real.sqrt_sq (P.soundSpeed_pos (by simpa [P] using hρ r hr)).le]
  have hX : 0 < k * γ * (U q).1 ^ (γ - 1) := by positivity
  have hC : fderivWithin ℝ (fun r ↦ P.soundSpeed (U r).1) D q =
      (1 / (2 * √(k * γ * (U q).1 ^ (γ - 1)))) •
        ((k * γ) • (((γ - 1) * (U q).1 ^ (γ - 1 - 1)) • Dρ)) := by
    refine ((((hρd.rpow_const (.inl hρq.ne')).const_mul (k * γ)).sqrt hX.ne').congr
      (fun r hr ↦ hc r hr) (hc q hq)).fderivWithin (h.uniqueDiffOn q hq)
  rw [h.momentum q hq w, hP, hC, hc q hq]
  simp only [smul_apply, smul_eq_mul]
  have hs : √(k * γ * (U q).1 ^ (γ - 1)) ≠ 0 := (Real.sqrt_pos.2 hX).ne'
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ1
  rw [Real.rpow_sub_one hρq.ne' (γ - 1)]
  field_simp

end EquationOfState

end TauCeti.CompressibleEuler
