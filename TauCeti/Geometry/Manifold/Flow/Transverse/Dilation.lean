/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.Locality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Flow.Transverse.Profile
import TauCeti.Topology.Compactness.Compact

/-!
# Transverse dilations in a flow box

In a flow box a nonvanishing vector field is a constant field `u` on a real normed space `E`. Fix
a continuous linear functional `ℓ` with `ℓ u = 1`, so that `s = ℓ z` is the time coordinate along
`u` and `z - ℓ z • u` is the transverse coordinate in `ker ℓ`.
For a differentiable function `Ψ : ℝ → ℝ`, the **transverse dilation field**

`V(z) = u + Ψ'(ℓ z) • (z - ℓ z • u)`  (`TauCeti.transverseDilationField u ℓ Ψ`)

keeps the speed `1` in the time coordinate and dilates the transverse coordinate at the rate
`Ψ'(s)`. Its flow is explicit (`TauCeti.flowOf_transverseDilationField`):

`φ_t(z) = z + t • u + (exp (Ψ(ℓ z + t) - Ψ(ℓ z)) - 1) • (z - ℓ z • u)`

(`TauCeti.transverseDilation u ℓ Ψ t z`). The time coordinate advances by `t` and the transverse
coordinate is multiplied by `exp (Ψ(ℓ z + t) - Ψ(ℓ z))`. In particular the field is complete
(`TauCeti.isCompleteVectorField_transverseDilationField`), the axis `ℝ • u` is the trajectory
`s • u ↦ (s + t) • u` of the constant field `u`, and where `Ψ' = 0` the field is `u` itself.

Multiplying the transverse coordinate by `exp (-Ψ(s))` makes it constant along each solution.
Together with the time coordinate this gives a differentiable injection into `ℝ × E`, so
`TauCeti.flowOf_eq_of_eqOn_of_straightening` proves uniqueness even when `Ψ'` is discontinuous.

The derivative of the time-`t` map at a point `s • u` of the axis is the identity on `u` and the
dilation by `exp (Ψ(s + t) - Ψ(s))` on `ker ℓ`
(`TauCeti.hasFDerivAt_flowOf_transverseDilationField`). Only the field near the axis segment
matters. For local formulas on an open set `U`, `Ψ` need only be differentiable at the values
`ℓ y` with `y ∈ U`. Any field agreeing with the dilation field on `U` containing the segment from
`s • u` to `(s + t) • u`, for instance one cut off away from it, has the same time-`t` map near
`s • u`, with the same derivative (`TauCeti.hasFDerivAt_flowOf_of_eqOn_transverseDilationField`).

For a smooth step `Ψ` from `0` to `1` across `[s₀, s₁]`, the fields of the profiles `s ↦ a * Ψ s`
are the family `u + a • Z` with `Z z = Ψ'(ℓ z) • (z - ℓ z • u)` smooth, vanishing on the axis and
outside the slab `s₀ < ℓ z < s₁`. Their time-`(s₁ - s₀)` maps carry `s₀ • u` to `s₁ • u` with
derivative the dilation by `exp a` on `ker ℓ`
(`TauCeti.exists_contDiff_hasFDerivAt_flowOf_add_smul`, which also identifies `u + a • Z` with the
dilation field of `s ↦ a * Ψ s`, so the locality results above apply to its cut-offs). The family
is affine in `a`, equal to `u` at `a = 0`, and every dilation factor `exp a > 0` occurs.

These fields are the flow-box variations of the proof of the Kupka–Smale theorem: in a chart
straightening a vector field near a point of a closed orbit
(`TauCeti.exists_chart_mfderiv_eq_const`), the orbit runs along the axis, and a variation of this
form, cut off away from the axis, leaves the orbit and its period unchanged while composing the
derivative of the transition across the box with a dilation of the transverse directions.

## Main definitions

* `TauCeti.transverseDilationField u ℓ Ψ`: the field `z ↦ u + Ψ'(ℓ z) • (z - ℓ z • u)`.
* `TauCeti.transverseDilation u ℓ Ψ t`: its explicit time-`t` map.

## Main results

* `TauCeti.flowOf_transverseDilationField`: the maximal flow of the dilation field is
  `transverseDilation`.
* `TauCeti.isCompleteVectorField_transverseDilationField`: the dilation field is complete.
* `TauCeti.hasFDerivAt_transverseDilation_smul`,
  `TauCeti.hasFDerivAt_flowOf_transverseDilationField`: along the axis, the time maps have
  derivative `w ↦ w + (exp (Ψ(s + t) - Ψ(s)) - 1) • (w - ℓ w • u)`.
* `TauCeti.flowOf_eventuallyEq_transverseDilation_of_eqOn`,
  `TauCeti.flowOf_eq_transverseDilation_of_eqOn`,
  `TauCeti.hasFDerivAt_flowOf_of_eqOn_transverseDilationField`: for a differentiable profile,
  agreement near the axis segment gives the same axis trajectory. The time maps agree near
  the initial axis point and have the same derivative there.
* `TauCeti.exists_contDiff_hasFDerivAt_flowOf_add_smul`: a smooth step `Ψ` and a smooth field `Z`
  supported in a slab such that the fields `u + a • Z`, the dilation fields of `s ↦ a * Ψ s`,
  realize every transverse dilation `exp a`.
* `TauCeti.hasFDerivAt_flowOf_add_smul_cutoff`: a cutoff equal to one near the part of the
  axis in the slab preserves the axis trajectory and the time-map derivative at the origin.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2 (local perturbations of closed orbits in flow boxes).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Definitions

variable (u : E) (ℓ : E →L[ℝ] ℝ) (Ψ : ℝ → ℝ)

/-- The **transverse dilation field** `z ↦ u + Ψ'(ℓ z) • (z - ℓ z • u)`. When `ℓ u = 1` it moves
the time coordinate `ℓ z` at speed `1` and dilates the transverse coordinate `z - ℓ z • u` at the
rate `Ψ'(ℓ z)`; where `Ψ' = 0` it is the constant field `u`. -/
def transverseDilationField (z : E) : E :=
  u + deriv Ψ (ℓ z) • (z - ℓ z • u)

theorem transverseDilationField_apply (z : E) :
    transverseDilationField u ℓ Ψ z = u + deriv Ψ (ℓ z) • (z - ℓ z • u) :=
  (rfl)

/-- The explicit time-`t` map `z ↦ z + t • u + (exp (Ψ(ℓ z + t) - Ψ(ℓ z)) - 1) • (z - ℓ z • u)`
of the transverse dilation field (`TauCeti.flowOf_transverseDilationField`). -/
def transverseDilation (t : ℝ) (z : E) : E :=
  z + t • u + (Real.exp (Ψ (ℓ z + t) - Ψ (ℓ z)) - 1) • (z - ℓ z • u)

theorem transverseDilation_apply (t : ℝ) (z : E) :
    transverseDilation u ℓ Ψ t z =
      z + t • u + (Real.exp (Ψ (ℓ z + t) - Ψ (ℓ z)) - 1) • (z - ℓ z • u) :=
  (rfl)

end Definitions

variable {u : E} {ℓ : E →L[ℝ] ℝ} {Ψ : ℝ → ℝ}

section Field

/-- Where `Ψ'` vanishes, the transverse dilation field is the constant field `u`. -/
theorem transverseDilationField_eq_of_deriv_eq_zero {z : E} (h : deriv Ψ (ℓ z) = 0) :
    transverseDilationField u ℓ Ψ z = u := by
  simp [transverseDilationField_apply, h]

/-- On the axis `ℝ • u` the transverse dilation field is the constant field `u`. -/
@[simp]
theorem transverseDilationField_smul (hu : ℓ u = 1) (s : ℝ) :
    transverseDilationField u ℓ Ψ (s • u) = u := by
  simp [transverseDilationField_apply, hu]

/-- The fields of the multiples `s ↦ a * Ψ s` of a profile form the family `u + a • (V z - u)`
for the field `V` of `Ψ`, affine in `a`. -/
theorem transverseDilationField_const_mul (a : ℝ) (z : E) :
    transverseDilationField u ℓ (fun s ↦ a * Ψ s) z =
      u + a • (transverseDilationField u ℓ Ψ z - u) := by
  rw [transverseDilationField_apply, transverseDilationField_apply, deriv_const_mul_field,
    mul_smul, add_sub_cancel_left]

/-- A `C^(n+1)` profile gives a `C^n` transverse dilation field. -/
theorem contDiff_transverseDilationField {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) :
    ContDiff ℝ n (transverseDilationField u ℓ Ψ) :=
  contDiff_const.add ((hΨ.deriv'.comp ℓ.contDiff).smul
    (contDiff_id.sub (ℓ.contDiff.smul contDiff_const)))

/-- A `C^(n+1)` profile gives a `C^n` transverse dilation field, as a section of the tangent
bundle. -/
theorem contMDiff_transverseDilationField {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun z : E ↦ (⟨z, (transverseDilationField u ℓ Ψ z : E)⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff (V := transverseDilationField u ℓ Ψ) |>.mpr
    (contDiff_transverseDilationField hΨ)

end Field

section Map

/-- The time-`t` map advances the time coordinate by `t`. -/
@[simp]
theorem apply_transverseDilation (hu : ℓ u = 1) (t : ℝ) (z : E) :
    ℓ (transverseDilation u ℓ Ψ t z) = ℓ z + t := by
  simp [transverseDilation_apply, hu]

/-- The time-`t` map multiplies the transverse coordinate by `exp (Ψ(ℓ z + t) - Ψ(ℓ z))`. -/
theorem transverseDilation_sub_smul (hu : ℓ u = 1) (t : ℝ) (z : E) :
    transverseDilation u ℓ Ψ t z - ℓ (transverseDilation u ℓ Ψ t z) • u =
      Real.exp (Ψ (ℓ z + t) - Ψ (ℓ z)) • (z - ℓ z • u) := by
  rw [apply_transverseDilation hu, transverseDilation_apply, add_smul, sub_smul _ 1, one_smul]
  abel

/-- The time-`t` map translates the axis: `s • u ↦ (s + t) • u`. -/
@[simp]
theorem transverseDilation_smul (hu : ℓ u = 1) (s t : ℝ) :
    transverseDilation u ℓ Ψ t (s • u) = (s + t) • u := by
  simp [transverseDilation_apply, hu, add_smul]

/-- If `Ψ` takes the same value at `ℓ z` and `ℓ z + t`, the time-`t` map translates `z` by
`t • u`, as the flow of the constant field `u` does. -/
theorem transverseDilation_eq_add_smul {t : ℝ} {z : E} (h : Ψ (ℓ z + t) = Ψ (ℓ z)) :
    transverseDilation u ℓ Ψ t z = z + t • u := by
  simp [transverseDilation_apply, h]

/-- At time `0` the map `transverseDilation` is the identity. -/
@[simp]
theorem transverseDilation_zero (z : E) : transverseDilation u ℓ Ψ 0 z = z :=
  transverseDilation_eq_add_smul (by simp) |>.trans (by simp)

/-- The time derivative of the transverse dilation at `t` only requires the profile
to be differentiable at the final clock value `ℓ z + t`. -/
theorem hasDerivAt_transverseDilation (hu : ℓ u = 1) (z : E) {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (ℓ z + t)) :
    HasDerivAt (fun s ↦ transverseDilation u ℓ Ψ s z)
      (transverseDilationField u ℓ Ψ (transverseDilation u ℓ Ψ t z)) t := by
  set c : ℝ → ℝ := fun t ↦ Real.exp (Ψ (ℓ z + t) - Ψ (ℓ z))
  have hc : HasDerivAt c (c t * deriv Ψ (ℓ z + t)) t := by
    simpa [c, mul_comm] using ((hΨ.hasDerivAt.comp_const_add (ℓ z) t).sub_const (Ψ (ℓ z))).exp
  have h : HasDerivAt (fun t ↦ transverseDilation u ℓ Ψ t z)
      (u + (c t * deriv Ψ (ℓ z + t)) • (z - ℓ z • u)) t := by
    have h₁ := ((hasDerivAt_id t).smul_const u).const_add z
    have h₂ := (hc.sub_const 1).smul_const (z - ℓ z • u)
    convert h₁.add h₂ using 1
    · funext x
      simp [transverseDilation_apply, c, add_assoc]
    · simp
  refine h.congr_deriv ?_
  rw [transverseDilationField_apply, transverseDilation_sub_smul hu, apply_transverseDilation hu,
    smul_smul, mul_comm (deriv Ψ _)]

/-- Each orbit `t ↦ transverseDilation u ℓ Ψ t z` of a differentiable profile is an integral curve
of the transverse dilation field. -/
theorem isMIntegralCurve_transverseDilation (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ) (z : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ transverseDilation u ℓ Ψ t z)
      (transverseDilationField u ℓ Ψ) :=
  isMIntegralCurve_iff_isIntegralCurve.mpr fun _ ↦ hasDerivAt_transverseDilation hu z (hΨ _)

end Map

section Flow

variable {W : E → E} {U : Set E}

/-- Suppose `Ψ` is differentiable at `ℓ y` for each `y ∈ U`. A field agreeing with the transverse
dilation field on the open neighbourhood `U` of a trajectory segment has the same time map at the
initial point. -/
theorem flowOf_eq_transverseDilation_of_eqOn (hu : ℓ u = 1)
    (hΨ : ∀ y ∈ U, DifferentiableAt ℝ Ψ (ℓ y))
    (hU : IsOpen U) (hWU : EqOn W (transverseDilationField u ℓ Ψ) U) {t : ℝ} {z : E}
    (hzU : ∀ τ ∈ uIcc 0 t, transverseDilation u ℓ Ψ τ z ∈ U) :
    (t, z) ∈ flowDomain (I := 𝓘(ℝ, E)) W ∧
      flowOf (I := 𝓘(ℝ, E)) W t z = transverseDilation u ℓ Ψ t z := by
  let F : E → ℝ × E := fun y ↦ (ℓ y, Real.exp (-Ψ (ℓ y)) • (y - ℓ y • u))
  have hD (y : E) (s : ℝ) (hs : transverseDilation u ℓ Ψ s y ∈ U) :=
    hasDerivAt_transverseDilation hu y (t := s) (by
      simpa only [apply_transverseDilation hu] using hΨ _ hs)
  refine flowOf_eq_of_eqOn_of_straightening (f := F) (u := (1, 0))
    (fun y hy ↦ by simpa using hD y 0 (by simpa using hy)) ?_
    (fun y _ ↦ transverseDilation_zero y)
    (fun y hy ↦ by
      have h := (hΨ y hy).comp y ℓ.differentiableAt
      unfold F
      simp only [Function.comp_def] at h
      fun_prop) ?_ ?_ hU hWU (by simpa using hzU 0 left_mem_uIcc) hzU
  · intro s hs
    exact ((hD z s (hzU s hs)).continuousAt.eventually (hU.mem_nhds (hzU s hs))).mono (hD z)
  · intro _ _
    refine ⟨univ, univ_mem, fun x _ y _ h ↦ ?_⟩
    have he : ℓ x = ℓ y := congrArg Prod.fst h
    have h' := congrArg Prod.snd h
    simp only [F, he] at h'
    exact sub_left_inj.mp (smul_right_injective E (Real.exp_ne_zero _) h')
  · intro y _
    refine Eventually.of_forall fun s ↦ ?_
    apply Prod.ext
    · simp [F, apply_transverseDilation hu]
    · simp only [F, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
      rw [transverseDilation_sub_smul hu, apply_transverseDilation hu, smul_smul, ← Real.exp_add]
      rw [show -Ψ (ℓ y + s) + (Ψ (ℓ y + s) - Ψ (ℓ y)) = -Ψ (ℓ y) by ring]

/-- **The flow of the transverse dilation field** of a differentiable profile is the explicit map
`z ↦ z + t • u + (exp (Ψ(ℓ z + t) - Ψ(ℓ z)) - 1) • (z - ℓ z • u)`. -/
@[simp]
theorem flowOf_transverseDilationField (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ) (t : ℝ) (z : E) :
    flowOf (I := 𝓘(ℝ, E)) (transverseDilationField u ℓ Ψ) t z = transverseDilation u ℓ Ψ t z :=
  (flowOf_eq_transverseDilation_of_eqOn hu (fun _ _ ↦ hΨ _) isOpen_univ (Set.eqOn_refl _ _)
    (fun _ _ ↦ mem_univ _)).2

/-- The transverse dilation field of a differentiable profile is complete. -/
theorem isCompleteVectorField_transverseDilationField (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) (transverseDilationField u ℓ Ψ) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve
    fun z ↦ ⟨_, transverseDilation_zero z,
      isMIntegralCurve_transverseDilation hu hΨ z⟩

/-- **The derivative along the axis.** At a point `s • u` of the axis, the time-`t` map of a
profile for which `r ↦ Ψ (r + t) - Ψ r` is continuous at `s` has derivative
`w ↦ w + (exp (Ψ(s + t) - Ψ(s)) - 1) • (w - ℓ w • u)`: the identity on `u` and the dilation by
`exp (Ψ(s + t) - Ψ(s))` on `ker ℓ`. -/
theorem hasFDerivAt_transverseDilation_smul (hu : ℓ u = 1) {s t : ℝ}
    (hΨ : ContinuousAt (fun r ↦ Ψ (r + t) - Ψ r) s) :
    HasFDerivAt (transverseDilation u ℓ Ψ t)
      (1 + (Real.exp (Ψ (s + t) - Ψ s) - 1) • (1 - ℓ.smulRight u)) (s • u) := by
  set P : E →L[ℝ] E := 1 - ℓ.smulRight u
  have hP (z : E) : P z = z - ℓ z • u := by simp [P]
  have hPs : P (s • u) = 0 := by simp [hP, hu]
  have hℓ : ℓ (s • u) = s := by simp [hu]
  rw [← hℓ] at hΨ
  -- The transverse coordinate vanishes on the axis, so continuity of its coefficient suffices.
  have hc : ContinuousAt (fun z : E ↦ Real.exp (Ψ (ℓ z + t) - Ψ (ℓ z)) - 1) (s • u) :=
    (hΨ.comp ℓ.continuous.continuousAt).rexp.sub continuousAt_const
  have h := ((hasFDerivAt_id (s • u)).add_const (t • u)).add
    (P.hasFDerivAt.smul_of_eq_zero_right hc hPs)
  convert h using 1
  · ext z
    simp [transverseDilation_apply, hP]
  · ext w
    simp only [add_apply, one_apply_eq_self, smul_apply, hℓ, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply]

/-- **The derivative of the flow along the axis.** For differentiable `Ψ`, the time-`t` map of the
flow of the transverse dilation field has derivative
`w ↦ w + (exp (Ψ(s + t) - Ψ(s)) - 1) • (w - ℓ w • u)` at `s • u`. -/
theorem hasFDerivAt_flowOf_transverseDilationField (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ)
    (s t : ℝ) :
    HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) (transverseDilationField u ℓ Ψ) t)
      (1 + (Real.exp (Ψ (s + t) - Ψ s) - 1) • (1 - ℓ.smulRight u)) (s • u) := by
  have hφ : flowOf (I := 𝓘(ℝ, E)) (transverseDilationField u ℓ Ψ) t = transverseDilation u ℓ Ψ t :=
    funext (flowOf_transverseDilationField hu hΨ t)
  rw [hφ]
  exact hasFDerivAt_transverseDilation_smul hu (by have := hΨ.continuous; fun_prop)

/-- Suppose `Ψ` is differentiable at `ℓ y` for each `y ∈ U`. If a field agrees with the dilation
field on an open set `U` containing the trajectory from `z` up to time `t`, the time-`t` maps agree
near `z`. -/
theorem flowOf_eventuallyEq_transverseDilation_of_eqOn (hu : ℓ u = 1)
    (hΨ : ∀ y ∈ U, DifferentiableAt ℝ Ψ (ℓ y))
    (hU : IsOpen U) (hWU : EqOn W (transverseDilationField u ℓ Ψ) U) {t : ℝ} {z : E}
    (hzU : ∀ τ ∈ uIcc 0 t, transverseDilation u ℓ Ψ τ z ∈ U) :
    flowOf (I := 𝓘(ℝ, E)) W t =ᶠ[𝓝 z] transverseDilation u ℓ Ψ t := by
  have hseg : MapsTo (fun s ↦ transverseDilation u ℓ Ψ s z) (uIcc 0 t) U := fun _ ↦ hzU _
  have hc (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ContinuousAt (fun p : E × ℝ ↦ transverseDilation u ℓ Ψ p.2 p.1) (z, s) := by
    have h := hseg.continuousAt_profile_sub (x := z) ℓ.continuous.continuousAt
      (fun r _ ↦ apply_transverseDilation hu r z) (fun y hy ↦ (hΨ y hy).continuousAt) hs
    unfold transverseDilation
    fun_prop
  exact (isCompact_uIcc.eventually_forall_mem_of_continuousWithinAt
    (F := fun y s ↦ transverseDilation u ℓ Ψ s y) subset_rfl hU
    (fun s hs ↦ (hc s hs).continuousWithinAt) hzU).mono fun _ hy ↦
      (flowOf_eq_transverseDilation_of_eqOn hu hΨ hU hWU hy).2

/-- **The derivative under locality.** Suppose `Ψ` is differentiable at `ℓ y` for each `y ∈ U`.
A field agreeing with the dilation field on the open neighbourhood `U` of the axis segment
from `s • u` to `(s + t) • u` has a
time-`t` map with derivative `w ↦ w + (exp (Ψ(s + t) - Ψ(s)) - 1) • (w - ℓ w • u)` at `s • u`. -/
theorem hasFDerivAt_flowOf_of_eqOn_transverseDilationField (hu : ℓ u = 1)
    (hΨ : ∀ y ∈ U, DifferentiableAt ℝ Ψ (ℓ y))
    (hU : IsOpen U) (hWU : EqOn W (transverseDilationField u ℓ Ψ) U) {s t : ℝ}
    (hsU : ∀ τ ∈ uIcc 0 t, (s + τ) • u ∈ U) :
    HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) W t)
      (1 + (Real.exp (Ψ (s + t) - Ψ s) - 1) • (1 - ℓ.smulRight u)) (s • u) := by
  have h₀ : ContinuousAt Ψ s := by
    simpa [hu] using (hΨ _ (hsU 0 left_mem_uIcc)).continuousAt
  have h₁ : ContinuousAt Ψ (s + t) := by
    simpa [hu] using (hΨ _ (hsU t right_mem_uIcc)).continuousAt
  exact (hasFDerivAt_transverseDilation_smul hu (by fun_prop)).congr_of_eventuallyEq
    (flowOf_eventuallyEq_transverseDilation_of_eqOn hu hΨ hU hWU fun τ hτ ↦ by
      simpa [transverseDilation_smul hu] using hsU τ hτ)

end Flow

section Realization

/-- **Realizing a transverse dilation.** For `s₀ < s₁` there are a smooth step `Ψ` from `0` to `1`
across `[s₀, s₁]` and a smooth field `Z`, vanishing outside the slab `s₀ < ℓ z < s₁` and on the axis
`ℝ • u`, such that for every `a` the field `u + a • Z` is the transverse dilation field of the
profile `s ↦ a * Ψ s`, and its time-`(s₁ - s₀)` map carries `s₀ • u` to `s₁ • u` with derivative
`w ↦ w + (exp a - 1) • (w - ℓ w • u)` there: the identity on `u` and the dilation by `exp a` on
`ker ℓ`. -/
theorem exists_contDiff_hasFDerivAt_flowOf_add_smul (hu : ℓ u = 1) {s₀ s₁ : ℝ} (h : s₀ < s₁) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ r ≤ s₀, Ψ r = 0) ∧ (∀ r, s₁ ≤ r → Ψ r = 1) ∧
      (∀ r ∉ Ioo s₀ s₁, deriv Ψ r = 0) ∧
      ∃ Z : E → E, ContDiff ℝ ∞ Z ∧ (∀ z, ℓ z ∉ Ioo s₀ s₁ → Z z = 0) ∧ (∀ s : ℝ, Z (s • u) = 0) ∧
        ∀ a : ℝ, (fun z ↦ u + a • Z z) = transverseDilationField u ℓ (fun s ↦ a * Ψ s) ∧
          flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + a • Z z) (s₁ - s₀) (s₀ • u) = s₁ • u ∧
          HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + a • Z z) (s₁ - s₀))
            (1 + (Real.exp a - 1) • (1 - ℓ.smulRight u)) (s₀ • u) := by
  obtain ⟨Ψ, hΨ, -, hΨ₀, hΨ₁, -, hΨ'⟩ := exists_contDiff_step h
  refine ⟨Ψ, hΨ, hΨ₀, hΨ₁, hΨ', fun z ↦ transverseDilationField u ℓ Ψ z - u,
    (contDiff_transverseDilationField (hΨ.of_le (by simp))).sub contDiff_const,
    fun z hz ↦ by simp [transverseDilationField_eq_of_deriv_eq_zero (hΨ' _ hz)],
    fun s ↦ by simp [hu], fun a ↦ ?_⟩
  have hV : (fun z ↦ u + a • (transverseDilationField u ℓ Ψ z - u)) =
      transverseDilationField u ℓ (fun s ↦ a * Ψ s) :=
    funext fun z ↦ (transverseDilationField_const_mul a z).symm
  have haΨ : Differentiable ℝ fun s ↦ a * Ψ s :=
    (hΨ.differentiable (by simp)).const_mul a
  refine ⟨hV, ?_, ?_⟩ <;> rw [hV]
  · simp [hu, haΨ]
  · simpa [hΨ₀ s₀ le_rfl, hΨ₁ s₁ le_rfl] using
      hasFDerivAt_flowOf_transverseDilationField hu haΨ s₀ (s₁ - s₀)

/-- **The cut-off dilation along the axis.** Suppose `u + a • Z` is the transverse dilation
field of the profile `s ↦ a * Ψ s` with `Ψ` differentiable and `Ψ σ - Ψ 0 = 1`. Suppose `Z` is `C¹`
and vanishes outside the slab `s₀ < ℓ z < s₁`, and let `χ` be a `C¹` cutoff equal to `1`
near `[s₀, s₁] • u`. Then `u + a • (χ • Z)` is `C¹`, keeps the axis as a trajectory for all
time, and its time-`σ` map has derivative `1 + (exp a - 1) • (1 - ℓ.smulRight u)` at `0`. -/
theorem hasFDerivAt_flowOf_add_smul_cutoff (hℓ : ℓ u = 1)
    (hΨ : Differentiable ℝ Ψ) {s₀ s₁ σ : ℝ}
    (a : ℝ) (hstep : Ψ σ - Ψ 0 = 1) {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hZout : ∀ z, ℓ z ∉ Ioo s₀ s₁ → Z z = 0)
    (hTDF : ∀ z : E, transverseDilationField u ℓ (fun s ↦ a * Ψ s) z = u + a • Z z)
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ1 : ∀ s ∈ Icc s₀ s₁, s • u ∈ interior (χ ⁻¹' {1})) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
        (fun z : E ↦ (⟨z, u + a • (χ z • Z z)⟩ : TangentBundle 𝓘(ℝ, E) E)) ∧
      (∀ t : ℝ, (t, (0 : E)) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun z ↦ u + a • (χ z • Z z)) ∧
        flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + a • (χ z • Z z)) t 0 = t • u) ∧
      HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + a • (χ z • Z z)) σ)
        (1 + (Real.exp a - 1) • (1 - ℓ.smulRight u)) 0 := by
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z : E ↦ (⟨z, u + a • (χ z • Z z)⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const.add ((hχ.smul hZ).const_smul a))
  have haΨ : Differentiable ℝ fun s ↦ a * Ψ s :=
    hΨ.const_mul a
  -- The perturbed field is the dilation field of `s ↦ a * Ψ s` near the axis segment.
  set U₁ : Set E := interior (χ ⁻¹' {1}) ∪ ℓ ⁻¹' (Icc s₀ s₁)ᶜ
  have hwU : EqOn (fun z ↦ u + a • (χ z • Z z))
      (transverseDilationField u ℓ fun s ↦ a * Ψ s) U₁ := by
    intro z hz
    simp only [hTDF]
    rcases hz with hz | hz
    · have hχz := interior_subset hz
      rw [mem_preimage, mem_singleton_iff] at hχz
      rw [hχz, one_smul]
    · simp only [hZout z fun h ↦ hz (Ioo_subset_Icc_self h), smul_zero]
  have hU₁ : IsOpen U₁ :=
    isOpen_interior.union (isClosed_Icc.preimage ℓ.continuous).isOpen_compl
  have hseg (τ : ℝ) : (0 + τ) • u ∈ U₁ := by
    rw [zero_add]
    by_cases h : τ ∈ Icc s₀ s₁
    · exact Or.inl (hχ1 τ h)
    · exact Or.inr (by simpa [hℓ] using h)
  refine ⟨hw, fun t ↦ ?_, ?_⟩
  · have h := flowOf_eq_transverseDilation_of_eqOn hℓ (fun _ _ ↦ haΨ _) hU₁ hwU
      (t := t) (z := (0 : ℝ) • u) fun τ _ ↦ by
        rw [transverseDilation_smul hℓ]
        exact hseg τ
    rw [transverseDilation_smul hℓ, zero_add, zero_smul] at h
    exact h
  · have h := hasFDerivAt_flowOf_of_eqOn_transverseDilationField hℓ (fun _ _ ↦ haΨ _) hU₁ hwU
      (t := σ) (fun τ _ ↦ hseg τ)
    rwa [zero_add, zero_smul, ← mul_sub, hstep, mul_one] at h

end Realization

end TauCeti
