/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Flow.Transverse.Profile
import TauCeti.Topology.Compactness.Compact

/-!
# Transverse shifts in a flow box

In a flow box a nonvanishing vector field is a constant field `u` on a real normed space `E`. Fix
a continuous linear functional `ℓ` with `ℓ u = 1`, so that `s = ℓ z` is the time coordinate along
`u` and `P z = z - ℓ z • u` is the transverse coordinate in `ker ℓ`.
For differentiable `Ψ : ℝ → ℝ` and `w : E`, the **transverse shift field**

`V_w(z) = u + Ψ'(ℓ z) • (w - ℓ w • u)`  (`TauCeti.transverseShiftField u ℓ Ψ w`)

keeps the speed `1` in the time coordinate and pushes the transverse coordinate in the direction
`P w` at the rate `Ψ'(s)`. Its flow is explicit (`TauCeti.flowOf_transverseShiftField`):

`φ_t(z) = z + t • u + (Ψ(ℓ z + t) - Ψ(ℓ z)) • (w - ℓ w • u)`

(`TauCeti.transverseShift u ℓ Ψ w t z`). The time coordinate advances by `t` and the transverse
coordinate is translated by `(Ψ(ℓ z + t) - Ψ(ℓ z)) • P w`. In particular the field is complete
(`TauCeti.isCompleteVectorField_transverseShiftField`), and for a step `Ψ` from `0` to `1` the
time map across the slab where `Ψ' ≠ 0` is the translation by `P w` followed by the flow of `u`
(`TauCeti.transverseShift_eq_add_add`). The field depends linearly on `w` up to the constant `u`,
and its time maps have the regularity of the profile jointly in `w`, the time and the point
(`TauCeti.contDiff_transverseShift_uncurry`), with derivative `(Ψ(ℓ z + t) - Ψ(ℓ z)) • P` in `w`
(`TauCeti.hasFDerivAt_transverseShift_param`). Only the field near a trajectory segment matters:
any field agreeing with the shift field on an open set `U` containing the segment `φ_τ(z)` for
`τ ∈ uIcc 0 t` has the same time-`t` map near `z` if `Ψ` is differentiable at each
`ℓ y` with `y ∈ U`
(`TauCeti.flowOf_eventuallyEq_transverseShift_of_eqOn`).

Subtracting `Ψ(s) • P w` from the transverse coordinate leaves it constant along each solution.
Together with the time coordinate this gives a differentiable injection into `ℝ × E`, so
`TauCeti.flowOf_eq_of_eqOn_of_straightening` proves uniqueness even when `Ψ'` is discontinuous.

**Cut-off shifts along an axis segment.** Let `σ > 0` and let `v` on a finite-dimensional space be
equal to `u` on an open set `U` containing the axis segment `[0, σ] • u`, as in a chart
straightening a vector field along a trajectory. There is a smooth compactly supported family of
linear maps `Z : E → (E →L[ℝ] E)`, supported in `U` and in the middle third
`σ / 3 < ℓ z < 2 σ / 3` of the slab, such that for all small `w` and `z` the trajectory of `z` under
the field `x ↦ v x + Z x w` stays in `U` up to time `σ`, and its time-`σ` map is

`z ↦ z + σ • u + (w - ℓ w • u)`

(`TauCeti.exists_contDiff_flowOf_add_apply_eq`). The family is linear in the parameter `w`, equal
to `v` at `w = 0`, and its time-`σ` map is the time-`σ` map of `u` followed by a translation in the
transverse direction `P w`. Its derivative in `w` is the projection `P = 1 - ℓ.smulRight u` onto
`ker ℓ`, which is onto `ker ℓ`: these variations move the time-`σ` image of a point in every
direction transverse to the field. This is the property used in the Kupka–Smale theorem to make
the fixed-point equation of the return map of a closed orbit transverse by a finite-dimensional
family of perturbations, whereas the dilations of
`TauCeti.Geometry.Manifold.Flow.Transverse.Dilation` keep the orbit and rescale its linearized
return map.

## Main definitions

* `TauCeti.transverseShiftField u ℓ Ψ w`: the field `z ↦ u + Ψ'(ℓ z) • (w - ℓ w • u)`.
* `TauCeti.transverseShift u ℓ Ψ w t`: its explicit time-`t` map.

## Main results

* `TauCeti.flowOf_transverseShiftField`: the maximal flow of the shift field is `transverseShift`.
* `TauCeti.isCompleteVectorField_transverseShiftField`: the shift field is complete.
* `TauCeti.hasFDerivAt_transverseShift`, `TauCeti.hasFDerivAt_transverseShift_param`,
  `TauCeti.contDiff_transverseShift_uncurry`: the derivatives of the time maps in the point and in
  the parameter, and joint regularity for `C^n` profiles.
* `TauCeti.flowOf_eq_transverseShift_of_eqOn`,
  `TauCeti.flowOf_eventuallyEq_transverseShift_of_eqOn`: the same time map at and near the initial
  point for any field agreeing with the shift field near a trajectory segment.
* `TauCeti.exists_contDiff_flowOf_add_apply_eq`: when `σ > 0` there is a smooth compactly supported
  family of variations, linear in the parameter `w`, of a field equal to `u` near an axis segment.
  Its time-`σ` maps near `0` are `z ↦ z + σ • u + (w - ℓ w • u)`.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2 (local perturbations of closed orbits in flow boxes).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Metric Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Definitions

variable (u : E) (ℓ : E →L[ℝ] ℝ) (Ψ : ℝ → ℝ)

/-- The **transverse shift field** `z ↦ u + Ψ'(ℓ z) • (w - ℓ w • u)`. When `ℓ u = 1` it moves
the time coordinate `ℓ z` at speed `1` and pushes the transverse coordinate `z - ℓ z • u` in the
direction `w - ℓ w • u` at the rate `Ψ'(ℓ z)`; where `Ψ' = 0` it is the constant field `u`. -/
def transverseShiftField (w z : E) : E :=
  u + deriv Ψ (ℓ z) • (w - ℓ w • u)

theorem transverseShiftField_apply (w z : E) :
    transverseShiftField u ℓ Ψ w z = u + deriv Ψ (ℓ z) • (w - ℓ w • u) :=
  (rfl)

/-- The explicit time-`t` map `z ↦ z + t • u + (Ψ(ℓ z + t) - Ψ(ℓ z)) • (w - ℓ w • u)` of the
transverse shift field (`TauCeti.flowOf_transverseShiftField`). -/
def transverseShift (w : E) (t : ℝ) (z : E) : E :=
  z + t • u + (Ψ (ℓ z + t) - Ψ (ℓ z)) • (w - ℓ w • u)

theorem transverseShift_apply (w : E) (t : ℝ) (z : E) :
    transverseShift u ℓ Ψ w t z = z + t • u + (Ψ (ℓ z + t) - Ψ (ℓ z)) • (w - ℓ w • u) :=
  (rfl)

end Definitions

variable {u : E} {ℓ : E →L[ℝ] ℝ} {Ψ : ℝ → ℝ}

section Field

/-- Where `Ψ'` vanishes, the transverse shift field is the constant field `u`. -/
theorem transverseShiftField_eq_of_deriv_eq_zero (w : E) {z : E} (h : deriv Ψ (ℓ z) = 0) :
    transverseShiftField u ℓ Ψ w z = u := by
  simp [transverseShiftField_apply, h]

/-- The shift field in the direction `0` is the constant field `u`. -/
@[simp]
theorem transverseShiftField_zero (z : E) : transverseShiftField u ℓ Ψ 0 z = u := by
  simp [transverseShiftField_apply]

/-- A `C^(n+1)` profile gives a transverse shift field that is `C^n` jointly in the direction and
the point. -/
theorem contDiff_transverseShiftField_uncurry {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) :
    ContDiff ℝ n fun p : E × E ↦ transverseShiftField u ℓ Ψ p.1 p.2 :=
  contDiff_const.add ((hΨ.deriv'.comp (ℓ.contDiff.comp contDiff_snd)).smul
    (contDiff_fst.sub ((ℓ.contDiff.comp contDiff_fst).smul contDiff_const)))

/-- A `C^(n+1)` profile gives a `C^n` transverse shift field. -/
theorem contDiff_transverseShiftField {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) (w : E) :
    ContDiff ℝ n (transverseShiftField u ℓ Ψ w) :=
  (contDiff_transverseShiftField_uncurry hΨ).comp (contDiff_const.prodMk contDiff_id)

/-- A `C^(n+1)` profile gives a `C^n` transverse shift field, as a section of the tangent
bundle. -/
theorem contMDiff_transverseShiftField {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) (w : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun z : E ↦ (⟨z, (transverseShiftField u ℓ Ψ w z : E)⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff (V := transverseShiftField u ℓ Ψ w) |>.mpr
    (contDiff_transverseShiftField hΨ w)

end Field

section Map

/-- The time-`t` map advances the time coordinate by `t`. -/
@[simp]
theorem apply_transverseShift (hu : ℓ u = 1) (w : E) (t : ℝ) (z : E) :
    ℓ (transverseShift u ℓ Ψ w t z) = ℓ z + t := by
  simp [transverseShift_apply, hu]

/-- The shift in the direction `0` is the flow of the constant field `u`. -/
@[simp]
theorem transverseShift_zero (t : ℝ) (z : E) : transverseShift u ℓ Ψ 0 t z = z + t • u := by
  simp [transverseShift_apply]

/-- If `Ψ` takes the same value at `ℓ z` and `ℓ z + t`, the time-`t` map translates `z` by
`t • u`, as the flow of the constant field `u` does. -/
theorem transverseShift_eq_add_smul (w : E) {t : ℝ} {z : E} (h : Ψ (ℓ z + t) = Ψ (ℓ z)) :
    transverseShift u ℓ Ψ w t z = z + t • u := by
  simp [transverseShift_apply, h]

/-- At time `0` the map `transverseShift` is the identity. -/
@[simp]
theorem transverseShift_time_zero (w z : E) : transverseShift u ℓ Ψ w 0 z = z :=
  (transverseShift_eq_add_smul w (by simp)).trans (by simp)

/-- **Crossing the slab.** If `Ψ` is `0` at `ℓ z` and `1` at `ℓ z + t`, the time-`t` map is the
flow of `u` followed by the translation by `w - ℓ w • u`. -/
theorem transverseShift_eq_add_add (w : E) {t : ℝ} {z : E} (h₀ : Ψ (ℓ z) = 0)
    (h₁ : Ψ (ℓ z + t) = 1) :
    transverseShift u ℓ Ψ w t z = z + t • u + (w - ℓ w • u) := by
  simp [transverseShift_apply, h₀, h₁]

/-- The time derivative of the transverse shift at `t` only requires the profile
to be differentiable at the final clock value `ℓ z + t`. -/
theorem hasDerivAt_transverseShift (hu : ℓ u = 1) (w z : E) {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (ℓ z + t)) :
    HasDerivAt (fun s ↦ transverseShift u ℓ Ψ w s z)
      (transverseShiftField u ℓ Ψ w (transverseShift u ℓ Ψ w t z)) t := by
  have hc := (hΨ.hasDerivAt.comp_const_add (ℓ z) t).sub_const (Ψ (ℓ z))
  have h : HasDerivAt (fun t ↦ transverseShift u ℓ Ψ w t z)
      (u + deriv Ψ (ℓ z + t) • (w - ℓ w • u)) t := by
    have h₁ := ((hasDerivAt_id t).smul_const u).const_add z
    convert h₁.add (hc.smul_const (w - ℓ w • u)) using 1
    · funext t
      simp [transverseShift_apply, add_assoc]
    · simp
  refine h.congr_deriv ?_
  rw [transverseShiftField_apply, apply_transverseShift hu]

/-- Each orbit `t ↦ transverseShift u ℓ Ψ w t z` of a differentiable profile is an integral curve
of the transverse shift field. -/
theorem isMIntegralCurve_transverseShift (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ) (w z : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ transverseShift u ℓ Ψ w t z)
      (transverseShiftField u ℓ Ψ w) :=
  isMIntegralCurve_iff_isIntegralCurve.mpr fun _ ↦ hasDerivAt_transverseShift hu w z (hΨ _)

/-- **The derivative in the point.** The time-`t` map of a profile differentiable at `ℓ z` and
`ℓ z + t` has derivative `ζ ↦ ζ + (Ψ'(ℓ z + t) - Ψ'(ℓ z)) ℓ ζ • (w - ℓ w • u)` at `z`. -/
theorem hasFDerivAt_transverseShift (w : E) {t : ℝ} {z : E} (hΨz : DifferentiableAt ℝ Ψ (ℓ z))
    (hΨzt : DifferentiableAt ℝ Ψ (ℓ z + t)) :
    HasFDerivAt (transverseShift u ℓ Ψ w t)
      (1 + (deriv Ψ (ℓ z + t) - deriv Ψ (ℓ z)) • ℓ.smulRight (w - ℓ w • u)) z := by
  have hc : HasFDerivAt (fun x : E ↦ Ψ (ℓ x + t) - Ψ (ℓ x))
      ((deriv Ψ (ℓ z + t) - deriv Ψ (ℓ z)) • ℓ) z := by
    have h := (hΨzt.hasDerivAt.comp_hasFDerivAt z (ℓ.hasFDerivAt.add_const t)).sub
      (hΨz.hasDerivAt.comp_hasFDerivAt z ℓ.hasFDerivAt)
    rwa [← sub_smul] at h
  convert ((hasFDerivAt_id z).add_const (t • u)).add (hc.smul_const (w - ℓ w • u)) using 1
  · funext x
    simp [transverseShift_apply]
  · ext ζ
    simp [mul_smul]

/-- Where `Ψ'` vanishes at both ends, the time-`t` map has derivative the identity. -/
theorem hasFDerivAt_transverseShift_of_deriv_eq_zero (w : E) {t : ℝ} {z : E}
    (hΨz : DifferentiableAt ℝ Ψ (ℓ z)) (hΨzt : DifferentiableAt ℝ Ψ (ℓ z + t))
    (h₀ : deriv Ψ (ℓ z) = 0) (h₁ : deriv Ψ (ℓ z + t) = 0) :
    HasFDerivAt (transverseShift u ℓ Ψ w t) (1 : E →L[ℝ] E) z := by
  simpa [h₀, h₁] using hasFDerivAt_transverseShift w hΨz hΨzt

/-- **The derivative in the direction.** The time-`t` map is affine in the direction `w`, with
linear part `(Ψ(ℓ z + t) - Ψ(ℓ z)) • (1 - ℓ.smulRight u)`. -/
theorem hasFDerivAt_transverseShift_param (w : E) (t : ℝ) (z : E) :
    HasFDerivAt (fun w ↦ transverseShift u ℓ Ψ w t z)
      ((Ψ (ℓ z + t) - Ψ (ℓ z)) • (1 - ℓ.smulRight u)) w := by
  have h := ((1 - ℓ.smulRight u).hasFDerivAt (x := w)).const_smul (Ψ (ℓ z + t) - Ψ (ℓ z))
  convert h.const_add (z + t • u) using 1
  funext w
  simp [transverseShift_apply]

/-- A `C^n` profile gives time maps that are `C^n` jointly in the direction, the time and the
point. -/
theorem contDiff_transverseShift_uncurry {n : WithTop ℕ∞} (hΨ : ContDiff ℝ n Ψ) :
    ContDiff ℝ n fun p : E × ℝ × E ↦ transverseShift u ℓ Ψ p.1 p.2.1 p.2.2 := by
  have hz : ContDiff ℝ n fun p : E × ℝ × E ↦ p.2.2 := contDiff_snd.comp contDiff_snd
  have ht : ContDiff ℝ n fun p : E × ℝ × E ↦ p.2.1 := contDiff_fst.comp contDiff_snd
  exact (hz.add (ht.smul contDiff_const)).add
    (((hΨ.comp ((ℓ.contDiff.comp hz).add ht)).sub (hΨ.comp (ℓ.contDiff.comp hz))).smul
      (contDiff_fst.sub ((ℓ.contDiff.comp contDiff_fst).smul contDiff_const)))

end Map

section Flow

variable {W : E → E} {U : Set E}

/-- **Locality at a point.** Let `W` agree with the transverse shift field on an open set
`U` containing the trajectory segment from `z` to its time-`t` image. Suppose `Ψ` is differentiable
at every `ℓ y` for `y ∈ U`. Then the flow of `W` is defined at `(t, z)` and carries `z` to the same
point `transverseShift u ℓ Ψ w t z`. -/
theorem flowOf_eq_transverseShift_of_eqOn (hu : ℓ u = 1)
    (hΨ : ∀ y ∈ U, DifferentiableAt ℝ Ψ (ℓ y)) {w : E}
    (hU : IsOpen U) (hWU : EqOn W (transverseShiftField u ℓ Ψ w) U) {t : ℝ} {z : E}
    (hzU : ∀ τ ∈ uIcc 0 t, transverseShift u ℓ Ψ w τ z ∈ U) :
    (t, z) ∈ flowDomain (I := 𝓘(ℝ, E)) W ∧
      flowOf (I := 𝓘(ℝ, E)) W t z = transverseShift u ℓ Ψ w t z := by
  let F : E → ℝ × E := fun y ↦ (ℓ y, y - ℓ y • u - Ψ (ℓ y) • (w - ℓ w • u))
  have hD (y : E) (s : ℝ) (hs : transverseShift u ℓ Ψ w s y ∈ U) :=
    hasDerivAt_transverseShift hu w y (t := s) (by
      simpa only [apply_transverseShift hu] using hΨ _ hs)
  refine flowOf_eq_of_eqOn_of_straightening (f := F) (u := (1, 0))
    (fun y hy ↦ by simpa using hD y 0 (by simpa using hy)) ?_
    (fun y _ ↦ transverseShift_time_zero w y)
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
    simpa only [F, he, sub_left_inj] using congrArg Prod.snd h
  · intro y _
    refine Eventually.of_forall fun s ↦ ?_
    ext <;> simp [F, transverseShift_apply, hu, add_smul, sub_smul]
    abel

/-- **The flow of the transverse shift field** of a differentiable profile is the explicit map
`z ↦ z + t • u + (Ψ(ℓ z + t) - Ψ(ℓ z)) • (w - ℓ w • u)`. -/
@[simp]
theorem flowOf_transverseShiftField (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ) (w : E) (t : ℝ)
    (z : E) :
    flowOf (I := 𝓘(ℝ, E)) (transverseShiftField u ℓ Ψ w) t z = transverseShift u ℓ Ψ w t z :=
  (flowOf_eq_transverseShift_of_eqOn hu (fun _ _ ↦ hΨ _) isOpen_univ (Set.eqOn_refl _ _)
    (fun _ _ ↦ mem_univ _)).2

/-- The transverse shift field of a differentiable profile is complete. -/
theorem isCompleteVectorField_transverseShiftField (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ)
    (w : E) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) (transverseShiftField u ℓ Ψ w) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve
    fun z ↦ ⟨_, transverseShift_time_zero w z,
      isMIntegralCurve_transverseShift hu hΨ w z⟩

/-- **Locality near a point.** Let `W` agree with the transverse shift field on an open set
`U` containing the trajectory segment from `z` to its time-`t` image. Suppose `Ψ` is differentiable
at every `ℓ y` for `y ∈ U`. Then near `z` the time-`t` map of `W` is the explicit map
`transverseShift u ℓ Ψ w t`. -/
theorem flowOf_eventuallyEq_transverseShift_of_eqOn (hu : ℓ u = 1)
    (hΨ : ∀ y ∈ U, DifferentiableAt ℝ Ψ (ℓ y)) {w : E}
    (hU : IsOpen U) (hWU : EqOn W (transverseShiftField u ℓ Ψ w) U) {t : ℝ} {z : E}
    (hzU : ∀ τ ∈ uIcc 0 t, transverseShift u ℓ Ψ w τ z ∈ U) :
    flowOf (I := 𝓘(ℝ, E)) W t =ᶠ[𝓝 z] transverseShift u ℓ Ψ w t := by
  have hseg : MapsTo (fun s ↦ transverseShift u ℓ Ψ w s z) (uIcc 0 t) U := fun _ ↦ hzU _
  have hc (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ContinuousAt (fun p : E × ℝ ↦ transverseShift u ℓ Ψ w p.2 p.1) (z, s) := by
    have h := hseg.continuousAt_profile_sub (x := z) ℓ.continuous.continuousAt
      (fun r _ ↦ apply_transverseShift hu w r z) (fun y hy ↦ (hΨ y hy).continuousAt) hs
    unfold transverseShift
    fun_prop
  exact (isCompact_uIcc.eventually_forall_mem_of_continuousWithinAt
    (F := fun y s ↦ transverseShift u ℓ Ψ w s y) subset_rfl hU
    (fun s hs ↦ (hc s hs).continuousWithinAt) hzU).mono fun _ hy ↦
      (flowOf_eq_transverseShift_of_eqOn hu hΨ hU hWU hy).2

end Flow

section Realization

variable [FiniteDimensional ℝ E] {U : Set E}

omit [FiniteDimensional ℝ E] in
/-- The points of the trajectory segments of the shift field starting near the axis stay near the
axis: `transverseShift u ℓ Ψ w τ z` is within `‖z‖ + 2 ‖P‖ ‖w‖` of `τ • u` when `|Ψ| ≤ 1`, for the
transverse projection `P = 1 - ℓ.smulRight u`. -/
private theorem dist_transverseShift_smul_le (hΨb : ∀ r, |Ψ r| ≤ 1) (w : E) (τ : ℝ) (z : E) :
    dist (transverseShift u ℓ Ψ w τ z) (τ • u) ≤ ‖z‖ + 2 * ‖1 - ℓ.smulRight u‖ * ‖w‖ := by
  have hc : |Ψ (ℓ z + τ) - Ψ (ℓ z)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hΨb (ℓ z + τ), hΨb (ℓ z)])
  have h : transverseShift u ℓ Ψ w τ z - τ • u =
      z + (Ψ (ℓ z + τ) - Ψ (ℓ z)) • (1 - ℓ.smulRight u) w := by
    have hP : (1 - ℓ.smulRight u) w = w - ℓ w • u := by simp
    rw [hP, transverseShift_apply]
    abel
  rw [dist_eq_norm, h]
  calc ‖z + (Ψ (ℓ z + τ) - Ψ (ℓ z)) • (1 - ℓ.smulRight u) w‖
      ≤ ‖z‖ + |Ψ (ℓ z + τ) - Ψ (ℓ z)| * ‖(1 - ℓ.smulRight u) w‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]
        exact norm_add_le _ _
    _ ≤ ‖z‖ + 2 * (‖1 - ℓ.smulRight u‖ * ‖w‖) := by
        gcongr
        exact (1 - ℓ.smulRight u).le_opNorm w
    _ = ‖z‖ + 2 * ‖1 - ℓ.smulRight u‖ * ‖w‖ := by ring

omit [FiniteDimensional ℝ E] in
/-- Where `v = u`, the field `x ↦ v x + χ x • Ψ'(ℓ x) • (w - ℓ w • u)` is the shift field of `Ψ` in
the direction `w` at the points near which `χ = 1`, and at the points outside the closed slab
`a ≤ ℓ x ≤ b` when `Ψ'` vanishes outside `(a, b)`. -/
private theorem eqOn_add_apply_transverseShiftField {v : E → E} (hvU : ∀ z ∈ U, v z = u)
    {a b : ℝ} (hΨ' : ∀ r ∉ Ioo a b, deriv Ψ r = 0) (χ : E → ℝ) (w : E) :
    EqOn (fun x ↦ v x + (χ x • (deriv Ψ (ℓ x) • (1 - ℓ.smulRight u))) w)
      (transverseShiftField u ℓ Ψ w) (U ∩ (interior (χ ⁻¹' {1}) ∪ ℓ ⁻¹' (Icc a b)ᶜ)) := by
  rintro x ⟨hxU, hx⟩
  simp only [transverseShiftField_apply, hvU x hxU, add_right_inj]
  rcases hx with hx | hx
  · have hχx := interior_subset hx
    rw [mem_preimage, mem_singleton_iff] at hχx
    simp [hχx]
  · simp [hΨ' _ fun h ↦ hx (Ioo_subset_Icc_self h)]

omit [FiniteDimensional ℝ E] in
/-- A trajectory segment of the shift field staying within `min ε₀ ε₁` of the axis lies in a set
`A` containing the `ε₀`-thickening of the axis segment `[0, σ] • u`, and lies near the axis segment
`[a - ℓ z, b - ℓ z] • u` while it crosses the slab `a ≤ ℓ x ≤ b`. -/
private theorem transverseShift_mem_inter_union (hu : ℓ u = 1) {w z : E} {σ a b ε₀ ε₁ : ℝ}
    {A B : Set E} (hA : thickening ε₀ ((fun s : ℝ ↦ s • u) '' Icc 0 σ) ⊆ A)
    (hB : thickening ε₁ ((fun s : ℝ ↦ s • u) '' Icc (a - ℓ z) (b - ℓ z)) ⊆ B)
    (hnear : ∀ τ, dist (transverseShift u ℓ Ψ w τ z) (τ • u) < min ε₀ ε₁) {τ : ℝ}
    (hτ : τ ∈ Icc 0 σ) :
    transverseShift u ℓ Ψ w τ z ∈ A ∩ (B ∪ ℓ ⁻¹' (Icc a b)ᶜ) := by
  refine ⟨hA (mem_thickening_iff.2 ⟨τ • u, ⟨τ, hτ, rfl⟩, (hnear τ).trans_le (min_le_left _ _)⟩),
    ?_⟩
  by_cases hs : ℓ (transverseShift u ℓ Ψ w τ z) ∈ Icc a b
  · rw [apply_transverseShift hu] at hs
    exact Or.inl (hB (mem_thickening_iff.2 ⟨τ • u, ⟨τ, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      rfl⟩, (hnear τ).trans_le (min_le_right _ _)⟩))
  · exact Or.inr hs

/-- **Realizing transverse shifts.** Let `v` be a field on a finite-dimensional space, equal to
the constant field `u` on an open set `U` containing the axis segment `[0, σ] • u`, with
`ℓ u = 1` and `σ > 0`. There is a smooth compactly supported family `Z : E → (E →L[ℝ] E)` of linear
maps, supported in `U` and vanishing outside the middle third `σ / 3 < ℓ z < 2 σ / 3` of the slab,
such that for all `w` and `z` of norm less than some `δ > 0` the time-`σ` map of the field
`x ↦ v x + Z x w` is defined at `z`, the trajectory of `z` stays in `U` up to time `σ`, and the
time-`σ` map carries `z` to `z + σ • u + (w - ℓ w • u)`. -/
theorem exists_contDiff_flowOf_add_apply_eq (hu : ℓ u = 1) {v : E → E}
    (hU : IsOpen U) (hvU : ∀ z ∈ U, v z = u) {σ : ℝ} (hσ : 0 < σ)
    (hσU : ∀ τ ∈ Icc 0 σ, τ • u ∈ U) :
    ∃ Z : E → E →L[ℝ] E, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ U ∧
      (∀ z, ℓ z ∉ Ioo (σ / 3) (2 * σ / 3) → Z z = 0) ∧
      ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ →
        (σ, z) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) ∧
          (∀ τ ∈ Icc 0 σ, flowOf (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) τ z ∈ U) ∧
          flowOf (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) σ z = z + σ • u + (w - ℓ w • u) := by
  set P : E →L[ℝ] E := 1 - ℓ.smulRight u
  -- A smooth step `Ψ` from `0` to `1` across the middle third `[σ / 3, 2σ / 3]` of the segment, and
  -- a cutoff `χ`, supported in `U`, equal to `1` near the axis segment `[σ / 6, 5σ / 6] • u`.
  obtain ⟨Ψ, hΨ, hΨb, hΨ₀, hΨ₁, -, hΨ'⟩ := exists_contDiff_step (by linarith : σ / 3 < 2 * σ / 3)
  have hseg (c d : ℝ) : IsCompact ((fun s : ℝ ↦ s • u) '' Icc c d) :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  have hK₁U : (fun s : ℝ ↦ s • u) '' Icc (σ / 6) (5 * σ / 6) ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hσU s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨χ, hχ, -, hχ1, hχc, hχU⟩ := (hseg _ _).exists_contDiff_cutoff hU hK₁U
  set Z : E → E →L[ℝ] E := fun x ↦ χ x • (deriv Ψ (ℓ x) • P)
  have hZ : ContDiff ℝ ∞ Z :=
    hχ.smul ((((contDiff_infty_iff_deriv.1 hΨ).2).comp ℓ.contDiff).smul contDiff_const)
  -- Thickenings of the axis segments `[0, σ] • u` inside `U` and `[σ / 6, 5σ / 6] • u` inside the
  -- region where `χ = 1`, and the size `δ` of the parameters and points.
  obtain ⟨ε₀, hε₀, h₀⟩ := (hseg 0 σ).exists_thickening_subset_open hU (MapsTo.image_subset hσU)
  obtain ⟨ε₁, hε₁, h₁⟩ := (hseg _ _).exists_thickening_subset_open isOpen_interior hχ1
  set δ : ℝ := min (min ε₀ ε₁ / (1 + 2 * ‖P‖)) (σ / 6 / (‖ℓ‖ + 1))
  have hδ : 0 < δ := lt_min (div_pos (lt_min hε₀ hε₁) (by positivity)) (by positivity)
  refine ⟨Z, hZ, hχc.smul_right, (tsupport_smul_subset_left _ _).trans hχU,
    fun z hz ↦ by simp [Z, hΨ' (ℓ z) hz], δ, hδ, fun w z hw hz ↦ ?_⟩
  -- The time coordinate of `z` is less than `σ / 6` in absolute value, and the trajectory segment
  -- of the shift field from `z` stays within `min ε₀ ε₁` of the axis.
  have hℓz : |ℓ z| ≤ ‖ℓ‖ * ‖z‖ := by simpa using ℓ.le_opNorm z
  have hzσ : ‖z‖ * (‖ℓ‖ + 1) < σ / 6 :=
    (lt_div_iff₀ (by positivity)).1 (hz.trans_le (min_le_right _ _))
  obtain ⟨hℓz₁, hℓz₂⟩ : -(σ / 6) < ℓ z ∧ ℓ z < σ / 6 :=
    abs_lt.1 (by nlinarith [norm_nonneg ℓ, norm_nonneg z])
  have hnear (τ : ℝ) : dist (transverseShift u ℓ Ψ w τ z) (τ • u) < min ε₀ ε₁ := by
    refine (dist_transverseShift_smul_le hΨb w τ z).trans_lt ?_
    calc ‖z‖ + 2 * ‖P‖ * ‖w‖ < (1 + 2 * ‖P‖) * δ := by
          nlinarith [norm_nonneg P, mul_le_mul_of_nonneg_left hw.le (norm_nonneg P)]
      _ ≤ min ε₀ ε₁ := (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  -- Up to every time `τ ∈ [0, σ]` the field agrees with the shift field along the trajectory, so
  -- the trajectory is that of the shift field, which stays within `ε₀` of the axis, hence in `U`.
  have hτ (τ : ℝ) (hτσ : τ ∈ Icc 0 σ) :
      (τ, z) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) ∧
        flowOf (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) τ z = transverseShift u ℓ Ψ w τ z :=
    flowOf_eq_transverseShift_of_eqOn hu (fun _ _ ↦ hΨ.differentiable (by simp) _)
      (hU.inter (isOpen_interior.union (isClosed_Icc.preimage ℓ.continuous).isOpen_compl))
      (eqOn_add_apply_transverseShiftField hvU hΨ' χ w) fun s hs ↦
        transverseShift_mem_inter_union hu h₀ ((thickening_subset_of_subset _ (image_mono
          (Icc_subset_Icc (by linarith) (by linarith)))).trans h₁) hnear
          (by rw [uIcc_of_le hτσ.1] at hs; exact ⟨hs.1, hs.2.trans hτσ.2⟩)
  have hσσ : σ ∈ Icc 0 σ := ⟨hσ.le, le_rfl⟩
  refine ⟨(hτ σ hσσ).1, fun τ hτ' ↦ ?_, (hτ σ hσσ).2.trans (transverseShift_eq_add_add w
    (hΨ₀ _ (by linarith)) (hΨ₁ _ (by linarith)))⟩
  rw [(hτ τ hτ').2]
  exact h₀ (mem_thickening_iff.2 ⟨τ • u, ⟨τ, hτ', rfl⟩, (hnear τ).trans_le (min_le_left _ _)⟩)

end Realization

end TauCeti
