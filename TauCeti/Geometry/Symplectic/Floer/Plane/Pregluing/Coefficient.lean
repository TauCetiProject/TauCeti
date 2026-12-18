/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# The coefficient field of the linearized operator along the pre-glued PSS plane

Let `u` be a map of the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end,
read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges exponentially to a one-periodic orbit
`x` of a Hamiltonian `H`, and let `v` be a Floer cylinder breaking off that end at `x`. Gluing the
broken plane `(u, v)` starts from the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the height `R - 1` of the end
and the translate `v(s - 2R, t)` beyond `R + 1`. The linear gluing estimates at the end of a plane
(`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing` and its
companions) take as hypotheses that the coefficient field of the linearized operator `D_{w_R}`
along `w_R` is glued from those of `D_u` and of the linearized operator `D_v` of the end datum
along `v`. This file checks these hypotheses
(`TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`);
the operator theorems built on them are in
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Linearization`.

* **The plane piece.** Read along `φ` through the jet coefficient of the transfer, the coefficient
  field of the linearized operator of the plane along a map `f` is the rotation of `J_e(t, f)`
  (`TauCeti.Floer.PSSPlane.endRotation`) composed with the coefficient field of the linearized
  operator of the end datum along `f ∘ φ`, up to the Floer operator of the end datum
  (`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift`). Beyond the height `0` the jet
  coefficient of the transfer is invertible with an inverse of norm at most `2`
  (`TauCeti.ConformalBandChart.norm_le_two_mul_norm_comp_transferCoeff_one`), which turns
  closeness read in the end lift into closeness on the plane.
* **The cylinder piece.** The rotated coefficient field of `D_v` is essentially bounded
  (`TauCeti.Floer.PSSPlane.memLp_endRotation_and_floerJetCoeff`).
* **The neck.** On the neck `R - 1 ≤ s ≤ R + 1` the map `w_R` stays near `x` and does not solve the
  Floer equation, but its Floer operator is exponentially small
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn`),
  and the coefficient field of the end datum along `w_R ∘ φ` is uniformly close to those along
  `u ∘ φ` below the height `R` and along the translate of `v` beyond it
  (`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le`). Only the part
  `s ≤ 0` of `v` enters there.
* **Beyond the neck** `w_R` read in the end lift is the translate of `v`, and so is its
  coefficient field.
* **The ends.** Along the end of the plane the coefficient field of `D_u` read in the end lift, and
  the rotated coefficient field of `D_v` at `-∞`, both converge to the stationary cylinder operator
  of `x` followed by the rotation of `J_e(t, x(t))`.

The same holds for data moving with the neck
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate` in the
namespace `TauCeti.Floer.PSSPlane`): a family of data on the plane, indexed by `R`, which is the
perturbation of the plane given by `H` below the height `2R` and which reads in the end lift,
beyond some height, as the cylinder datum `H_{(s - 2R, t)} dt` of an `s`-dependent Hamiltonian
equal to `H(t)` for `s ≤ 0`, along a Floer cylinder `v` of `H_{(s, t)} dt`. The perturbation of
the plane with a continuation neck at `2R` (`TauCeti.Floer.PSSPlane.continuationPerturbation`) is
of this form, with the continuation homotopy as `H_{(s, t)}`.

The end lift `φ` is that of the positive plane. For the negative plane given by a Hamiltonian
`H`, whose datum read in `φ` is the datum of the positive plane for `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed Hamiltonian.
The target is a symplectic vector space.

This is the plane counterpart of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient`, adapted to the end lift of
the plane.

## Main results

* `TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`:
  the coefficient fields of `D_u`, of the rotated `D_v` and of `D_{w_R}` satisfy the hypotheses of
  the linear gluing theorems at the end of the plane.
* `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate`, in the
  namespace `TauCeti.Floer.PSSPlane`: the same for data moving with the neck.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory Real
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal

/-! ### The coefficient field along the pre-glued plane -/

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Comparing two rotated coefficient fields of the end datum.** The form of
`TauCeti.norm_sub_le_of_comp_firstOrderJetCoeff` for the rotations of the end lift
(`TauCeti.AlmostComplexStructure.norm_rotation_comp_sub_comp_le`) and the coefficient fields on
jets of the end datum `H(t) dt` along two maps `f` and `g`, at points `z` and `z'` with the same
angular coordinate `t`. -/
private theorem norm_sub_le_of_floerJetCoeff (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} {f g : ℝ × ℝ → V} {z z' : ℝ × ℝ} (hz : z'.2 = z.2)
    {X Y : V × V × V →L[ℝ] V} {e e' η B : ℝ}
    (hX : ‖X - (endRotation (Je z.2 (f z)) z.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) f z)‖ ≤ e)
    (hY : ‖(endRotation (Je z.2 (g z')) z.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) g z') - Y‖ ≤ e')
    (hδ : ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) f z -
      ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) g z'‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) g z'‖ ≤ B) : ‖X - Y‖ ≤ e + e' + (2 * B + 2) * η :=
  norm_sub_le_of_comp_firstOrderJetCoeff (J := (Je z.2 (f z)).toLinearMap.toContinuousLinearMap)
    (J' := (Je z.2 (g z')).toLinearMap.toContinuousLinearMap) (ω.floerJetCoeff_def _ _ _ _ _)
    (by rw [floerJetCoeff_def, hz])
    (by
      rw [endRotation_def, endRotation_def]
      exact AlmostComplexStructure.norm_rotation_comp_sub_comp_le _ _
        (Real.cos_sq_add_sin_sq _) _ _)
    hX hY hδ hη hB

/-- **The plane solves the end equation far out.** If beyond the height `T₀ ≥ 2` of the end lift `φ`
the structures are `J_e(t)` and a `C¹` map `u` of the plane solves the Floer equation of the
perturbation of the plane, then `u ∘ φ` solves the Floer equation of the end datum `H(t) dt` there.
-/
private theorem floerOperator_comp_realChart_eq_zero (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ realChart positive.cylindricalEndLift) ζ = 0 :=
  ω.floerOperator_comp_realChart_cylindricalEndLift_eq_zero (p := positive) hH hHs
    (by rw [endSign_positive, one_mul]; linarith) (hJeq ζ hζ) rfl rfl
    (hu.differentiable one_ne_zero _) ((floerOperator_eq_zero_iff ω J _ _ u _).2 (hF ζ hζ))

/-- **The rotated coefficient field along a map converging to an orbit.** If `f(s, ·)` converges
in `C¹` to an orbit `x` of `H` along `l`, uniformly in `t`, then the coefficient field on jets of
the end datum `H(t) dt` along `f`, followed by the rotation of `J_e(t, f)`, converges uniformly on
`[0, 1]` to the stationary cylinder operator of `x` followed by the rotation of `J_e(t, x(t))`. -/
private theorem tendstoUniformlyOn_endRotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    {l : Filter ℝ} {f : ℝ × ℝ → V} (hfx : TendstoUniformly (fun s t ↦ f (s, t)) x l)
    (hdfx : TendstoUniformly (fun s t ↦ fderiv ℝ f (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    TendstoUniformlyOn
      (fun s t ↦ (endRotation (Je t (f (s, t))) t).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) f (s, t)))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) l (Icc 0 1) := by
  have h := ω.tendstoUniformlyOn_rotation_comp_floerJetCoeff hH hHs hJe hJep hxc hxp
    (c := fun t ↦ (Real.cos (2 * π * t), Real.sin (2 * π * t)))
    (fun t ↦ Real.cos_sq_add_sin_sq _) hfx hdfx
  simpa only [← endRotation_def] using h

omit [FiniteDimensional ℝ V] in
/-- **On the neck the pre-glued plane stays near the orbit.** If `u ∘ φ`, for the end lift `φ`,
converges uniformly to the loop `x` as `s → ∞`, and `v` as `s → -∞`, with `x` and `v` of period
one in `t`, then for every large `R`, at every point `(s, t)` of the neck `R - 1 ≤ s ≤ R + 1`, the
pre-glued plane `w_R = preglueEnd x u v R` at `φ(s, t)` is within `1` of `x(t)`. -/
private theorem eventually_forall_norm_preglueEnd_realChart_sub_le {x : ℝ → V}
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x
      atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot) :
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → s ≤ R + 1 →
      ‖preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t)) - x t‖ ≤ 1 := by
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hUx (1 / 2)
    (by norm_num))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (Metric.tendstoUniformly_iff.1 hvx (1 / 2)
    (by norm_num))
  filter_upwards [eventually_ge_atTop (max 1 (max (s₁ + 1) (2 - s₂)))] with R hR s t hs hsN
  obtain ⟨hR1, hss₁, hR₂⟩ : 1 ≤ R ∧ s₁ ≤ s ∧ 2 - s₂ ≤ R := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left 1 (max (s₁ + 1) (2 - s₂)),
      le_max_right 1 (max (s₁ + 1) (2 - s₂)), le_max_left (s₁ + 1) (2 - s₂),
      le_max_right (s₁ + 1) (2 - s₂)]
  -- Read in the end lift, `w_R` is the pre-glued cylinder at `(s - R, t)`, which is within `1/2` of
  -- `u ∘ φ` at `(s, t)` and of `v` at `(s - 2R, t)`.
  have hWs : preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t)) =
      preglue x (u ∘ realChart positive.cylindricalEndLift) v R (s - R, t) := by
    simpa using congrFun (preglueEnd_comp_realChart (u := u) hxp hvp hR1) (s, t)
  have h := norm_preglue_sub_le (x := x) (u := u ∘ realChart positive.cylindricalEndLift)
    (v := v) (R := R) (z := (s - R, t))
  simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, Prod.mk_sub_mk, sub_zero] at h
  have h₁ := hs₁ s hss₁ t
  have h₂ := hs₂ (s - R - R) (by linarith) t
  rw [dist_comm, dist_eq_norm] at h₁ h₂
  rw [hWs]
  linarith

/-- **The pre-gluing error on the neck.** For every `ε > 0` and every large `R`, at every point
`(s, t)` of the neck `R - 1 ≤ s ≤ R + 1` with `t ∈ [0, 1]`, the Floer operator of the end datum
along `w_R ∘ φ`, for the pre-glued plane `w_R = preglueEnd x u v R` and the end lift `φ`, times
`(1 + ‖J_e‖)² ‖dJ_e‖` at `w_R(φ(s, t))`, is at most `ε`: there `w_R` is close to the orbit and its
Floer operator is exponentially small. Only for `s ≤ 0` need `v` solve the Floer equation of the end
datum. -/
private theorem eventually_forall_mul_norm_floerOperator_preglueEnd_le (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hUd : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      DifferentiableAt ℝ (u ∘ realChart positive.cylindricalEndLift) ζ)
    (hUF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) (u ∘ realChart positive.cylindricalEndLift) ζ = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z : ℝ × ℝ, z.1 ≤ 0 → ω.floerOperator
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z =
        0)
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x
      atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → s ≤ R + 1 → t ∈ Icc (0 : ℝ) 1 →
      (1 + ‖(Je t (preglueEnd x u v R
          (realChart positive.cylindricalEndLift (s, t)))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
          (preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t)))‖ *
        ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglueEnd x u v R ∘ realChart positive.cylindricalEndLift)
          (s, t)‖ ≤ ε := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hdJc : Continuous fun p : ℝ × V ↦
      fderiv ℝ (fun y ↦ (Je p.1 y).toLinearMap.toContinuousLinearMap) p.2 :=
    continuous_fderiv_slice_right (f := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe
  -- The pre-gluing error is exponentially small on the neck, where `v` solves the end equation.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn
    isEndChart_realChart_positive (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (H := H) (T := T₀) hHs hJe.continuous hx hxp hκ
    ((eventually_ge_atTop T₀).mono fun s hs t _ ↦ hUd (s, t) hs) hux' hdux'
    (fun z hz ↦ hUF z (le_of_lt hz.1)) (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero _)
    hvx' hdvx' hvp (S := Iic 0) fun z hz ↦ hvF z hz.1
  simp only [← preglueEnd_eq_preglueEndChart] at hC'
  -- Bounds for `J_e` and its target derivative near the orbit.
  obtain ⟨Bx, hBx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hxc.continuousOn
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨BJ, hBJ⟩ := hKc.exists_bound_of_continuousOn hJe.continuous.continuousOn
  obtain ⟨BdJ, hBdJ⟩ := hKc.exists_bound_of_continuousOn hdJc.continuousOn
  have hexp : ∀ᶠ R in atTop, (1 + |BJ|) ^ 2 * |BdJ| * (|C'| * Real.exp (-(κ * R))) < ε := by
    refine (tendsto_order.1 ?_).2 _ hε
    simpa using (Real.tendsto_const_mul_exp_neg_mul_atTop |C'| hκ).const_mul
      ((1 + |BJ|) ^ 2 * |BdJ|)
  filter_upwards [hC', hexp, eventually_forall_norm_preglueEnd_realChart_sub_le hxp hvp hUx hvx,
    eventually_ge_atTop (T₀ + 2), eventually_ge_atTop 1] with R hRC hRexp hRnear hRbig hR1 s t hs
    hsN ht
  have hsT : T₀ < s := by linarith
  -- On the neck `w_R` is close to the orbit, where `J_e` and `dJ_e` are bounded.
  have hclose := hRnear s t hs hsN
  have hmem : (t, preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t))) ∈
      Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1) := by
    refine ⟨ht, mem_closedBall_zero_iff.2 ?_⟩
    linarith [norm_le_norm_add_norm_sub'
      (preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t))) (x t), hBx t ht]
  have hFop := hRC (s, t) ⟨hsT, ht⟩ (by rw [mem_Iic]; linarith)
  have hJb := (hBJ _ hmem).trans (le_abs_self BJ)
  have hdJb := (hBdJ _ hmem).trans (le_abs_self BdJ)
  refine le_trans ?_ hRexp.le
  gcongr
  exact hFop.trans (by gcongr; exact le_abs_self C')

/-- **The end coefficients along the pre-glued plane are glued.** For every `ε > 0` and every
large `R`, at every point `(s, t)`, the coefficient field on jets of the end datum `H(t) dt` along
`w_R ∘ φ`, for the pre-glued plane `w_R = preglueEnd x u v R` and the end lift `φ`, is within `ε`
of the glued coefficient field (`TauCeti.gluedCoeff`) of those along `u ∘ φ` and `v` at
`(s - R, t)`. -/
private theorem eventually_forall_norm_floerJetCoeff_preglueEnd_comp_sub_le (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x
      atTop)
    (hdUx : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ s t : ℝ,
      ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) (s, t) -
        gluedCoeff
          (curry (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) (u ∘ realChart positive.cylindricalEndLift)))
          (curry (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R (s - R) t‖ ≤ ε := by
  have hJcp : Periodic (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) 1 :=
    fun t ↦ funext fun y ↦ by simp only [hJep t]
  have hUd (ζ : ℝ × ℝ) : DifferentiableAt ℝ (u ∘ realChart positive.cylindricalEndLift) ζ :=
    (hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).differentiable
      one_ne_zero ζ
  filter_upwards [ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (H := H) hJe hHs hJcp hH hx hxp
    (.of_forall fun s t ↦ hUd (s, t)) hUx hdUx
    (.of_forall fun s t ↦ hv.differentiable one_ne_zero _) hvx hdvx hε,
    eventually_ge_atTop 1] with R hR hR1 s t
  -- Read in the end lift, `w_R` is the pre-glued cylinder translated by `R`.
  rw [preglueEnd_comp_realChart hxp hvp hR1, floerJetCoeff_comp_sub_eq ω
    (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) H _ R s t]
  simpa only [uncurry_apply_pair] using hR (s - R, t)

/-- **The coefficient field along the pre-glued plane on the neck.** For every `ε > 0` and every
large `R`, at every point `ζ = (s, t)` of the neck `R - 1 ≤ s ≤ R + 1` with `t ∈ [0, 1]`, the
coefficient field on conformal jets along `w_R = preglueEnd x u v R` at `φ(ζ)`, composed with the
jet coefficient of the transfer, is within `ε` of that along `u` if `s < R`, and of the rotated
coefficient field of `D_v` at `(s - 2R, t)` if `s ≥ R`. Only for `s ≤ 0` need `v` solve the Floer
equation of the end datum, with a bounded coefficient field. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z : ℝ × ℝ, z.1 ≤ 0 → ω.floerOperator
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z =
        0)
    {Bv : ℝ} (hvB : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 →
      ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x
      atTop)
    (hdUx : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.1 ≤ R + 1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
            (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ ≤ ε) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤ ε) := by
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx
  have hUd (ζ : ℝ × ℝ) : DifferentiableAt ℝ (u ∘ realChart positive.cylindricalEndLift) ζ :=
    (hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).differentiable
      one_ne_zero ζ
  have hUF (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :=
    floerOperator_comp_realChart_eq_zero ω hH hHs hT₀ hJeq hu hF hζ
  -- Far out the coefficient field along `U = u ∘ φ` is bounded by `BU`, that along `v` by `B_v`.
  obtain ⟨BU, hBU⟩ := exists_eventually_forall_norm_floerJetCoeff_le ω hH hHs hJe hJep
    hx1.continuous hxp hUx hdUx
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hBU
  set BF := |BU| + |Bv|
  have hBF0 : 0 ≤ BF := by positivity
  set ε₁ := min 1 (ε / (2 * (2 * BF + 2)))
  obtain ⟨hε₁, hε₁1⟩ : 0 < ε₁ ∧ ε₁ ≤ 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hε₁e : (2 * BF + 2) * ε₁ ≤ ε / 2 := by
    calc (2 * BF + 2) * ε₁ ≤ (2 * BF + 2) * (ε / (2 * (2 * BF + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp
  filter_upwards [eventually_forall_norm_floerJetCoeff_preglueEnd_comp_sub_le ω hH hHs hJe hJep hx
    hxp hu hv hvp hUx hdUx hvx hdvx hε₁, eventually_forall_mul_norm_floerOperator_preglueEnd_le ω
    hHs hJe hx hxp (fun ζ _ ↦ hUd ζ) hUF hv hvp hvF hUx hvx hκ hux' hdux' hvx' hdvx' (half_pos hε),
    eventually_ge_atTop (max (T₀ + 2) (s₀ + 1))] with R hRcl hRE hRbig
  rintro ⟨s, t⟩ hs hsN ht
  dsimp only at hs ht ⊢
  obtain ⟨hR1, hsT, hss₀⟩ : 1 ≤ R ∧ T₀ ≤ s ∧ s₀ ≤ s := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left (T₀ + 2) (s₀ + 1), le_max_right (T₀ + 2) (s₀ + 1)]
  -- The coefficient fields along `w_R` and along `u`, read in the end lift, are their rotated end
  -- coefficient fields, up to the Floer operator, which vanishes along `u`.
  have hEw := (ω.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le hH hHs
    (hT₀.trans hsT) (hJeq (s, t) hsT) ((contDiff_preglueEnd (n := 1) hx1 hxp hu hv hvp hR1)
      |>.differentiable one_ne_zero _)).trans (hRE s t hs hsN ht)
  have hEu := ω.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le hH hHs (hT₀.trans hsT)
    (hJeq (s, t) hsT) (hu.differentiable one_ne_zero _)
  rw [hUF (s, t) hsT, norm_zero, mul_zero, norm_sub_rev] at hEu
  have hcl := hRcl s t
  refine ⟨fun hsR ↦ ?_, fun hsR ↦ ?_⟩
  · -- Below the height `R` the glued coefficient field is that along `U`.
    rw [gluedCoeff_of_neg _ _ _ (by linarith : s - R < 0), curry_apply, sub_add_cancel] at hcl
    have h := norm_sub_le_of_floerJetCoeff ω
      (f := preglueEnd x u v R ∘ realChart positive.cylindricalEndLift)
      (g := u ∘ realChart positive.cylindricalEndLift) (z := (s, t)) (z' := (s, t)) (B := BF) rfl
      hEw hEu hcl hε₁1 ((hs₀ s hss₀ t ht).trans (by linarith [le_abs_self BU, abs_nonneg Bv]))
    linarith
  · -- Beyond the height `R` it is the translate of the coefficient field along `v`.
    rw [gluedCoeff_of_nonneg _ _ _ (by linarith : 0 ≤ s - R), curry_apply,
      show s - R - R = s - 2 * R by ring] at hcl
    have h := norm_sub_le_of_floerJetCoeff ω
      (f := preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) (g := v) (z := (s, t))
      (z' := (s - 2 * R, t)) (B := BF) rfl hEw (by rw [sub_self, norm_zero]) hcl hε₁1
      ((hvB (s - 2 * R, t) (by dsimp only; linarith)).trans
        (by linarith [le_abs_self Bv, abs_nonneg BU]))
    linarith

/-- **The rotated cylinder field is essentially bounded.** Along a `C¹` map `v` of the cylinder
along which the coefficient field `D_v` on jets of a jointly `C²` Hamiltonian field `H_v(s, t)` is
bounded, the rotation of `J_e(t, v)`, its inverse, the rotation of `-J_e(t, v)`, and the
coefficient field of `D_v` are essentially bounded on the cylinder. -/
theorem memLp_endRotation_and_floerJetCoeff (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    MemLp (fun ζ ↦ endRotation (Je ζ.2 (v ζ)) ζ.2) ∞ stripMeasure ∧
      MemLp (fun ζ ↦ endRotation (-Je ζ.2 (v ζ)) ζ.2) ∞ stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v) ∞ stripMeasure := by
  simpa only [endRotation_def] using memLp_rotation_and_floerJetCoeff ω hHv hJe hv
    (c := fun ζ ↦ (Real.cos (2 * π * ζ.2), Real.sin (2 * π * ζ.2))) (by fun_prop)
    (fun _ ↦ Real.cos_sq_add_sin_sq _) hvB

/-- **Closeness on the plane from closeness in the end lift.** Let `R > 1` and `ε ≥ 0`, let
`(K'_s, K'_t)` be data agreeing with `(K_s, K_t)` below the height `R` of the end lift, and suppose
that at every point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]` the coefficient field on
conformal jets of the data `(J, K'_s, K'_t)` along `w_R = preglueEnd x u v R` at `φ(ζ)`, composed
with the jet coefficient of the transfer, is within `ε` of that of `(J, K_s, K_t)` along `u` if
`s < R`, and of `N(s - 2R, t)` if `s ≥ R`, where `‖N‖ ≤ B`. Then at a point `z` of the plane below
the height `R` the two coefficient fields along `w_R` and along `u` are within `2 ε` of each other,
and beyond that height the one along `w_R` has norm at most `2 (B + ε)`, since the jet coefficient
of the transfer has an inverse of norm at most `2` there. -/
private theorem norm_floerConformalJetCoeff_preglueEnd_le_of_chart (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {N : ℝ × ℝ → V × V × V →L[ℝ] V} {R ε B : ℝ} (hR : 1 < R) (hε : 0 ≤ ε)
    (hK : ∀ z : ℝ × ℝ, (endLiftCoord z).1 < R → Ks' z = Ks z ∧ Kt' z = Kt z)
    (hRn : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)
            (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ ≤ ε) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)
            (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ ε))
    (hNb : ∀ ζ, ‖N ζ‖ ≤ B) (z : ℝ × ℝ) :
    ((endLiftCoord z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ 2 * ε) ∧
    (R ≤ (endLiftCoord z).1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R) z‖ ≤
        2 * (B + ε)) := by
  set ζ := endBandCoord z with hζ_def
  have hfract : ζ.2 ∈ Icc (0 : ℝ) 1 := by
    rw [hζ_def, endBandCoord_apply]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  -- Away from the pole, `z` is the image of its band coordinates under the end lift.
  have hz {h : ℝ} (hh : R - 1 ≤ h) (hzh : h ≤ (endLiftCoord z).1) :
      realChart positive.cylindricalEndLift ζ = z := by
    refine realChart_positive_endBandCoord fun h₀ ↦ ?_
    rw [endLiftCoord_apply, re_endCoord_positive, h₀, norm_zero, Real.log_zero, zero_div] at hzh
    linarith
  refine ⟨fun hzR ↦ ?_, fun hzR ↦ ?_⟩
  · rcases lt_or_ge (endLiftCoord z).1 (R - 1) with h | h
    · -- Below the height `R - 1` the map `w_R` is `u` near `z`, and the data agree there.
      rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
        (preglueEnd_eventuallyEq_of_lt (by rwa [endLiftCoord_apply] at h)),
        ω.floerConformalJetCoeff_congr_data _ _ rfl (hK z hzR).1 (hK z hzR).2, sub_self,
        norm_zero]
      linarith
    · rw [← hz le_rfl h]
      refine (endLiftBandChart.norm_le_two_mul_norm_comp_transferCoeff_one
        (one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (ζ := ζ)
          (by rw [hζ_def, endBandCoord_apply]; linarith)) _).trans ?_
      rw [sub_comp]
      linarith [(hRn ζ (by rwa [hζ_def, endBandCoord_apply]) hfract).1
        (by rwa [hζ_def, endBandCoord_apply])]
  · rw [← hz (by linarith) hzR]
    refine (endLiftBandChart.norm_le_two_mul_norm_comp_transferCoeff_one
      (one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (ζ := ζ)
        (by rw [hζ_def, endBandCoord_apply]; linarith)) _).trans ?_
    have h := (hRn ζ (by rw [hζ_def, endBandCoord_apply]; linarith) hfract).2
      (by rwa [hζ_def, endBandCoord_apply])
    linarith [hNb (ζ.1 - 2 * R, ζ.2), norm_le_norm_add_norm_sub'
      ((ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)
        (realChart positive.cylindricalEndLift ζ)).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ))
      (N (ζ.1 - 2 * R, ζ.2))]

/-- **The glued coefficient field on the plane, from closeness in the end lift.** Let
`(J, K'_s, K'_t)` be `C¹` structures and `C²` data on the plane, with `(K'_s, K'_t)` agreeing with
`(K_s, K_t)` below the height `R > 1` of the end lift, let the coefficient field of
`(J, K_s, K_t)` along `u` be essentially bounded by `B_M`, and let `‖N‖ ≤ B_N`. If, at every point
`ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]`, the coefficient field of `(J, K'_s, K'_t)` along
`w_R = preglueEnd x u v R` read in the end lift is within `min δ 1 / 2` of that of
`(J, K_s, K_t)` along `u` if `s < R` and of `N(s - 2R, t)` if `s ≥ R`, then the former is
essentially bounded by `max (B_M + 1) (2 (B_N + 1))`, within `δ` of the latter below the height
`R`, and within `δ` of `N(s - 2R, t)` in the end lift beyond it. -/
private theorem memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} (hKs' : ContDiff ℝ 2 (uncurry Ks'))
    (hKt' : ContDiff ℝ 2 (uncurry Kt')) {R : ℝ}
    (hK' : ∀ z : ℝ × ℝ, (endLiftCoord z).1 < R → Ks' z = Ks z ∧ Kt' z = Kt z)
    {x : ℝ → V} (hx1 : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hR1 : 1 < R) {N : ℝ × ℝ → V × V × V →L[ℝ] V} {BN : ℝ} (hNb : ∀ ζ, ‖N ζ‖ ≤ BN)
    {BM : ℝ} (hMae : ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM)
    {δ : ℝ} (hδ : 0 < δ)
    (hRn : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)
            (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)‖ ≤
            min δ 1 / 2) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)
            (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ min δ 1 / 2)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)) ∞
      (volume.restrict (univ : Set (ℝ × ℝ))) ∧
    (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R) z‖ ≤
          max (BM + 1) (2 * (BN + 1))) ∧
    (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
    (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)
          (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) := by
  have hpt (z : ℝ × ℝ) := norm_floerConformalJetCoeff_preglueEnd_le_of_chart ω hR1
    (by positivity : 0 ≤ min δ 1 / 2) hK' hRn hNb z
  -- The coefficient field along `w_R` is continuous, and bounded.
  have hM'B : ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R) z‖ ≤
        max (BM + 1) (2 * (BN + 1)) := by
    filter_upwards [hMae] with z hMz
    rcases lt_or_ge (endLiftCoord z).1 R with h | h
    · refine le_max_of_le_left ?_
      linarith [norm_le_norm_add_norm_sub' (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R) z)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z),
        (hpt z).1 h, min_le_right δ 1]
    · exact le_max_of_le_right (((hpt z).2 h).trans (by linarith [min_le_right δ 1]))
  have hM'c : Continuous (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)) :=
    continuousOn_univ.1 (ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
      (fun _ _ ↦ hJ.contDiffAt) (fun _ _ ↦ hKs'.contDiffAt) (fun _ _ ↦ hKt'.contDiffAt)
      (contDiff_preglueEnd (n := 1) hx1 hxp hu hv hvp hR1.le).contDiffOn)
  refine ⟨memLp_top_of_bound hM'c.aestronglyMeasurable _ hM'B, hM'B,
    .of_forall fun z hzR ↦ ((hpt z).1 hzR).trans (by linarith [min_le_left δ 1]),
    (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun ζ hζ hζR ↦
      ((hRn ζ (by linarith) hζ.2).2 hζR).trans (by linarith [min_le_left δ 1])⟩

/-- **The coefficient field of `D_u` along the end.** If beyond the height `T₀ ≥ 2` of the end lift
`φ` a `C¹` map `u` of the plane solves the Floer equation for structures `J_e(t)` and the
perturbation of the plane, and `u ∘ φ` converges in `C¹` to an orbit `x` of `H` as `s → ∞`,
uniformly in `t`, then the coefficient field on conformal jets of `D_u` read in the end lift
converges uniformly on `[0, 1]` to the stationary cylinder operator of `x` followed by the
rotation of `J_e(t, x(t))`. -/
private theorem tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hUx : TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x
      atTop)
    (hdUx : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atTop (Icc 0 1) := by
  refine (tendstoUniformlyOn_endRotation_comp_floerJetCoeff ω hH hHs hJe hJep hxc hxp hUx
    hdUx).congr ?_
  filter_upwards [eventually_ge_atTop T₀] with s hs t _
  -- Where `u` solves the Floer equation, `D_u` read in the end lift is the rotated end operator.
  have h := ω.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le hH hHs (hT₀.trans hs)
    (hJeq (s, t) hs) (hu.differentiable one_ne_zero _)
  rw [floerOperator_comp_realChart_eq_zero ω hH hHs hT₀ hJeq hu hF hs, norm_zero, mul_zero] at h
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm

/-- **Uniform convergence of the ends from the exponential bounds.** If `u ∘ φ`, for the end lift
`φ`, converges to the loop `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v`, of
period one in `t`, as `s → -∞`, both on `[0, 1]`, then the maps and their derivatives converge
uniformly in `t ∈ ℝ`. -/
private theorem tendstoUniformly_of_exp_bounds (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : Periodic H 1) {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop ∧
    TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop ∧
    TendstoUniformly (fun s t ↦ v (s, t)) x atBot ∧
    TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot := by
  have hgp : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) 1 :=
    fun t ↦ by simp only [hH t, hxp t]
  have hUp := positive.periodic_comp_realChart_cylindricalEndLift u
  have hctop := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hcbot := Real.tendsto_const_mul_exp_mul_atBot C hκ
  exact ⟨Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hUp hxp hctop hux',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos
      (fderiv_add_snd_of_periodic_snd hUp) hgp hctop hdux',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hxp hcbot hvx',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos
      (fderiv_add_snd_of_periodic_snd hvp) hgp hcbot hdvx'⟩

/-- **Beyond the neck the pre-glued plane reads as the translated cylinder.** If `x` and `v` have
period one in `t`, `R ≥ 0` and `ζ.1 > R + 1`, then along `w_R = preglueEnd x u v R` read in the end
lift `φ`, the coefficient field on jets and the Floer operator at `ζ` of the cylinder data
`(J_e(t), 0, H_{(s - 2R, t)})` are those of `(J_e(t), 0, H)` along `v` at `(ζ.1 - 2R, ζ.2)`. -/
private theorem floerJetCoeff_and_floerOperator_preglueEnd_comp_of_add_one_lt
    (ω : SymplecticForm V) (Je : ℝ → V → AlmostComplexStructure V) (Hv : ℝ × ℝ → V → ℝ)
    {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {R : ℝ} (hR : 0 ≤ R) {ζ : ℝ × ℝ} (hζ : R + 1 < ζ.1) :
    ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hv (p.1 - 2 * R, p.2)) (preglueEnd x u v R ∘ realChart positive.cylindricalEndLift)
        ζ =
      ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v (ζ.1 - 2 * R, ζ.2) ∧
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ Hv (p.1 - 2 * R, p.2)) (preglueEnd x u v R ∘ realChart positive.cylindricalEndLift)
        ζ =
      ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v (ζ.1 - 2 * R, ζ.2) := by
  have hev := preglueEnd_comp_realChart_eventuallyEq (u := u) hxp hvp hR hζ
  -- Both sides are the data and the map translated by `(-2R, 0)`.
  have hsh (w : ℝ × ℝ) : w + (-(2 * R), 0) = (w.1 - 2 * R, w.2) := by
    ext <;> simp [sub_eq_add_neg]
  have hJ := ω.floerJetCoeff_comp_add_right
    (fun (p : ℝ × ℝ) (y : V) ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v
    (-(2 * R), 0) ζ
  have hF := ω.floerOperator_comp_add_right
    (fun (p : ℝ × ℝ) (y : V) ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v
    (-(2 * R), 0) ζ
  rw [hsh] at hJ hF
  have ev : (fun w ↦ v (w + (-(2 * R), 0))) = fun y : ℝ × ℝ ↦ v (y - (2 * R, 0)) :=
    funext fun w ↦ by rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have eH : (fun w ↦ Hv (w + (-(2 * R), 0))) = fun p : ℝ × ℝ ↦ Hv (p.1 - 2 * R, p.2) :=
    funext fun w ↦ by rw [hsh]
  have eJ : (fun (w : ℝ × ℝ) (y : V) ↦
      (Je (w + (-(2 * R), 0)).2 y).toLinearMap.toContinuousLinearMap) =
      fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap :=
    funext fun w ↦ by simp
  rw [ev, eH, eJ] at hJ hF
  exact ⟨(ω.floerJetCoeff_congr_of_eventuallyEq _ _ _ hev).trans hJ,
    (ω.floerOperator_congr_of_eventuallyEq _ _ _ hev).trans hF⟩

/-- **Beyond the neck the glued coefficient field is the translated cylinder field.** Let the data
`(J, K'_s, K'_t)`, read in the end lift beyond the height `T₀`, differ from the cylinder datum
`H_{(s - 2R, t)} dt` with the structures `J_e(t)` by at most `(1 + ‖J_e‖)² ‖dJ_e‖` times its Floer
operator, as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate`, and let `v`
be a Floer cylinder of `(J_e(t), 0, H)`. Then at every point `ζ` with `ζ.1 ≥ T₀` and
`ζ.1 > R + 1 ≥ 2`, the coefficient field of `(J, K'_s, K'_t)` along `w_R = preglueEnd x u v R`,
read in the end lift, is the rotated coefficient field of `D_v` at `(ζ.1 - 2R, ζ.2)`. -/
private theorem floerConformalJetCoeff_preglueEnd_comp_eq_of_add_one_lt (ω : SymplecticForm V)
    {Je : ℝ → V → AlmostComplexStructure V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks' Kt' : ℝ × ℝ → V → ℝ} {Hv : ℝ × ℝ → V → ℝ} {R T₀ : ℝ}
    (hK'v : ∀ (f : ℝ × ℝ → V) (ζ : ℝ × ℝ), T₀ ≤ ζ.1 →
      DifferentiableAt ℝ f (realChart positive.cylindricalEndLift ζ) →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' f
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (f (realChart positive.cylindricalEndLift ζ))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2))
              (f ∘ realChart positive.cylindricalEndLift) ζ)‖ ≤
        (1 + ‖(Je ζ.2
          (f (realChart positive.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
          ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
            (f (realChart positive.cylindricalEndLift ζ))‖ *
          ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2))
            (f ∘ realChart positive.cylindricalEndLift) ζ‖)
    {x : ℝ → V} (hx1 : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v z = 0)
    (hR1 : 1 ≤ R) {ζ : ℝ × ℝ} (hζT : T₀ ≤ ζ.1) (hζN : R + 1 < ζ.1) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' (preglueEnd x u v R)
        (realChart positive.cylindricalEndLift ζ)).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
      (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2)) := by
  have h := hK'v _ ζ hζT
    ((contDiff_preglueEnd (n := 1) hx1 hxp hu hv hvp hR1).differentiable one_ne_zero _)
  obtain ⟨hJ', hF'⟩ := floerJetCoeff_and_floerOperator_preglueEnd_comp_of_add_one_lt ω Je Hv
    (u := u) hxp hvp (by linarith) hζN
  -- There the pre-glued plane is the translate of `v`.
  have hval : preglueEnd x u v R (realChart positive.cylindricalEndLift ζ) =
      v (ζ.1 - 2 * R, ζ.2) :=
    preglueEnd_realChart_of_add_one_le hxp hvp (by linarith) hζN.le ζ.2
  rw [hJ', hF', hvF, norm_zero, mul_zero, hval] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The linearized operator along the pre-glued plane is glued, for data moving with the neck.**
Let `H`, `J`, `J_e`, `x` and `u` be as in
`TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`: `u`
solves the Floer equation of the perturbation of the plane given by `H` beyond the height `T₀` of
the end lift `φ(s, t) = exp (2π (s + i t))`, with an essentially bounded coefficient field `M` of
`D_u`. Let `(J, K'_s(R), K'_t(R))` be a family of `C²` data on the plane, indexed by the gluing
parameter `R`, which agrees with the perturbation of `H` below the height `2R`, and which beyond
the height `T₀`, read in the end lift, is the cylinder datum `H_{(s - 2R, t)} dt` of a jointly `C²`
Hamiltonian `H_{(s, t)}` equal to `H(t)` for `s ≤ 0`: its coefficient field on conformal jets
composed with the jet coefficient of the transfer differs from the rotated coefficient field on
jets of `(J_e(t), 0, H_{(s - 2R, t)})` by at most `(1 + ‖J_e‖)² ‖dJ_e‖` times the Floer operator
of that datum, as for the perturbation of the plane
(`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`). Let `v`
be a `C¹` Floer cylinder of `(J_e(t), 0, H)`, of period one in `t`, along which the coefficient
field `F_v` on jets is bounded, converging to `x` as `s → -∞` at the exponential rate `κ`, and let
`N = P ∘ F_v` for the rotation `P` of `J_e(t, v)` (`TauCeti.Floer.PSSPlane.endRotation`).

Then `N` is essentially bounded; read in the end lift, `M` converges as `s → ∞` and `N` as
`s → -∞`, uniformly in `t ∈ [0, 1]`, to the same field `G`; and there is a bound `B` such that, for
every `δ > 0` and every large `R`, the coefficient field of the linearized operator of
`(J, K'_s(R), K'_t(R))` along `w_R = preglueEnd x u v R` is essentially bounded by `B`, within `δ`
of `M` below the height `R`, and, read in the end lift, within `δ` of the translate `N(s - 2R, t)`
beyond it: the hypotheses of the linear gluing theorems at the end of the plane. For `K'(R)` the
perturbation of `H` and `H_{(s, t)} = H(t)` this is
`TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`; for
the perturbation with a continuation neck at `2R`, `H_{(s, t)}` is the continuation homotopy. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} (hKs' : ∀ R, ContDiff ℝ 2 (uncurry (Ks' R)))
    (hKt' : ∀ R, ContDiff ℝ 2 (uncurry (Kt' R)))
    (hK' : ∀ R (z : ℝ × ℝ), (endLiftCoord z).1 < 2 * R →
      Ks' R z = (fun y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
      Kt' R z = fun y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    (hHvH : ∀ p : ℝ × ℝ, p.1 ≤ 0 → Hv p = H p.2)
    (hK'v : ∀ R (f : ℝ × ℝ → V) (ζ : ℝ × ℝ), T₀ ≤ ζ.1 →
      DifferentiableAt ℝ f (realChart positive.cylindricalEndLift ζ) →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) f
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (f (realChart positive.cylindricalEndLift ζ))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2))
              (f ∘ realChart positive.cylindricalEndLift) ζ)‖ ≤
        (1 + ‖(Je ζ.2
          (f (realChart positive.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
          ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
            (f (realChart positive.cylindricalEndLift ζ))‖ *
          ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ Hv (p.1 - 2 * R, p.2))
            (f ∘ realChart positive.cylindricalEndLift) ζ‖)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ)))) :
    MemLp (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) ∞ stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
          (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
          (preglueEnd x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
            (preglueEnd x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
            z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx
  -- The end structures have period one, as the end lift has.
  have hJep : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_positive_add_one T₀) fun t ↦ hJeq (T₀, t) le_rfl
  obtain ⟨hUx, hdUx, hvx, hdvx⟩ := tendstoUniformly_of_exp_bounds ω hH hxp hvp hκ hux' hdux' hvx'
    hdvx'
  -- Far out on the end, `D_u` read in the end lift is the rotated operator of the end datum.
  have hMG := tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff ω hH hHs hJe hJep hT₀
    hJeq hx1.continuous hxp hu hF hUx hdUx
  -- For `s ≤ 0` the cylinder datum is the end datum `H(t) dt`.
  have hvJ (ζ : ℝ × ℝ) (hζ : ζ.1 ≤ 0) :
      ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv
        v ζ =
      ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v ζ :=
    ω.floerJetCoeff_congr_data v rfl rfl (hHvH ζ hζ)
  obtain ⟨hRot, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  have hMae := ae_le_lpNorm_exponent_top hM
  generalize lpNorm (_ : ℝ × ℝ → V × V × V →L[ℝ] V) ∞ _ = BM at hMae
  refine ⟨hRot.clm_comp ∞ hFv, hMG, ?_, max (BM + 1) (2 * ((1 + Bv) * Bv + 1)), fun δ hδ ↦ ?_⟩
  · -- At `s = -∞` the rotated field of `D_v` is that of the end datum.
    refine (tendstoUniformlyOn_endRotation_comp_floerJetCoeff ω hH hHs hJe hJep hx1.continuous hxp
      hvx hdvx).congr ?_
    filter_upwards [eventually_le_atBot 0] with s hs t _
    simp only [Function.curry_apply, hvJ (s, t) hs]
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le ω hH hHs
    hJe hJep hT₀ hJeq hx hxp hu hF hv hvp
    (fun z hz ↦ (ω.floerOperator_congr_data v rfl rfl (hHvH z hz).symm).trans (hvF z))
    (fun ζ hζ ↦ hvJ ζ hζ ▸ hvB ζ) hUx hdUx hvx hdvx
    hκ hux' hdux' hvx' hdvx' (by positivity : 0 < min δ 1 / 2), eventually_ge_atTop (T₀ + 2)]
    with R hRn hRbig
  refine memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart ω hJ (hKs' R) (hKt' R)
    (fun z hz ↦ hK' R z (by linarith)) hx1 hxp hu hv hvp (by linarith)
    (N := fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v ζ))
    (fun ζ ↦ by simpa only [endRotation_def] using
      ω.norm_rotation_comp_floerJetCoeff_le (Real.cos_sq_add_sin_sq _) (hvB ζ))
    hMae hδ fun ζ hζ ht ↦ ?_
  -- On the neck the glued data are the perturbation of `H`, and the cylinder datum is the end
  -- datum; beyond it the glued data read as the translated cylinder datum along the translate of
  -- `v`.
  rcases le_or_gt ζ.1 (R + 1) with hζN | hζN
  · have hKζ := hK' R (realChart positive.cylindricalEndLift ζ)
      (by rw [endLiftCoord_apply, re_endCoord_realChart_cylindricalEndLift]; linarith)
    rw [ω.floerConformalJetCoeff_congr_data _ _
      (Ks' := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      rfl hKζ.1 hKζ.2, hvJ _ (by dsimp only; linarith)]
    exact hRn ζ hζ hζN ht
  · refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ?_⟩
    rw [floerConformalJetCoeff_preglueEnd_comp_eq_of_add_one_lt ω (hK'v R) hx1 hxp hu hv hvp hvF
      (by linarith) (by linarith) hζN, sub_self, norm_zero]
    positivity

/-- **The linearized operator along the pre-glued plane is glued.** Let `H` be a jointly `C²`
Hamiltonian of period one, and let `J` be `C¹` structures on the positive PSS plane which beyond the
height `T₀ ≥ 2` of the end lift `φ(s, t) = exp (2π (s + i t))` are a `C¹` family `J_e(t)`. Let `x`
be a one-periodic orbit of `H`, let `u` be a `C¹` map of the plane which beyond the height `T₀`
solves the Floer equation of the perturbation of the plane, with an essentially bounded coefficient
field `M` of `D_u` on conformal jets, and let `v` be a `C¹` Floer cylinder for `J_e(t)` and
`H(t) dt`, of period one in `t`, along which the coefficient field `F_v` on jets is bounded by
`B_v`. Suppose that `u ∘ φ` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`,
and `v` as `s → -∞`. Let `N = P ∘ F_v` be the coefficient field of `D_v` followed by the rotation
`P` of `J_e(t, v)` (`TauCeti.Floer.PSSPlane.endRotation`), and `G(t)` the stationary cylinder
operator of `x` followed by the rotation of `J_e(t, x(t))`.

Then `N` is essentially bounded; read in the end lift, `M` converges to `G` as `s → ∞` and `N`
converges to `G` as `s → -∞`, uniformly in `t ∈ [0, 1]`; and there is a bound `B` such that, for
every `δ > 0` and every large `R`, the coefficient field `M_R` of `D_{w_R}` along the pre-glued
plane `w_R = preglueEnd x u v R` is essentially bounded by `B`, within `δ` of `M` below the height
`R`, and, read in the end lift, within `δ` of the translate `N(s - 2R, t)` beyond it. These are the
hypotheses of the linear gluing theorems at the end of the plane,
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing` and its
stabilized form. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ)))) :
    MemLp (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) v ζ)) ∞ stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) v ζ))
      (fun t ↦ (endRotation (Je t (x t)) t).comp (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
            z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) :=
  exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate ω hH hHs hJe hJ
    hT₀ hJeq (Ks' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (fun _ ↦ contDiff_uncurry_perturbation (p := positive) hH hHs 1)
    (fun _ ↦ contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (Hv := fun p ↦ H p.2) (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd))
    (fun _ _ ↦ rfl)
    (fun _ _ ζ hζ hf ↦ ω.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le hH hHs
      (hT₀.trans hζ) (hJeq ζ hζ) hf)
    hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM

end TauCeti.Floer.PSSPlane
