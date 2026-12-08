/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Plane.Linearization
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# The linearized operator along the pre-glued PSS plane

Let `u` be a map of the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end,
read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges exponentially to a one-periodic orbit
`x` of a Hamiltonian `H`, and let `v` be a Floer cylinder breaking off that end at `x`. Gluing the
broken plane `(u, v)` starts from the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the height `R - 1` of the end
and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a
solution needs a right inverse of the linearized operator `D_{w_R} : W^{1,2}(ℂ) → L²(ℂ)` of the
cylindrical weight of the plane (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) whose norm
does not depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` of the end
datum `H(t) dt` along `v` (`TauCeti.SymplecticForm.floerSobolevOperator`) have bounded right
inverses, as they do for regular `u` and `v`, then so does `D_{w_R}` for every large `R`, with a
bound independent of `R` (in the namespace `TauCeti.Floer.PSSPlane`,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`).
This is the linear gluing estimate at the end of a plane,
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`, applied to the
coefficient fields of these operators; its hypotheses are checked here
(`TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`).

* **The plane piece.** Read along `φ` through the jet coefficient of the transfer, the coefficient
  field of the linearized operator of the plane along a map `f` is the rotation of `J_e(t, f)`
  (`TauCeti.Floer.PSSPlane.endRotation`) composed with the coefficient field of the linearized
  operator of the end datum along `f ∘ φ`, up to the Floer operator of the end datum
  (`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_comp_transferCoeff_sub_le`, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.EndLift`). Beyond the height `0` the jet
  coefficient of the transfer is invertible with an inverse of norm at most `2`
  (`TauCeti.ConformalBandChart.norm_le_two_mul_norm_comp_transferCoeff_one`), which turns
  closeness read in the end lift into closeness on the plane.
* **The cylinder piece.** The rotated operator of `D_v` has the right inverse of `D_v` preceded by
  multiplication by the inverse rotation, and its coefficient field is essentially bounded
  (`TauCeti.Floer.PSSPlane.memLp_endRotation_and_floerJetCoeff`).
* **The neck.** On the neck `R - 1 ≤ s ≤ R + 1` the map `w_R` stays near `x` and does not solve the
  Floer equation, but its Floer operator is exponentially small
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_realChart_le`), and
  the coefficient field of the end datum along `w_R ∘ φ` is uniformly close to those along `u ∘ φ`
  below the height `R` and along the translate of `v` beyond it
  (`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le`).
* **The ends.** Along the end of the plane the coefficient field of `D_u` read in the end lift, and
  the rotated coefficient field of `D_v` at `-∞`, both converge to the stationary cylinder operator
  of `x` followed by the rotation of `J_e(t, x(t))`.

The end lift `φ` is that of the positive plane. For the negative plane given by a Hamiltonian
`H`, whose datum read in `φ` is the datum of the positive plane for `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed Hamiltonian.

The target is a symplectic vector space. The index and the kernel of `D_{w_R}` and the right
inverses on `W^{1,p}` for `p > 2` are not treated here.

## Main results

* `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, in the namespace
  `TauCeti.Floer.PSSPlane`: for every large `R` the linearized operator along the pre-glued plane
  has a right inverse of norm at most a constant independent of `R`.
* `TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`:
  the coefficient fields of `D_u`, of the rotated `D_v` and of `D_{w_R}` satisfy the hypotheses of
  the linear gluing theorems at the end of the plane.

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
open scoped ENNReal NNReal

/-! ### The linearized operator along the pre-glued plane -/

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Comparing two rotated coefficient fields.** Let `F`, `F'` be first-order coefficient fields
with leading coefficients `J`, `J'`, within `η ≤ 1` of each other, with `‖F'‖ ≤ B`. If `X` is
within `e` of the rotation of `J` composed with `F`, and the rotation of `J'` composed with `F'` is
within `e'` of `Y`, then `X` is within `e + e' + (2 B + 2) η` of `Y`. -/
private theorem norm_sub_le_of_firstOrderJetCoeff (J J' : AlmostComplexStructure V) (t : ℝ)
    {X Y F F' : V × V × V →L[ℝ] V} {C C' : V →L[ℝ] V} {e e' η B : ℝ}
    (hF : F = firstOrderJetCoeff J.toLinearMap.toContinuousLinearMap C)
    (hF' : F' = firstOrderJetCoeff J'.toLinearMap.toContinuousLinearMap C')
    (hX : ‖X - (endRotation J t).comp F‖ ≤ e)
    (hY : ‖(endRotation J' t).comp F' - Y‖ ≤ e') (hδ : ‖F - F'‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖F'‖ ≤ B) : ‖X - Y‖ ≤ e + e' + (2 * B + 2) * η := by
  have hJJ' : ‖J.toLinearMap.toContinuousLinearMap - J'.toLinearMap.toContinuousLinearMap‖ ≤
      ‖F - F'‖ := by
    subst hF hF'
    exact norm_sub_le_norm_firstOrderJetCoeff_sub _ _ C C'
  have hJ' : ‖J'.toLinearMap.toContinuousLinearMap‖ ≤ ‖F'‖ := by
    subst hF'
    exact norm_le_norm_firstOrderJetCoeff_left _ C'
  have hJ := norm_le_norm_add_norm_sub' J.toLinearMap.toContinuousLinearMap
    J'.toLinearMap.toContinuousLinearMap
  have h₀ := norm_nonneg (F - F')
  have h₁ : (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖F - F'‖ ≤ (B + 2) * η :=
    mul_le_mul (by linarith) hδ h₀ (by linarith [norm_nonneg F'])
  have h₂ : ‖J.toLinearMap.toContinuousLinearMap - J'.toLinearMap.toContinuousLinearMap‖ *
      ‖F'‖ ≤ η * B :=
    mul_le_mul (hJJ'.trans hδ) hB (norm_nonneg _) (by linarith)
  have hmid := norm_endRotation_comp_sub_comp_le J J' t F F'
  have h₃ := norm_sub_le_norm_sub_add_norm_sub X ((endRotation J t).comp F) Y
  have h₄ := norm_sub_le_norm_sub_add_norm_sub ((endRotation J t).comp F)
    ((endRotation J' t).comp F') Y
  linarith

/-- **Comparing two rotated coefficient fields of the end datum.** The form of
`norm_sub_le_of_firstOrderJetCoeff` for the coefficient fields on jets of the end datum `H(t) dt`
along two maps `f` and `g`, at points `z` and `z'` with the same angular coordinate `t`. -/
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
  norm_sub_le_of_firstOrderJetCoeff (Je z.2 (f z)) (Je z.2 (g z')) z.2
    (ω.floerJetCoeff_def _ _ _ _ _) (by rw [floerJetCoeff_def, hz]) hX hY hδ hη hB

/-- **Bounded coefficients along a map converging to an orbit.** If `f(s, ·)` converges in `C¹` to
an orbit `x` of `H` along `l`, uniformly in `t`, then the coefficient field on jets of the end datum
`H(t) dt` along `f` is eventually bounded along `l`, uniformly in `t ∈ [0, 1]`. -/
private theorem exists_eventually_forall_norm_floerJetCoeff_le (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    {l : Filter ℝ} {f : ℝ × ℝ → V} (hfx : TendstoUniformly (fun s t ↦ f (s, t)) x l)
    (hdfx : TendstoUniformly (fun s t ↦ fderiv ℝ f (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    ∃ B, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) f (s, t)‖ ≤ B := by
  have hS : Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) :=
    (continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t))
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hHs)).comp (continuous_id.prodMk hxc)
  obtain ⟨Bst, hBst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_stationaryJetCoeff (hJe.continuous.comp (continuous_id.prodMk hxc)) hS).comp
      (continuous_const.prodMk continuous_id) (f := fun t : ℝ ↦ ((0 : ℝ), t))).continuousOn
  refine ⟨Bst + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1
    (tendstoUniformly_floerJetCoeff_stationaryJetCoeff ω hJe hJep hHs hH hxc hxp hfx hdfx) 1
      one_pos] with s hs t ht
  have h := hs t
  rw [dist_comm, dist_eq_norm] at h
  have hb := hBst t ht
  simp only [Function.comp_apply, id_eq] at hb
  linarith [norm_le_norm_add_norm_sub' (ω.floerJetCoeff
    (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2) f
      (s, t)) (stationaryJetCoeff (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))]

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
  have hst := tendstoUniformly_floerJetCoeff_stationaryJetCoeff ω hJe hJep hHs hH hxc hxp hfx hdfx
  have hS : Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) :=
    (continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t))
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hHs)).comp (continuous_id.prodMk hxc)
  obtain ⟨Bst, hBst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_stationaryJetCoeff (hJe.continuous.comp (continuous_id.prodMk hxc)) hS).comp
      (continuous_const.prodMk continuous_id) (f := fun t : ℝ ↦ ((0 : ℝ), t))).continuousOn
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  set η := min 1 (ε / (2 * (|Bst| + 2)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : (2 * |Bst| + 2) * η < ε := by
    calc (2 * |Bst| + 2) * η ≤ (2 * |Bst| + 2) * (ε / (2 * (|Bst| + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg Bst]
  filter_upwards [Metric.tendstoUniformly_iff.1 hst η hη] with s hs t ht
  have hδ := hs t
  rw [dist_comm, dist_eq_norm] at hδ
  have hb := hBst t ht
  simp only [Function.comp_apply, id_eq] at hb
  rw [dist_comm, dist_eq_norm]
  have hF : ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) f (s, t) =
      firstOrderJetCoeff (Je t (f (s, t))).toLinearMap.toContinuousLinearMap
        (ω.floerLinearizationCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) f (s, t)) :=
    ω.floerJetCoeff_def _ _ _ _ _
  have hSt : stationaryJetCoeff (fun t ↦ Je t (x t))
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t) =
      firstOrderJetCoeff (Je t (x t)).toLinearMap.toContinuousLinearMap
        (-(Je t (x t)).toLinearMap.toContinuousLinearMap.comp
          (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t))) :=
    stationaryJetCoeff_eq_firstOrderJetCoeff _ _ _
  have h := norm_sub_le_of_firstOrderJetCoeff (Je t (f (s, t))) (Je t (x t)) t hF hSt
    (by rw [sub_self, norm_zero]) (by rw [sub_self, norm_zero]) hδ.le hη₁
    (hb.trans (le_abs_self Bst))
  linarith

omit [FiniteDimensional ℝ V] in
/-- **On the neck the pre-glued plane stays near the orbit.** If `u ∘ φ` converges to the loop `x`
as `s → ∞` and `v` as `s → -∞`, uniformly in `t`, with `x` and `v` of period one in `t`, then for
every large `R` the pre-glued plane `w_R = preglueEnd x u v R` is within `1` of `x(t)` at `φ(s, t)`
for `R - 1 ≤ s ≤ R + 1`. -/
private theorem eventually_forall_norm_preglueEnd_realChart_sub_le {x : ℝ → V} (hxp : Periodic x 1)
    {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₁ : s₁ + 1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR₂ : 2 - s₂ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hWs : preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t)) =
      preglue x (u ∘ realChart positive.cylindricalEndLift) v R (s - R, t) := by
    simpa using congrFun (preglueEnd_comp_realChart (u := u) hxp hvp hR1) (s, t)
  have h := norm_preglue_sub_le (x := x) (u := u ∘ realChart positive.cylindricalEndLift)
    (v := v) (R := R) (z := (s - R, t))
  simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, Prod.mk_sub_mk, sub_zero] at h
  have h₁ := hs₁ s (by linarith) t
  have h₂ := hs₂ (s - R - R) (by linarith) t
  rw [dist_comm, dist_eq_norm] at h₁ h₂
  rw [hWs]
  linarith

/-- **Beyond the neck the pre-glued plane solves the end equation.** If `x` and `v` have period one
in `t`, `R ≥ 1`, and `v` solves the Floer equation of the end datum `H(t) dt`, then so does the
pre-glued plane read in the end lift at every point `(s, t)` with `s > R + 1`, where it is the
translate of `v`. -/
private theorem floerOperator_preglueEnd_comp_realChart_eq_zero (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} {Je : ℝ → V → AlmostComplexStructure V} {x : ℝ → V} (hxp : Periodic x 1)
    {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {R : ℝ} (hR : 1 ≤ R) {s t : ℝ} (hs : R + 1 < s) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) (s, t) = 0 := by
  rw [preglueEnd_comp_realChart hxp hvp hR,
    floerOperator_comp_sub ω (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) H,
    ω.floerOperator_preglue_of_one_lt (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) H x
      (u ∘ realChart positive.cylindricalEndLift) v R (by simp only [Prod.fst_sub]; linarith)]
  exact hvF _

/-- **The pre-gluing error along the end.** For every `ε > 0` and every large `R`, at every point
`(s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]`, the Floer operator of the end datum along `w_R ∘ φ`, for
the pre-glued plane `w_R = preglueEnd x u v R` and the end lift `φ`, times `(1 + ‖J_e‖)² ‖dJ_e‖`
at `w_R(φ(s, t))`, is at most `ε`: on the neck `w_R` is close to the orbit and its Floer operator
is exponentially small, and beyond the neck it is the translate of `v`, which solves the Floer
equation. -/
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
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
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
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → t ∈ Icc (0 : ℝ) 1 →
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
  -- The pre-gluing error is exponentially small on the end.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_realChart_le
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (H := H) (T := T₀) hHs
    hJe.continuous hx hxp hκ ((eventually_ge_atTop T₀).mono fun s hs t _ ↦ hUd (s, t) hs) hux'
    hdux' (fun z hz ↦ hUF z (le_of_lt hz.1))
    (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero _) hvx' hdvx' hvp (fun z _ ↦ hvF z)
  -- Bounds for `J_e` and its target derivative near the orbit.
  obtain ⟨Bx, hBx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hxc.continuousOn
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨BJ, hBJ⟩ := hKc.exists_bound_of_continuousOn hJe.continuous.continuousOn
  obtain ⟨BdJ, hBdJ⟩ := hKc.exists_bound_of_continuousOn hdJc.continuousOn
  have hexp : ∀ᶠ R in atTop, (1 + |BJ|) ^ 2 * |BdJ| * (|C'| * Real.exp (-(κ * R))) < ε := by
    have h : Tendsto (fun R ↦ (1 + |BJ|) ^ 2 * |BdJ| * (|C'| * Real.exp (-(κ * R)))) atTop
        (𝓝 0) := by
      simpa using (Real.tendsto_const_mul_exp_neg_mul_atTop |C'| hκ).const_mul
        ((1 + |BJ|) ^ 2 * |BdJ|)
    exact (tendsto_order.1 h).2 _ hε
  filter_upwards [hC', hexp, eventually_forall_norm_preglueEnd_realChart_sub_le hxp hvp hUx hvx,
    eventually_ge_atTop (T₀ + 2), eventually_ge_atTop 1] with R hRC hRexp hRclose hRbig hR1 s t hs
    ht
  rcases le_or_gt s (R + 1) with hsN | hsN
  · -- On the neck `w_R` is close to the orbit, where `J_e` and `dJ_e` are bounded.
    have hmem : (t, preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t))) ∈
        Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1) := by
      refine ⟨ht, mem_closedBall_zero_iff.2 ?_⟩
      linarith [norm_le_norm_add_norm_sub'
        (preglueEnd x u v R (realChart positive.cylindricalEndLift (s, t))) (x t), hBx t ht,
        hRclose s t hs hsN]
    have hJb := (hBJ _ hmem).trans (le_abs_self BJ)
    have hdJb := (hBdJ _ hmem).trans (le_abs_self BdJ)
    refine le_trans ?_ hRexp.le
    gcongr
    exact (hRC (s, t) ⟨mem_Ioi.2 (by linarith), ht⟩).trans (by gcongr; exact le_abs_self C')
  · -- Beyond the neck `w_R` is the translate of `v`, which solves the Floer equation.
    rw [floerOperator_preglueEnd_comp_realChart_eq_zero ω hxp hvp hvF hR1 hsN,
      norm_zero, mul_zero]
    exact hε.le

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

/-- **The coefficient field along the pre-glued plane on the end.** For every `ε > 0` and every
large `R`, at every point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]`, the coefficient field on
conformal jets along `w_R = preglueEnd x u v R` at `φ(ζ)`, composed with the jet coefficient of the
transfer, is within `ε` of that along `u` if `s < R`, and of the rotated coefficient field of `D_v`
at `(s - 2R, t)` if `s ≥ R`. -/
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
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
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
    ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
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
  rintro ⟨s, t⟩ hs ht
  dsimp only at hs ht ⊢
  obtain ⟨hR1, hsT, hss₀⟩ : 1 ≤ R ∧ T₀ ≤ s ∧ s₀ ≤ s := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left (T₀ + 2) (s₀ + 1), le_max_right (T₀ + 2) (s₀ + 1)]
  -- The coefficient fields along `w_R` and along `u`, read in the end lift, are their rotated end
  -- coefficient fields, up to the Floer operator, which vanishes along `u`.
  have hEw := (ω.norm_floerConformalJetCoeff_comp_transferCoeff_sub_le hH hHs (hT₀.trans hsT)
    (hJeq (s, t) hsT) ((contDiff_preglueEnd (n := 1) hx1 hxp hu hv hvp hR1).differentiable
      one_ne_zero _)).trans (hRE s t hs ht)
  have hEu := ω.norm_floerConformalJetCoeff_comp_transferCoeff_sub_le hH hHs (hT₀.trans hsT)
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
      ((hvB (s - 2 * R, t)).trans (by linarith [le_abs_self Bv, abs_nonneg BU]))
    linarith

/-- **The rotated cylinder field is essentially bounded.** Along a `C¹` map `v` of the cylinder
along which the coefficient field `D_v` on jets of the end datum `H(t) dt` is bounded, the rotation
of `J_e(t, v)`, its inverse, the rotation of `-J_e(t, v)`, and the coefficient field of `D_v` are
essentially bounded on the cylinder. -/
theorem memLp_endRotation_and_floerJetCoeff (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hHs : ContDiff ℝ 2 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv) :
    MemLp (fun ζ ↦ endRotation (Je ζ.2 (v ζ)) ζ.2) ∞ stripMeasure ∧
      MemLp (fun ζ ↦ endRotation (-Je ζ.2 (v ζ)) ζ.2) ∞ stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞ stripMeasure := by
  have hFc : Continuous (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v) :=
    ω.continuous_floerJetCoeff
      (fun _ ↦ (hJe.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
      (fun _ ↦ contDiffAt_const)
      (fun _ ↦ (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt) hv
  have hJv : Continuous fun ζ : ℝ × ℝ ↦ (Je ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap :=
    hJe.continuous.comp (continuous_snd.prodMk hv.continuous)
  have hJv' : Continuous fun ζ : ℝ × ℝ ↦ (-Je ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap := by
    simp only [AlmostComplexStructure.neg_toLinearMap, map_neg]
    exact hJv.neg
  have hJb (ζ : ℝ × ℝ) : ‖(Je ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
    (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
  refine ⟨memLp_top_of_bound (continuous_endRotation hJv continuous_snd).aestronglyMeasurable
      (1 + Bv) (.of_forall fun ζ ↦ (norm_endRotation_le _ _).trans (by linarith [hJb ζ])),
    memLp_top_of_bound (continuous_endRotation hJv' continuous_snd).aestronglyMeasurable
      (1 + Bv) (.of_forall fun ζ ↦ (norm_endRotation_le _ _).trans ?_),
    memLp_top_of_bound hFc.aestronglyMeasurable Bv (.of_forall hvB)⟩
  simp only [AlmostComplexStructure.neg_toLinearMap, map_neg, norm_neg]
  linarith [hJb ζ]

/-- **Exponential bounds on `[0, 1]` give uniform convergence.** If `U = u ∘ φ` and `v`, of period
one in `t`, converge to the orbit `x` in `C¹` at the exponential rate `κ > 0` on `t ∈ [0, 1]`, as
`s → ∞` and `s → -∞` respectively, then they and their derivatives converge uniformly in `t ∈ ℝ`. -/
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
  have hctop := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hcbot := Real.tendsto_const_mul_exp_mul_atBot C hκ
  have hgp : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (H t) (x t))) 1 := fun t ↦ by
    simp only [hH t, hxp t]
  have hdper {f : ℝ × ℝ → V} (hf : ∀ s, Periodic (fun t ↦ f (s, t)) 1) (s : ℝ) :
      Periodic (fun t ↦ fderiv ℝ f (s, t)) 1 :=
    fun t ↦ fderiv_add_snd_of_periodic_snd (fun s t ↦ hf s t) s t
  have hUp : ∀ s, Periodic (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) 1 :=
    fun s t ↦ by simp only [Function.comp_apply, realChart_positive_add_one]
  exact ⟨Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hUp hxp hctop hux',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos (hdper hUp) hgp hctop hdux',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hxp hcbot hvx',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos (hdper hvp) hgp hcbot hdvx'⟩

/-- **Closeness on the plane from closeness in the end lift.** Let `R > 1` and `ε ≥ 0`, and suppose
that at every point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]` the coefficient field on
conformal jets along `w_R = preglueEnd x u v R` at `φ(ζ)`, composed with the jet coefficient of the
transfer, is within `ε` of that along `u` if `s < R`, and of the rotated coefficient field `N` of
`D_v` at `(s - 2R, t)` if `s ≥ R`, where `‖N‖ ≤ B`. Then at a point `z` of the plane below the
height `R` the coefficient fields along `w_R` and along `u` are within `2 ε` of each other, and
beyond that height the one along `w_R` has norm at most `2 (B + ε)`, since the jet coefficient of
the transfer has an inverse of norm at most `2` there. -/
private theorem norm_floerConformalJetCoeff_preglueEnd_le_of_chart (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} {Je : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {x : ℝ → V} {u v : ℝ × ℝ → V} {R ε B : ℝ}
    (hR : 1 < R) (hε : 0 ≤ ε)
    (hRn : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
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
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤ ε))
    (hNb : ∀ ζ : ℝ × ℝ, ‖(endRotation (Je ζ.2 (v ζ)) ζ.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)‖ ≤ B) (z : ℝ × ℝ) :
    ((endLiftCoord z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z‖ ≤
        2 * ε) ∧
    (R ≤ (endLiftCoord z).1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R) z‖ ≤ 2 * (B + ε)) := by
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
  -- Beyond the height `0` the weighted conformal scale of the end lift is at least `1`.
  have hζ1 (h : 0 ≤ (endLiftCoord z).1) :
      1 ≤ endLiftBandChart.scale ζ * √(cylindricalWeight (endLiftBandChart.chart ζ)) := by
    rw [endLiftBandChart_chart, endLiftBandChart_scale]
    exact one_le_endLiftScale_mul_sqrt_cylindricalWeight (by rwa [hζ_def, endBandCoord_apply])
  refine ⟨fun hzR ↦ ?_, fun hzR ↦ ?_⟩
  · rcases lt_or_ge (endLiftCoord z).1 (R - 1) with h | h
    · -- Below the height `R - 1` the map `w_R` is `u` near `z`.
      rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
        (preglueEnd_eventuallyEq_of_lt (by rwa [endLiftCoord_apply] at h)), sub_self, norm_zero]
      linarith
    · rw [← hz le_rfl h]
      refine (endLiftBandChart.norm_le_two_mul_norm_comp_transferCoeff_one
        (hζ1 (by linarith)) _).trans ?_
      rw [sub_comp]
      linarith [(hRn ζ (by rwa [hζ_def, endBandCoord_apply]) hfract).1
        (by rwa [hζ_def, endBandCoord_apply])]
  · rw [← hz (by linarith) hzR]
    refine (endLiftBandChart.norm_le_two_mul_norm_comp_transferCoeff_one
      (hζ1 (by linarith)) _).trans ?_
    have h := (hRn ζ (by rw [hζ_def, endBandCoord_apply]; linarith) hfract).2
      (by rwa [hζ_def, endBandCoord_apply])
    have hN' := hNb (ζ.1 - 2 * R, ζ.2)
    have := norm_le_norm_add_norm_sub' ((ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
        (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ))
      ((endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2)))
    linarith

/-- The rotated coefficient field of the end lift along a map `v`, along which the coefficient
field `D_v` on jets of the end datum is bounded by `B_v`, is bounded by `(1 + B_v) B_v`. -/
private theorem norm_endRotation_comp_floerJetCoeff_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} {v : ℝ × ℝ → V}
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv) (ζ : ℝ × ℝ) :
    ‖(endRotation (Je ζ.2 (v ζ)) ζ.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)‖ ≤ (1 + Bv) * Bv := by
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans (hvB 0)
  have hJb : ‖(Je ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
    (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB ζ)
  exact (opNorm_comp_le _ _).trans (mul_le_mul ((norm_endRotation_le _ _).trans (by linarith))
    (hvB ζ) (norm_nonneg _) (by positivity))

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
  have h := ω.norm_floerConformalJetCoeff_comp_transferCoeff_sub_le hH hHs (hT₀.trans hs)
    (hJeq (s, t) hs) (hu.differentiable one_ne_zero _)
  rw [floerOperator_comp_realChart_eq_zero ω hH hHs hT₀ hJeq hu hF hs, norm_zero, mul_zero] at h
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm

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
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx
  -- The end structures have period one, as the end lift has.
  have hJep : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_positive_add_one T₀) fun t ↦ hJeq (T₀, t) le_rfl
  obtain ⟨hUx, hdUx, hvx, hdvx⟩ :=
    tendstoUniformly_of_exp_bounds ω hH hxp hvp hκ hux' hdux' hvx' hdvx'
  -- Far out on the end, `D_u` read in the end lift is the rotated operator of the end datum.
  have hMG := tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff ω hH hHs hJe hJep hT₀
    hJeq hx1.continuous hxp hu hF hUx hdUx
  obtain ⟨hRot, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHs hJe hv hvB
  set Mu := ω.floerConformalJetCoeff cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖Mu z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hRot.clm_comp ∞ hFv, hMG, tendstoUniformlyOn_endRotation_comp_floerJetCoeff ω hH hHs hJe
    hJep hx1.continuous hxp hvx hdvx, max (BM + 1) (2 * ((1 + Bv) * Bv + 1)), fun δ hδ ↦ ?_⟩
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_preglueEnd_comp_sub_le ω hH hHs
    hJe hJep hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hUx hdUx hvx hdvx hκ hux' hdux' hvx' hdvx'
    (by positivity : 0 < min δ 1 / 2), eventually_gt_atTop 1] with R hRn hR1
  set Mw := ω.floerConformalJetCoeff cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (preglueEnd x u v R)
  -- Closeness below the height `R` and beyond it.
  have hpt (z : ℝ × ℝ) := norm_floerConformalJetCoeff_preglueEnd_le_of_chart ω hR1
    (by positivity : 0 ≤ min δ 1 / 2) hRn (norm_endRotation_comp_floerJetCoeff_le ω hvB) z
  -- The coefficient field along `w_R` is continuous, and bounded.
  have hM'B : ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      ‖Mw z‖ ≤ max (BM + 1) (2 * ((1 + Bv) * Bv + 1)) := by
    filter_upwards [hMae] with z hMz
    rcases lt_or_ge (endLiftCoord z).1 R with h | h
    · exact le_max_of_le_left ((norm_le_norm_add_norm_sub' _ (Mu z)).trans
        (add_le_add hMz (((hpt z).1 h).trans (by linarith [min_le_right δ 1]))))
    · exact le_max_of_le_right (((hpt z).2 h).trans (by linarith [min_le_right δ 1]))
  have hM'c : Continuous Mw := continuousOn_univ.1 (ω.continuousOn_floerConformalJetCoeff
    isWeight_cylindricalWeight (fun _ _ ↦ hJ.contDiffAt)
    (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs 1).contDiffAt)
    (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I).contDiffAt)
    (contDiff_preglueEnd (n := 1) hx1 hxp hu hv hvp hR1.le).contDiffOn)
  refine ⟨memLp_top_of_bound hM'c.aestronglyMeasurable _ hM'B, hM'B,
    .of_forall fun z hzR ↦ ((hpt z).1 hzR).trans (by linarith [min_le_left δ 1]),
    (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun ζ hζ hζR ↦
      ((hRn ζ (by linarith) hζ.2).2 hζR).trans (by linarith [min_le_left δ 1])⟩

/-- **Uniformly bounded right inverses along the pre-glued plane.** Let `H` be a jointly `C²`
Hamiltonian of period one, and let `J` be `C¹` structures on the positive PSS plane which beyond the
height `T₀ ≥ 2` of the end lift `φ(s, t) = exp (2π (s + i t))` are a `C¹` family `J_e(t)`. Let `x`
be a one-periodic orbit of `H`, let `u` be a `C¹` map of the plane which beyond the height `T₀`
solves the Floer equation of the perturbation of the plane, and let `v` be a `C¹` Floer cylinder for
`J_e(t)` and `H(t) dt`, of period one in `t`, with bounded coefficients. Suppose that `u ∘ φ`
converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the
linearized operators `D_u : W^{1,2}(ℂ) → L²(ℂ)` of the cylindrical weight of the plane, with an
essentially bounded coefficient field, and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses,
then there is a constant `C₁` such that for every large gluing parameter `R` the linearized operator
along the pre-glued plane `w_R = preglueEnd x u v R` has a right inverse of norm at most `C₁`.

For the negative plane given by a Hamiltonian `H`, whose datum read in the end lift of the positive
plane is that of the positive plane for `-H(-t)`, this applies to that reversed Hamiltonian. -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd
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
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHs hJe hv hvB
  -- The linear gluing estimate, with the right inverse of `D_v` after the inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    hM hN hMG hNG (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endRotation_comp_endRotation_neg _ _)
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

end TauCeti.Floer.PSSPlane
